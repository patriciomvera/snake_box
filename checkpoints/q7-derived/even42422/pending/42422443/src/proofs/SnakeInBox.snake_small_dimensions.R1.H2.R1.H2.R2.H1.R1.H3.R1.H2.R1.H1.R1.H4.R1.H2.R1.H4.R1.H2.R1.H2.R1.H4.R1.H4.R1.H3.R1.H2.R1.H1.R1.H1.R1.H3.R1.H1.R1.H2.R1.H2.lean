import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s38629 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105591) (lf 9395961868) (lf 57349)) (node (lf 1319069) (lf 11543273516) (lf 1319069) (lf 1319069)) (node (lf 8486466154191170060422) (lf 900814488306352172) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 942115) (lf 9150666034429723279432) (lf 942115) (lf 942115))) (node (node (lf 13624500363) (lf 3473693) (lf 107763548586026) (lf 13624500363)) (node (lf 15906218155) (lf 16107724912) (lf 15906218155) (lf 15906218155)) (node (lf 1712209) (lf 8264979110216524578862) (lf 1712209) (lf 1712209)) (node (lf 136905372803273) (lf 1080983765658763354) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14161191059) (lf 3342667) (lf 115462680232016) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 100065222246416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327672078421) (lf 963886874261880884) (lf 64327672078421) (lf 64327672078421)) (node (lf 132507192107241) (lf 12819300408) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 15944730714125) (lf 3441009) (lf 1044938474623008828) (lf 15944730714125)) (node (lf 105565801365676) (lf 95667980976156) (lf 105565801365676) (lf 105565801365676)) (node (lf 121510733439179) (lf 1008908579434659898) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577650871) (lf 1044946171204460618) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1204363) (lf 8658034801) (lf 97866467393556) (lf 1204363)) (node (lf 1368103) (lf 113254932701236) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 8264979109117012951084) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047258181) (lf 123159664394326) (lf 7047258181) (lf 7047258181))) (node (node (lf 6346382602072256233604) (lf 3326251) (lf 107764085456946) (lf 6346382602072256233604)) (node (lf 1071961176664227982) (lf 1008923977362178134) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 132506252353743) (lf 8855401021365870575662) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040943787) (lf 115455096930312) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108525670547) (lf 3490133) (lf 129757136912476) (lf 117108525670547)) (node (lf 16711688377) (lf 105562780467216) (lf 16711688377) (lf 16711688377)) (node (lf 134704470319253) (lf 864791192335286326) (lf 134704470319253) (lf 134704470319253)) (node (lf 7718199347) (lf 14765514844) (lf 7718199347) (lf 7718199347))) (node (node (lf 103914386186381) (lf 3506553) (lf 1062957271447437380) (lf 103914386186381)) (node (lf 11806492703664705601568) (lf 9150404801462079504412) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 68725718605909) (lf 123158187999296) (lf 68725718605909) (lf 68725718605909)) (node (lf 136905775554793) (lf 1062970465587028060) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1613957) (lf 3219847) (lf 846758099712180244) (lf 1613957)) (node (lf 1908921) (lf 107214598537270) (lf 1908921) (lf 1908921)) (node (lf 12175328519692063694914) (lf 116559775957036) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7986815079) (lf 8265096221399022469198) (lf 7986815079) (lf 7986815079))) (node (node (lf 13892722831) (lf 3309881) (lf 129754720993336) (lf 13892722831)) (node (lf 133053390700723) (lf 85771570872336) (lf 133053390700723) (lf 133053390700723)) (node (lf 102158438020456222141603906) (lf 963872580610506804) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1080994218402152620) (lf 945832893937762316) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12282159251) (lf 3244381) (lf 846777890921480248) (lf 12282159251)) (node (lf 138001260109979) (lf 119856431841296) (lf 138001260109979) (lf 138001260109979)) (node (lf 103367511432038389123694614) (lf 9150548930943806783542) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727597867093) (lf 860290895269298232) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8117414157133615890572) (lf 3506559) (lf 9003074072938827055186) (lf 8117414157133615890572)) (node (lf 1728707) (lf 7600959364060951412764) (lf 1728707) (lf 1728707)) (node (lf 1008927827197329564) (lf 1008911877969543232) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8255332411) (lf 14764703752) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1188989884648439812) (lf 3244301) (lf 107763280150566) (lf 1188989884648439812)) (node (lf 129204227498123) (lf 963880284506996808) (lf 129204227498123) (lf 129204227498123)) (node (lf 100948774286038799349235726) (lf 9150593961442522431532) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 66528037642313) (lf 8265123246295321624660) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 114908697059469) (lf 3195205) (lf 13154058308) (lf 114908697059469)) (node (lf 93091568025198314593337364) (lf 7379481334988652527632) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8043744303020015894674) (lf 1080973869248479284) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040943791) (lf 81370236518420) (lf 16040943791) (lf 16040943791))) (node (node (lf 3959660571) (lf 3342691) (lf 7748515319844572790844) (lf 3959660571)) (node (lf 68723570860061) (lf 9150566924451595370512) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332287332425) (lf 900822188377571386) (lf 53332287332425) (lf 53332287332425)) (node (lf 134706416615636) (lf 945863680263340100) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1269911) (lf 878301993364799516) (lf 1269911) (lf 1269911)) (node (lf 98530627489893313900199942) (lf 8265069172313467502620) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 106390194929471084095537184) (lf 7896161336625625464904) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 114852675792889672658419772) (lf 108857557303304) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 548869) (lf 2056431) (lf 134149814779916) (lf 548869)) (node (lf 1319057) (lf 94566322036780) (lf 1319057) (lf 1319057)) (node (lf 48933166964805) (lf 963864884029063212) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990885) (lf 119860592590926) (lf 1990885) (lf 1990885))) (node (node (lf 24740152582155) (lf 3408159) (lf 115460130095146) (lf 24740152582155)) (node (lf 12684992653) (lf 1597564) (lf 12684992653) (lf 12684992653)) (node (lf 62128917192783) (lf 8265006131814288850990) (lf 62128917192783) (lf 62128917192783)) (node (lf 9150666052579048063176) (lf 1117024657305698416) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14161240211) (lf 3490127) (lf 129756331606096) (lf 14161240211)) (node (lf 35737953558581) (lf 8855256889685120040976) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327403610133) (lf 1008923970718318644) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507057856721) (lf 13154115652) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 51129237020685) (lf 3539313) (lf 9003002003250161090620) (lf 51129237020685)) (node (lf 532543) (lf 864776894657495068) (lf 532543) (lf 532543)) (node (lf 121510733373595) (lf 109964048269376) (lf 121510733373595) (lf 121510733373595)) (node (lf 66528440393817) (lf 990906280049344592) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 1089541) (lf 8657969217) (lf 108861583835156) (lf 1089541)) (node (lf 10847144907794593103878) (lf 123158389325876) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874249) (lf 105564659515436) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 123159932829786) (lf 15906709733) (lf 15906709733))) (node (node (lf 774704907278172292) (lf 3506479) (lf 127555295051826) (lf 774704907278172292)) (node (lf 30240126951443) (lf 1080983770423492698) (lf 30240126951443) (lf 30240126951443)) (node (lf 123709085524113) (lf 864791188308672564) (lf 123709085524113) (lf 123709085524113)) (node (lf 9224444023324234301610) (lf 129749620613128) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108525670533) (lf 3490135) (lf 134156257230956) (lf 117108525670533)) (node (lf 67624059232307) (lf 8855301925681393827856) (lf 67624059232307) (lf 67624059232307)) (node (lf 134704470204565) (lf 8855337975369133785142) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 15570821224) (lf 16443662515) (lf 16443662515))) (node (node (lf 121506840682645) (lf 3375485) (lf 9003074065242245660740) (lf 121506840682645)) (node (lf 1153027620231151800) (lf 102265050841116) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 53332555767837) (lf 8265069192104676802624) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905641238713) (lf 9932275720) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 882786896731209748) (lf 4764803079)) (node (lf 58827831877675) (lf 954870335869190202) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 131952938975276) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040927463) (lf 8265105228598277226574) (lf 16040927463) (lf 16040927463))) (node (node (lf 13892706439) (lf 3440955) (lf 111063291478076) (lf 13892706439)) (node (lf 33538930286643) (lf 9150287701274697891856) (lf 33538930286643) (lf 33538930286643)) (node (lf 102158438020456222074355730) (lf 12885426228) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1957999) (lf 1044912086343999500) (lf 1957999) (lf 1957999))) (node (node (lf 14429905047) (lf 3375457) (lf 9002857885863061717048) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 9664692240) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 135804116066455) (lf 1080963974449463350) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329169461) (lf 1044936275599810616) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 221207) (lf 107212047810576) (lf 1099008059235991640) (lf 221207)) (node (lf 11953940559313576148996) (lf 8265042150715703230492) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1826911) (lf 116561655005256) (lf 1826911) (lf 1826911)) (node (lf 16846250203) (lf 846777889042399240) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 2885787659) (lf 3408145) (lf 115459861659686) (lf 2885787659)) (node (lf 1053944579064430763) (lf 13825064995) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 114912858300615) (lf 837765192095268910) (lf 114912858300615) (lf 114912858300615)) (node (lf 13282196226605860044872) (lf 1008922873085821012) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 114358941237388) (lf 3342661) (lf 134153572876356) (lf 114358941237388)) (node (lf 31339772698647) (lf 837748699420852240) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 14362001460) (lf 1744981) (lf 1744981)) (node (lf 8855513644349823500462) (lf 12819152934) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6107389979) (lf 3260777) (lf 9002893916859104002108) (lf 6107389979)) (node (lf 35738221912093) (lf 9150666003643397701648) (lf 35738221912093) (lf 35738221912093)) (node (lf 103972048137830297584173128) (lf 123157785346106) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 8121147479) (lf 1062957277017636932) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237135) (lf 13087506460) (lf 1237135) (lf 1237135)) (node (lf 118211393167559) (lf 8043744272225569259548) (lf 118211393167559) (lf 118211393167559)) (node (lf 123709890896033) (lf 9150539933640156676168) (lf 123709890896033) (lf 123709890896033)) (node (lf 114852675792886373586534460) (lf 134148203937800) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 286739) (lf 1958111) (lf 9002857861673805905932) (lf 286739)) (node (lf 15100813457) (lf 107214597963828) (lf 15100813457) (lf 15100813457)) (node (lf 44535120453641) (lf 7084369473998944649260) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892547) (lf 13825441870) (lf 1892547) (lf 1892547))) (node (node (lf 9887652997285959254020) (lf 3211559) (lf 129753781469226) (lf 9887652997285959254020)) (node (lf 1062952877763674252) (lf 1117005970372755534) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750363153) (lf 116559910174766) (lf 53331750363153) (lf 53331750363153)) (node (lf 7449960491) (lf 1564680) (lf 7449960491) (lf 7449960491))) (node (node (lf 29139004465171) (lf 3244369) (lf 127557442535506) (lf 29139004465171)) (node (lf 1405189058262908980) (lf 102264245534736) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 64327135043605) (lf 131949717749812) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731837160) (lf 13556768842) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 85837127537679366701088780) (lf 3309941) (lf 9002920942854914785348) (lf 85837127537679366701088780)) (node (lf 1581247) (lf 954848888547082268) (lf 1581247) (lf 1581247)) (node (lf 8191345281055680184474) (lf 8265042170506912530496) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528306077753) (lf 115455096979538) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1409392645) (lf 17249018049) (lf 9932832788) (lf 1409392645)) (node (lf 15503581351) (lf 878304194132918326) (lf 15503581351) (lf 15503581351)) (node (lf 128107132035271) (lf 9150449846254446313516) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443613413) (lf 131956428636256) (lf 16443613413) (lf 16443613413))) (node (node (lf 1140973575) (lf 3227955) (lf 107764488110136) (lf 1140973575)) (node (lf 63225878437907) (lf 1117015865977405536) (lf 63225878437907) (lf 63225878437907)) (node (lf 1008921229322158224) (lf 954863182198259764) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 68727060930661) (lf 12818939916) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5838659603) (lf 3227993) (lf 846774592386596914) (lf 5838659603)) (node (lf 67623924949035) (lf 7822320286348798918672) (lf 67623924949035) (lf 67623924949035)) (node (lf 1098995421161226388) (lf 123157516910646) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846315699) (lf 15839256684) (lf 16846315699) (lf 16846315699))) (node (node (lf 121506572181645) (lf 3473789) (lf 1098987168514900038) (lf 121506572181645)) (node (lf 1597507) (lf 7379562406379015110684) (lf 1597507) (lf 1597507)) (node (lf 12839366271999406669852) (lf 9150539929242110165056) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1121531563521933496) (lf 12348489736) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 11208417415) (lf 3383707) (lf 8117513229723985657876) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 107214866972730) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314768011) (lf 7896161321232462676012) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911047) (lf 981897976786665550) (lf 16040911047) (lf 16040911047))) (node (node (lf 9346855575561) (lf 3375425) (lf 120958896275516) (lf 9346855575561)) (node (lf 64325524299827) (lf 6862963493724590800912) (lf 64325524299827) (lf 64325524299827)) (node (lf 133605361361107) (lf 1080969471201902644) (lf 133605361361107) (lf 133605361361107)) (node (lf 7584210991) (lf 12819005460) (lf 7584210991) (lf 7584210991))) (node (node (lf 10738647188) (lf 3490145) (lf 9002893914660080746552) (lf 10738647188)) (node (lf 35738222026797) (lf 8043735258429244735504) (lf 35738222026797) (lf 35738222026797)) (node (lf 1108007568553853078) (lf 7822284280641524072506) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 112434676543674628493180980) (lf 990896933999181884) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 516111) (lf 13087408144) (lf 516111) (lf 516111)) (node (lf 1026937276696404162) (lf 113260167282716) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 778319) (lf 131954818023496) (lf 778319) (lf 778319)) (node (lf 68727732084845) (lf 1098979471933243400) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 9597722763) (lf 3178773) (lf 129753513033766) (lf 9597722763)) (node (lf 1417261) (lf 14227767363) (lf 1417261) (lf 1417261)) (node (lf 114912858267791) (lf 927837185984856110) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175145191) (lf 981902374833176662) (lf 16175145191) (lf 16175145191))) (node (node (lf 1204243) (lf 3260743) (lf 13288276038) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 954842291477315600) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972369429) (lf 16643981364) (lf 48933972369429) (lf 48933972369429)) (node (lf 70926084186217) (lf 11409285162) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14698127515) (lf 3195245) (lf 8117504244514963456060) (lf 14698127515)) (node (lf 68723570810925) (lf 7084324429206577840156) (lf 68723570810925) (lf 68723570810925)) (node (lf 12691900407449987498056) (lf 8265069188806141919290) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16712130803) (lf 945864779774967878) (lf 16712130803) (lf 16712130803))) (node (node (lf 8191210140627507527822) (lf 981891931620196380) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118210990497927) (lf 1116978477817331740) (lf 118210990497927) (lf 118210990497927)) (node (lf 9445746397716005126304) (lf 9150548940839411433544) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1007735) (lf 93467883945996) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 1204357) (lf 8658067577) (lf 8560226075896518934540) (lf 1204357)) (node (lf 417827) (lf 426019) (lf 417827) (lf 417827)) (node (lf 48933703852101) (lf 7379535393577343860780) (lf 48933703852101) (lf 48933703852101)) (node (lf 1089999768121016514) (lf 131955623329876) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 86321394720901) (lf 3162411) (lf 8560172049193664806954) (lf 86321394720901)) (node (lf 11142328850567594819598) (lf 1008922877850550356) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12396644407632502259728) (lf 131953073193006) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16846266603) (lf 107758515421192) (lf 16846266603) (lf 16846266603))) (node (node (lf 10182981059645083369476) (lf 3195219) (lf 15570108504) (lf 10182981059645083369476)) (node (lf 16711622839) (lf 8855274904083629555728) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206611) (lf 7822284278442500816950) (lf 134705007206611) (lf 134705007206611)) (node (lf 1153054011597586640) (lf 14094426194) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 85837127663781805736230924) (lf 3408249) (lf 8707809066472044118084) (lf 85837127663781805736230924)) (node (lf 1581121) (lf 85770228891676) (lf 1581121) (lf 1581121)) (node (lf 1810525) (lf 113262583201856) (lf 1810525) (lf 1810525)) (node (lf 113643749955258445950943320) (lf 120952655151192) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 1155205) (lf 1157561459784024256) (lf 134150351650836) (lf 1155205)) (node (lf 1035927981531652230) (lf 963877534855512118) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127556839325892) (lf 8265042159511796252716) (lf 127556839325892) (lf 127556839325892)) (node (lf 2007269) (lf 16107143280) (lf 2007269) (lf 2007269))) (node (node (lf 5301985295) (lf 3424567) (lf 115461069619256) (lf 5301985295)) (node (lf 133603213631667) (lf 136352529088632) (lf 133603213631667) (lf 133603213631667)) (node (lf 1080987069898621072) (lf 864793387331960884) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507057873069) (lf 882782499154460684) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1237139) (lf 3391835) (lf 7305757431078695960632) (lf 1237139)) (node (lf 94905178124558541550600218) (lf 900799098633388048) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 65426915254355) (lf 8265096208204882935862) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727597867123) (lf 16376389748) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 8117288054694580748428) (lf 3383707) (lf 990907372917162066) (lf 8117288054694580748428)) (node (lf 680003) (lf 8265006121918684200988) (lf 680003) (lf 680003)) (node (lf 123709890977949) (lf 9150548936441364922432) (lf 123709890977949) (lf 123709890977949)) (node (lf 8389615731) (lf 13556596744) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 40133315338247) (lf 3293449) (lf 93469628776486) (lf 40133315338247)) (node (lf 96218878664843) (lf 1116998268757762112) (lf 96218878664843) (lf 96218878664843)) (node (lf 1053962173196812426) (lf 8265105209906579554348) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15503777959) (lf 1080977168588996686) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361882121) (lf 3506497) (lf 108864805060676) (lf 44531361882121)) (node (lf 64325255864341) (lf 7895981161854204739600) (lf 64325255864341) (lf 64325255864341)) (node (lf 120410953375891) (lf 954873077803057204) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175194343) (lf 891794096455729172) (lf 16175194343) (lf 16175194343))) (node (node (lf 12349341844) (lf 3195235) (lf 9002956965054864048184) (lf 12349341844)) (node (lf 33539064504349) (lf 8265105194513416765456) (lf 33539064504349) (lf 33539064504349)) (node (lf 66526426882133) (lf 109963645616186) (lf 66526426882133) (lf 66526426882133)) (node (lf 1117027414004498644) (lf 1098983325056270396) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1319063) (lf 1080971122617221136) (lf 1319063) (lf 1319063)) (node (lf 1026937276495052932) (lf 123155772080156) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1827023) (lf 7896134315027861192776) (lf 1827023) (lf 1827023)) (node (lf 68727329366077) (lf 990895278289027080) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11476787339) (lf 3326229) (lf 891803991590617126) (lf 11476787339)) (node (lf 59927477723149) (lf 15033172035) (lf 59927477723149) (lf 59927477723149)) (node (lf 8191291231262545068174) (lf 8264961095818015064110) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132506789388489) (lf 9150666042126304673878) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5570453523) (lf 3195211) (lf 13556711498) (lf 5570453523)) (node (lf 100617327796375) (lf 79173159125008) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135158341) (lf 981897974504865844) (lf 64327135158341) (lf 64327135158341)) (node (lf 13577312605488510992464) (lf 891806191083634730) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14698111115) (lf 3342701) (lf 8117513251714218213436) (lf 14698111115)) (node (lf 106115557187741) (lf 783712100559470620) (lf 106115557187741) (lf 106115557187741)) (node (lf 104575551798932480008470554) (lf 8265105217603160948794) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16577880279) (lf 1062958370959122502) (lf 16577880279) (lf 16577880279))) (node (node (lf 6509830173) (lf 107212853706780) (lf 6509830173) (lf 6509830173)) (node (lf 127008023044231) (lf 783720901484331052) (lf 127008023044231) (lf 127008023044231)) (node (lf 942181) (lf 9150566955237920948296) (lf 942181) (lf 942181)) (node (lf 974943) (lf 107761535320076) (lf 974943) (lf 974943)))))) (node (node (node (node (node (lf 90117) (lf 2105583) (lf 120955675049996) (lf 90117)) (node (lf 10805813393) (lf 13087637548) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 11543150636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 106994141370981130044981282) (lf 1117002667073142856) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7453250302387237781643) (lf 3490077) (lf 108863060230186) (lf 7453250302387237781643)) (node (lf 103915460059277) (lf 16644595832) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412361) (lf 837765196524503086) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712081641) (lf 9150666047623862812768) (lf 16712081641) (lf 16712081641))) (node (node (lf 12013723795) (lf 3359055) (lf 13959364688) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 7822239221555506102288) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133264076821) (lf 1008922871206674484) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507192107217) (lf 12616982588) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 51129237069837) (lf 3457393) (lf 1062952873400926268) (lf 51129237069837)) (node (lf 105565801365660) (lf 783712105391308828) (lf 105565801365660) (lf 105565801365660)) (node (lf 138003542139091) (lf 9150666026733141884986) (lf 138003542139091) (lf 138003542139091)) (node (lf 9150697582724241866934) (lf 1062960569982378058) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1597579) (lf 8658034785) (lf 101165002326036) (lf 1597579)) (node (lf 30239724199943) (lf 113262784528436) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259970569) (lf 9150422824656682041388) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 131955757547606) (lf 7852630117) (lf 7852630117))) (node (node (lf 702640716170477700) (lf 3457325) (lf 114361155321906) (lf 702640716170477700)) (node (lf 8781505959233624260750) (lf 1117010368419266646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085573265) (lf 9150593962542034059310) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846250187) (lf 6376062984) (lf 16846250187) (lf 16846250187))) (node (node (lf 10537312389) (lf 3359063) (lf 134155183489116) (lf 10537312389)) (node (lf 2039993) (lf 7600923328666862616592) (lf 2039993) (lf 2039993)) (node (lf 134705007206597) (lf 109963377180726) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577896691) (lf 14764728412) (lf 16577896691) (lf 16577896691))) (node (node (lf 121506572230797) (lf 3539321) (lf 1098986069003272260) (lf 121506572230797)) (node (lf 11806492703664705568800) (lf 819740902410338332) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 51133398294557) (lf 131954281152576) (lf 51133398294557) (lf 51133398294557)) (node (lf 136905775554745) (lf 1062977062656868447) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1105927) (lf 3252619) (lf 8117414150532183326740) (lf 1105927)) (node (lf 15570763942) (lf 878307492936286266) (lf 15570763942) (lf 15570763942)) (node (lf 12175256455500754599946) (lf 117659287601196) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7047274567) (lf 9150539936938691559502) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745222795) (lf 3326265) (lf 134152767569976) (lf 11745222795)) (node (lf 133053122240658) (lf 7895909104260166680592) (lf 133053122240658) (lf 133053122240658)) (node (lf 102157552558725185994768402) (lf 1008908577555300404) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 131957302050988) (lf 76972190007308) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 14429642899) (lf 3277149) (lf 8117414170323392626744) (lf 14429642899)) (node (lf 7010609527555859234970) (lf 123154966773776) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 135804116164807) (lf 8855446061760190873654) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867061) (lf 882806688410271800) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 270363) (lf 3539327) (lf 1044956066809086040) (lf 270363)) (node (lf 1613893) (lf 7822320292945868685340) (lf 1613893) (lf 1613893)) (node (lf 123160135155868) (lf 9150666030031676768320) (lf 123160135155868) (lf 123160135155868)) (node (lf 8255135803) (lf 15570108424) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1188989885118226438) (lf 3293453) (lf 108862791794726) (lf 1188989885118226438)) (node (lf 102816082649227) (lf 1008916280780783688) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644900102929465358) (lf 1008900882853265452) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 108807751488355205487820872) (lf 8855419056655101018196) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 114909770817677) (lf 3227973) (lf 120959433146436) (lf 114909770817677)) (node (lf 11363716799950966136852) (lf 95667175669776) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 8929188018558074372242) (lf 109959484866612) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040911055) (lf 990873288258060308) (lf 16040911055) (lf 16040911055))) (node (node (lf 6107144219) (lf 3178857) (lf 882808886963765308) (lf 6107144219)) (node (lf 35738221977645) (lf 981863891926204432) (lf 35738221977645) (lf 35738221977645)) (node (lf 66526963769429) (lf 113262180548666) (lf 66526963769429) (lf 66526963769429)) (node (lf 136355885383892) (lf 107758515585092) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 1269903) (lf 900827138327379996) (lf 1269903) (lf 1269903)) (node (lf 98531217785703672605851654) (lf 8265096193911231774748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 106390194929471084095471648) (lf 8043735289215570313288) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 114852675792889672658288700) (lf 1098987168514752520) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 90119) (lf 2056383) (lf 7748479264659274694668) (lf 90119)) (node (lf 1581217) (lf 107213927448620) (lf 1581217) (lf 1581217)) (node (lf 57729259987013) (lf 1008900880973856812) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876163) (lf 123159127523406) (lf 1876163) (lf 1876163))) (node (node (lf 15944059559941) (lf 3490079) (lf 11409227818) (lf 15944059559941)) (node (lf 15906349229) (lf 963883583041880142) (lf 15906349229) (lf 15906349229)) (node (lf 53331750412305) (lf 8855301942174068244526) (lf 53331750412305) (lf 53331750412305)) (node (lf 1925227) (lf 105012755791880) (lf 1925227) (lf 1925227))) (node (node (lf 14161436819) (lf 3539279) (lf 134154378182736) (lf 14161436819)) (node (lf 66524279136309) (lf 9150404794865009737744) (lf 66524279136309) (lf 66524279136309)) (node (lf 64327672045637) (lf 117656066375732) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303419347153) (lf 14966882372) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 51131384569877) (lf 3178869) (lf 9003056046445689634876) (lf 51131384569877)) (node (lf 516155) (lf 900805692213329948) (lf 516155) (lf 516155)) (node (lf 138003542139035) (lf 7822320312737077985344) (lf 138003542139035) (lf 138003542139035)) (node (lf 66528440295513) (lf 990906273606893648) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 872488965) (lf 8657838145) (lf 111060607123476) (lf 872488965)) (node (lf 10847144912192639614982) (lf 8321925155) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745161) (lf 7822284272944942678060) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443580645) (lf 131956025983066) (lf 16443580645) (lf 16443580645))) (node (node (lf 774704907479523460) (lf 3522863) (lf 129754318340146) (lf 774704907479523460)) (node (lf 32439150206995) (lf 1117012567442522202) (lf 32439150206995) (lf 32439150206995)) (node (lf 132505178546321) (lf 900819985864507444) (lf 132505178546321) (lf 132505178546321)) (node (lf 1941613) (lf 666609717040283660) (lf 1941613) (lf 1941613))) (node (node (lf 954848892909928580) (lf 3539287) (lf 6936804531906789441586) (lf 954848892909928580)) (node (lf 33539064422427) (lf 9150449830861283524624) (lf 33539064422427) (lf 33539064422427)) (node (lf 1098999269653364932) (lf 9150485880549023481910) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880275) (lf 15570108511) (lf 16577880275) (lf 16577880275))) (node (node (lf 103914654638221) (lf 3391869) (lf 936857580050448454) (lf 103914654638221)) (node (lf 9445602264933595545760) (lf 8264979100320919928860) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 68725987057693) (lf 8855365002464456196160) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410315284712) (lf 11140382728) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 4765048839) (lf 3350935) (lf 8117450179329202356244) (lf 4765048839)) (node (lf 32438747488267) (lf 963877535123947578) (lf 32438747488267) (lf 32438747488267)) (node (lf 129207314800843) (lf 136350985551916) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577798375) (lf 9150548944137946316878) (lf 16577798375) (lf 16577798375))) (node (node (lf 13892968591) (lf 3506491) (lf 114361826410556) (lf 13892968591)) (node (lf 31339638579221) (lf 702640715028725776) (lf 31339638579221) (lf 31339638579221)) (node (lf 120410953392339) (lf 927847081589604404) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584211051) (lf 1062926485121916940) (lf 7584211051) (lf 7584211051))) (node (node (lf 12416376981) (lf 3408225) (lf 7305793459875714990136) (lf 12416376981)) (node (lf 9224227823600260169882) (lf 9150512881256066826256) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1108007568553951430) (lf 1116992771468492854) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 112434676557187077582389332) (lf 882808887433527356) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 221199) (lf 878301992559493136) (lf 9003056064037875679324) (lf 221199)) (node (lf 97926681115941660810297348) (lf 8855337961075482624028) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 794719) (lf 117661166649416) (lf 794719) (lf 794719)) (node (lf 16846250171) (lf 882806686598234120) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 5033271307) (lf 3457297) (lf 11140792358) (lf 5033271307)) (node (lf 1053937981860438154) (lf 13825065027) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 131405666967755) (lf 864786790262145070) (lf 131405666967755) (lf 131405666967755)) (node (lf 13282196226605860028488) (lf 1117009264142909524) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 936836693155233932) (lf 3162439) (lf 111063962566726) (lf 936836693155233932)) (node (lf 65424767508519) (lf 864770297587728400) (lf 65424767508519) (lf 65424767508519)) (node (lf 51133264076883) (lf 14630469684) (lf 51133264076883) (lf 51133264076883)) (node (lf 1974385) (lf 891803992060379174) (lf 1974385) (lf 1974385))) (node (node (lf 10537361555) (lf 3309929) (lf 7453376421863937851452) (lf 10537361555)) (node (lf 68723839311917) (lf 1080943083728535568) (lf 68723839311917) (lf 68723839311917)) (node (lf 12691792317210438565960) (lf 131953878499386) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 8121147447) (lf 1062957271447494724) (lf 8121147447) (lf 8121147447))) (node (node (lf 1564823) (lf 927848736091652124) (lf 1564823) (lf 1564823)) (node (lf 127007486189767) (lf 8265105201110486532124) (lf 127007486189767) (lf 127007486189767)) (node (lf 1153045214564942032) (lf 954873080487510088) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1056891) (lf 1099005860212703240) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1958079) (lf 8560172032700990390284) (lf 77978150488493595035746308)) (node (lf 15101075617) (lf 107214866432052) (lf 15101075617) (lf 15101075617)) (node (lf 57730333745223) (lf 8264961094718503436332) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990891) (lf 117661971955796) (lf 1990891) (lf 1990891))) (node (node (lf 86321394720907) (lf 3227943) (lf 134151828045866) (lf 86321394720907)) (node (lf 1433647) (lf 113262784905294) (lf 1433647) (lf 1433647)) (node (lf 62127843385361) (lf 117659421818926) (lf 62127843385361) (lf 62127843385361)) (node (lf 8255266859) (lf 778248) (lf 8255266859) (lf 8255266859))) (node (node (lf 29139004465157) (lf 3260753) (lf 129756465823826) (lf 29139004465157)) (node (lf 12953526455) (lf 7822257235954015617040) (lf 12953526455) (lf 12953526455)) (node (lf 102762974708232082422267924) (lf 8855274924974350483510) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1085498367919587536) (lf 13959299135) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 85837127663781805736280084) (lf 3342709) (lf 936856480538820676) (lf 85837127663781805736280084)) (node (lf 1564859) (lf 963856087936040988) (lf 1564859) (lf 1564859)) (node (lf 9224371956933029675162) (lf 8855337980866691924032) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66528305946681) (lf 990907373118521426) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 4630618117) (lf 17248952545) (lf 120956211920916) (lf 4630618117)) (node (lf 12282290311) (lf 900827140072210486) (lf 12282290311) (lf 12282290311)) (node (lf 128107132035269) (lf 864785694777147436) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676933) (lf 136354475212896) (lf 15906676933) (lf 15906676933))) (node (node (lf 3154255887) (lf 3375413) (lf 108863999754296) (lf 3154255887)) (node (lf 92487031301390908245950482) (lf 123158389555296) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1080978823360086160) (lf 1008906378532012084) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 68727060930605) (lf 9396019212) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3691175943) (lf 3277145) (lf 8117414167024857743410) (lf 3691175943)) (node (lf 67623924883483) (lf 7896107262643771342864) (lf 67623924883483) (lf 67623924883483)) (node (lf 1098999269653250196) (lf 131953610063926) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16309182643) (lf 15838576735) (lf 16309182643) (lf 16309182643))) (node (node (lf 121508719730837) (lf 3506557) (lf 9003002008747719229510) (lf 121508719730837)) (node (lf 565315) (lf 105563585773596) (lf 565315) (lf 565315)) (node (lf 105181121531399715726983196) (lf 954868682440998976) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1153058410315186360) (lf 12616957960) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 13355901063) (lf 3178761) (lf 9002956945263654748180) (lf 13355901063)) (node (lf 90068884532266470469812234) (lf 12885426211) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1053962173398212802) (lf 8265096202707324796972) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911015) (lf 9150593980134220103758) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898509) (lf 3408193) (lf 127555966140476) (lf 44531361898509)) (node (lf 64324987412501) (lf 7084324422609508073488) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410819158163) (lf 105561438289972) (lf 120410819158163) (lf 120410819158163)) (node (lf 7449927759) (lf 9932890132) (lf 7449927759) (lf 7449927759))) (node (node (lf 101165808402580) (lf 3514795) (lf 891813887195267128) (lf 101165808402580)) (node (lf 35738222026781) (lf 8265096187314162008080) (lf 35738222026781) (lf 35738222026781)) (node (lf 9076798001593970114710) (lf 8265006138411358617658) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 112434676557187076642734132) (lf 1044940129527726140) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 778255) (lf 927848735286345744) (lf 778255) (lf 778255)) (node (lf 954873085387358340) (lf 116558702215196) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1843423) (lf 136352864600136) (lf 1843423) (lf 1843423)) (node (lf 68727732019293) (lf 882808885621522440) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 10403029131) (lf 3195157) (lf 134151559610406) (lf 10403029131)) (node (lf 33538124898317) (lf 14228676692) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405532717255) (lf 1008901980485484590) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712016103) (lf 8855446079352376918102) (lf 16712016103) (lf 16712016103))) (node (node (lf 1543675923) (lf 3293511) (lf 127556637229126) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 963849490866274320) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51132995625029) (lf 1015860) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129722695761) (lf 860290894329774122) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12550627475) (lf 3244397) (lf 8560226102284798001212) (lf 12550627475)) (node (lf 68723570810909) (lf 7379472334386467536924) (lf 68723570810909) (lf 68723570810909)) (node (lf 12691900407449987481672) (lf 8265096210403906191418) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 16712130791) (lf 108858027212870) (lf 16712130791) (lf 16712130791))) (node (node (lf 1318945) (lf 1008913529384468508) (lf 1318945) (lf 1318945)) (node (lf 127007083520135) (lf 783720896652492844) (lf 127007083520135) (lf 127007083520135)) (node (lf 1153045214564843680) (lf 963880279742267464) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1007727) (lf 97865930522636) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1597573) (lf 8658067569) (lf 8707800028486463782924) (lf 1597573)) (node (lf 1417349) (lf 548916) (lf 1417349) (lf 1417349)) (node (lf 57729796874309) (lf 102266124582956) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876069) (lf 136353669906516) (lf 1876069) (lf 1876069))) (node (node (lf 95117487743109) (lf 3195179) (lf 909820589123387434) (lf 95117487743109)) (node (lf 855780147877691534) (lf 1117009268907638868) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 123709085573321) (lf 136351119769646) (lf 123709085573321) (lf 123709085573321)) (node (lf 15906726091) (lf 108858027065352) (lf 15906726091) (lf 15906726091))) (node (node (lf 83418980840616371454885892) (lf 3227987) (lf 15838576728) (lf 83418980840616371454885892)) (node (lf 16711622839) (lf 9150422809263519252496) (lf 16711622839) (lf 16711622839)) (node (lf 121510330785941) (lf 7896071254737473241142) (lf 121510330785941) (lf 121510330785941)) (node (lf 1990771) (lf 14093639762) (lf 1990771) (lf 1990771))) (node (node (lf 86322065875085) (lf 3424633) (lf 9002956971651933814852) (lf 86322065875085)) (node (lf 11806208975238779568160) (lf 7084369465202851627036) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 53332555817045) (lf 116561118134336) (lf 53332555817045) (lf 53332555817045)) (node (lf 113643749955258445950943288) (lf 127550328922200) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 13221601413) (lf 3162371) (lf 801722103438393364) (lf 13221601413)) (node (lf 1515687) (lf 1008913531129298998) (lf 1515687) (lf 1515687)) (node (lf 127557309112518) (lf 9150485875051465343020) (lf 127557309112518) (lf 127557309112518)) (node (lf 1876165) (lf 16644014200) (lf 1876165) (lf 1876165))) (node (node (lf 9731956875) (lf 3506487) (lf 12348751928) (lf 9731956875)) (node (lf 133602945163411) (lf 702640710196887568) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728595) (lf 900822184887795764) (lf 1728595) (lf 1728595)) (node (lf 132507057823917) (lf 891789698409218060) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1237127) (lf 3490139) (lf 7453331383668640809016) (lf 1237127)) (node (lf 103916399648939) (lf 113259361976336) (lf 103916399648939) (lf 103916399648939)) (node (lf 48934106587159) (lf 9150539923744552026166) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528306159669) (lf 882810542271004722) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 8117414157133615939732) (lf 3408255) (lf 1062964968028831826) (lf 8117414157133615939732)) (node (lf 1614019) (lf 9150449837458353291292) (lf 1614019) (lf 1614019)) (node (lf 121510733455517) (lf 981890280205271104) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389615723) (lf 13959299080) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 40133315338245) (lf 3326217) (lf 97867675353126) (lf 40133315338245)) (node (lf 129204361732267) (lf 105561438314560) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058124478159274122) (lf 9150548925446248644652) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9076870068535266164902) (lf 8265105231896812109908) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10035389081661512728588) (lf 3522881) (lf 111063828348996) (lf 10035389081661512728588)) (node (lf 64325524299797) (lf 8264916043329066860560) (lf 64325524299797) (lf 64325524299797)) (node (lf 133605092909203) (lf 963880277192015924) (lf 133605092909203) (lf 133605092909203)) (node (lf 16175194319) (lf 909808494965243924) (lf 16175194319) (lf 16175194319))) (node (node (lf 1269787) (lf 3228003) (lf 1098979471933505592) (lf 1269787)) (node (lf 68723570860085) (lf 9150548910053085855760) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332287348809) (lf 7822320309438543102010) (lf 53332287348809) (lf 53332287348809)) (node (lf 136355885498596) (lf 891820484734795844) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1319055) (lf 1116999919636250640) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 131951865233436) (lf 1630279) (lf 1630279)) (node (lf 1843297) (lf 8043708267617806041160) (lf 1843297) (lf 1843297)) (node (lf 68727329235005) (lf 1044938474622779400) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 13624270987) (lf 3375389) (lf 1044926379995103270) (lf 13624270987)) (node (lf 1351139265865949196) (lf 15033983072) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 8781650092566125297806) (lf 8855256906177794457646) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175145189) (lf 1080981566635507798) (lf 16175145189) (lf 16175145189))) (node (node (lf 10134659219) (lf 3244363) (lf 120959835799626) (lf 10134659219)) (node (lf 135801968418983) (lf 6863008529720864587792) (lf 135801968418983) (lf 135801968418983)) (node (lf 46734814781461) (lf 1008919572671742004) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577380161132323242064) (lf 936842187357421610) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 14698373275) (lf 3285391) (lf 8707809062073997606972) (lf 14698373275)) (node (lf 103916399599773) (lf 6715398554930970476572) (lf 103916399599773) (lf 103916399599773)) (node (lf 104576584825608357357961242) (lf 8855401027962940342330) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577880247) (lf 936859779543466058) (lf 16577880247) (lf 16577880247))) (node (node (lf 4362346513) (lf 837764092583575587) (lf 4362346513) (lf 4362346513)) (node (lf 8486466157489772093634) (lf 819749693805723692) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 876647) (lf 981894678251782216) (lf 876647) (lf 876647)) (node (lf 909407) (lf 108861046964236) (lf 909407) (lf 909407)))))) (node (node (node (node (node (lf 155653) (lf 2105535) (lf 127552744914956) (lf 155653)) (node (lf 12953329821) (lf 1116999921515298860) (lf 12953329821) (lf 12953329821)) (node (lf 1646665) (lf 927836086473228332) (lf 1646665) (lf 1646665)) (node (lf 1892581) (lf 116562057658446) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 3522845) (lf 111062083518506) (lf 1155085)) (node (lf 130304812884139) (lf 1015843) (lf 130304812884139) (lf 130304812884139)) (node (lf 62127843434569) (lf 105564793733166) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175145161) (lf 1080987064193646688) (lf 16175145161) (lf 16175145161))) (node (node (lf 14161207443) (lf 3440975) (lf 120960238452816) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 7896026197850478526480) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327403610181) (lf 1080980466318344244) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192074449) (lf 12819333180) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 18143888187405) (lf 3482023) (lf 1098981670956761148) (lf 18143888187405)) (node (lf 103916332482716) (lf 819740897712701468) (lf 103916332482716) (lf 103916332482716)) (node (lf 121510733439131) (lf 1080966173472718906) (lf 121510733439131) (lf 121510733439131)) (node (lf 2039929) (lf 945870277333106768) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597587) (lf 8658034753) (lf 103364025614356) (lf 1597587)) (node (lf 56628540203047) (lf 116561319460916) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333810761) (lf 837764097012875308) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315693637) (lf 136353804124246) (lf 7315693637) (lf 7315693637))) (node (node (lf 774698310208405636) (lf 3359023) (lf 115460666966066) (lf 774698310208405636)) (node (lf 1466419) (lf 117660831416406) (lf 1466419) (lf 1466419)) (node (lf 132505178595473) (lf 1008901982364893230) (lf 132505178595473) (lf 132505178595473)) (node (lf 16846250155) (lf 120952655151112) (lf 16846250155) (lf 16846250155))) (node (node (lf 14295474325) (lf 3408215) (lf 129757942218856) (lf 14295474325)) (node (lf 1531963) (lf 7896071233846752313360) (lf 1531963) (lf 1531963)) (node (lf 121510330671253) (lf 7822320307239519846454) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846332147) (lf 14967079004) (lf 16846332147) (lf 16846332147))) (node (node (lf 88521223348365) (lf 3187075) (lf 9003002007648207601732) (lf 88521223348365)) (node (lf 141300197728441) (lf 7084387479601361141788) (lf 141300197728441) (lf 141300197728441)) (node (lf 68725718605853) (lf 136352327729216) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303956283625) (lf 1099008064269221996) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1543577607) (lf 3285391) (lf 9002857866071852417044) (lf 1543577607)) (node (lf 1400875) (lf 13087752250) (lf 1400875) (lf 1400875)) (node (lf 12175328513094792527882) (lf 119858310889516) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7047274535) (lf 954876379022393422) (lf 7047274535) (lf 7047274535))) (node (node (lf 13892706443) (lf 3359035) (lf 107764756545596) (lf 13892706443)) (node (lf 133053390676114) (lf 8264843985735028801552) (lf 133053390676114) (lf 133053390676114)) (node (lf 102158438002440724053245970) (lf 102262903357492) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 130307833233580) (lf 990868890211549196) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 12282159239) (lf 3293533) (lf 8560136028093227171896) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 131951059927056) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 118211661586583) (lf 9150593966940080570422) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306044981) (lf 891813887665029176) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 270351) (lf 109964249595939) (lf 1098999263142838360) (lf 270351)) (node (lf 11953940565910847266882) (lf 7896107269240841109532) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 121510666338460) (lf 1116998269026631744) (lf 121510666338460) (lf 121510666338460)) (node (lf 16846315739) (lf 15838576648) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1188989885118226436) (lf 3326221) (lf 111061815083046) (lf 1188989885118226436)) (node (lf 129205167055019) (lf 1117002671837872200) (lf 129205167055019) (lf 129205167055019)) (node (lf 100949364644900102929432590) (lf 9150666019036560490540) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13282160193960349040712) (lf 8855446078252865290324) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 87970662170764) (lf 3260741) (lf 127556503011396) (lf 87970662170764)) (node (lf 1499191) (lf 783705508321542160) (lf 1499191) (lf 1499191)) (node (lf 8929206032956583854226) (lf 13825065012) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16040911023) (lf 1044916484390510612) (lf 16040911023) (lf 16040911023))) (node (node (lf 3959644179) (lf 3211625) (lf 8117450201319434911804) (lf 3959644179)) (node (lf 35738221977629) (lf 9150593946049359642640) (lf 35738221977629) (lf 35738221977629)) (node (lf 66526426865737) (lf 116560715481146) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023543) (lf 990899676537126980) (lf 2023543) (lf 2023543))) (node (node (lf 1564827) (lf 10469269532) (lf 1564827) (lf 1564827)) (node (lf 98531217821732469624815622) (lf 9150539909450900865052) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106390194929471083827036192) (lf 8265096218100487585864) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 114852675792889672121417788) (lf 114355115524104) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 155655) (lf 2023663) (lf 846753701665669132) (lf 155655)) (node (lf 1843361) (lf 13087653934) (lf 1843361) (lf 1843361)) (node (lf 40136939708425) (lf 1080958476085526572) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 131955220676686) (lf 1925351) (lf 1925351))) (node (node (lf 24740957921293) (lf 3522847) (lf 120957688315946) (lf 24740957921293)) (node (lf 15906218125) (lf 1008919579315667022) (lf 15906218125) (lf 15906218125)) (node (lf 62127843434513) (lf 109962840309806) (lf 62127843434513) (lf 62127843434513)) (node (lf 7315742795) (lf 76972189384712) (lf 7315742795) (lf 7315742795))) (node (node (lf 7748434236364146507923) (lf 3178833) (lf 14093582418) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 819734305340571664) (lf 66524816023607) (lf 66524816023607)) (node (lf 51132995510293) (lf 1080987063388209204) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303419314385) (lf 13288333382) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 51131384569869) (lf 3195253) (lf 891820484265033796) (lf 51131384569869)) (node (lf 516151) (lf 10469408796) (lf 516151) (lf 516151)) (node (lf 120410684874907) (lf 7896107289032050409536) (lf 120410684874907) (lf 120410684874907)) (node (lf 66528440295481) (lf 1044949469739343952) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1409359877) (lf 17249018097) (lf 114359142055956) (lf 1409359877)) (node (lf 12282355879) (lf 8322048052) (lf 12282355879) (lf 12282355879)) (node (lf 114912455614661) (lf 7896071249239915102252) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241477) (lf 136354072559706) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3162419) (lf 134152364916786) (lf 1171471)) (node (lf 63225878454323) (lf 119859854671962) (lf 63225878454323) (lf 63225878454323)) (node (lf 132506252353681) (lf 12214255668) (lf 132506252353681) (lf 132506252353681)) (node (lf 68727060930667) (lf 860280996711710732) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1237015) (lf 3178841) (lf 7674674294856513683506) (lf 1237015)) (node (lf 67624059232299) (lf 864770301614358544) (lf 67624059232299) (lf 67624059232299)) (node (lf 990909030104334484) (lf 113261912113206) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880243) (lf 15571083368) (lf 16577880243) (lf 16577880243))) (node (node (lf 121506840682637) (lf 3416479) (lf 8117504250012521594950) (lf 121506840682637)) (node (lf 1153027620231151776) (lf 9150422815860589019164) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 68725718556701) (lf 7896161332227578953792) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445854497302812360888) (lf 11408850952) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 11208351879) (lf 3416479) (lf 9002893894868871446548) (lf 11208351879)) (node (lf 58827831894059) (lf 981891933633462330) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410416439435) (lf 11543740460) (lf 120410416439435) (lf 120410416439435)) (node (lf 15638257863) (lf 8265123242996786741326) (lf 15638257863) (lf 15638257863))) (node (node (lf 7600842263877932630150) (lf 3522875) (lf 115461338054716) (lf 7600842263877932630150)) (node (lf 64325255864371) (lf 774698304234946576) (lf 64325255864371) (lf 64325255864371)) (node (lf 133605092925651) (lf 954868679756480564) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584211047) (lf 1098983321835044876) (lf 7584211047) (lf 7584211047))) (node (node (lf 12416458901) (lf 3440993) (lf 7748515317645549535288) (lf 12416458901)) (node (lf 1548349) (lf 927820696397660176) (lf 1548349) (lf 1548349)) (node (lf 999917328870719638) (lf 7379562422871689527354) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 112434676557187077582389300) (lf 936852082962071612) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 778267) (lf 878304191582781456) (lf 9003074085033454960744) (lf 778267)) (node (lf 11953940565910645915652) (lf 9150485866255372320796) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 778331) (lf 119860189937736) (lf 778331) (lf 778331)) (node (lf 16846119099) (lf 891813885987192840) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2885902347) (lf 3490065) (lf 120957419880486) (lf 2885902347)) (node (lf 1053944578930204810) (lf 13826023502) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 114912858300559) (lf 900815587817979950) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905372803303) (lf 8265123247394833252438) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 114359947894926) (lf 3211591) (lf 114362497499206) (lf 114359947894926)) (node (lf 65424767508503) (lf 900799095143563280) (lf 65424767508503) (lf 65424767508503)) (node (lf 48933972369477) (lf 15033172020) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129856946281) (lf 1044926379995160614) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10537361547) (lf 3342697) (lf 8117459208518689669180) (lf 10537361547)) (node (lf 68723839311901) (lf 1116971880747565072) (lf 68723839311901) (lf 68723839311901)) (node (lf 12691900407449987498068) (lf 136351925076026) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 7986896951) (lf 1098986074036666436) (lf 7986896951) (lf 7986896951))) (node (node (lf 1826967) (lf 954870333855924252) (lf 1826967) (lf 1826967)) (node (lf 113812943986823) (lf 9150593952646429409308) (lf 113812943986823) (lf 113812943986823)) (node (lf 1013431976714698912) (lf 8043744296414825070664) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1056879) (lf 81373255860236) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 1106053) (lf 9445859000902036996286) (lf 7674737324360576057356) (lf 1106053)) (node (lf 319523) (lf 109955995041827) (lf 319523) (lf 319523)) (node (lf 48933166964745) (lf 9150404810258172526636) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925315) (lf 119860995244116) (lf 1925315) (lf 1925315))) (node (node (lf 95117487743115) (lf 3309863) (lf 6936804527508742930474) (lf 95117487743115)) (node (lf 25841409253391) (lf 963886881576763476) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192721) (lf 119858445107246) (lf 62128917192721) (lf 62128917192721)) (node (lf 7181262891) (lf 105015977410568) (lf 7181262891) (lf 7181262891))) (node (node (lf 46732801187861) (lf 3342673) (lf 134154512400466) (lf 46732801187861)) (node (lf 12953526455) (lf 7896044212248988041232) (lf 12953526455) (lf 12953526455)) (node (lf 102762974726248130400518164) (lf 7379562420672666271798) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153054011731837136) (lf 13960208464) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 85837127663781805736280076) (lf 3252619) (lf 945863679793578052) (lf 85837127663781805736280076)) (node (lf 1564855) (lf 1008892084880834588) (lf 1564855) (lf 1564855)) (node (lf 9224371956933029609626) (lf 9150485886046581620800) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926621024345) (lf 1044950569250971730) (lf 70926621024345) (lf 70926621024345)))) (node (node (node (lf 4630683653) (lf 17248952513) (lf 127553281785876) (lf 4630683653)) (node (lf 15503646887) (lf 13087719478) (lf 15503646887) (lf 15503646887)) (node (lf 1044949476249747652) (lf 109962706092076) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941733) (lf 15033401440) (lf 1941733) (lf 1941733))) (node (node (lf 5301739535) (lf 3424565) (lf 111063023042616) (lf 5301739535)) (node (lf 92487031319405306755432466) (lf 1117024662070427760) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1080987069898670224) (lf 1080963973643681844) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13429734148749317144620) (lf 860288693293219852) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5838659591) (lf 3342681) (lf 9002947954557074407474) (lf 5838659591)) (node (lf 94902964506261946789871642) (lf 8265042144118633463824) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1761367) (lf 136351656640566) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 16376127604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 121508719730829) (lf 3539325) (lf 9003056051943247773766) (lf 121508719730829)) (node (lf 581699) (lf 7822284264148849655836) (lf 581699) (lf 581699)) (node (lf 12839492374438441811996) (lf 8043744292016778559552) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1153058410180968632) (lf 13153894408) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 13356032135) (lf 3211529) (lf 990873288056700948) (lf 13356032135)) (node (lf 90068884532267569981440010) (lf 12885450816) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981897982089117834) (lf 9150539918246993887276) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577781959) (lf 1008919574550937678) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361898505) (lf 3440961) (lf 129754989428796) (lf 44531361898505)) (node (lf 33538930286613) (lf 94567664025616) (lf 33538930286613) (lf 33538930286613)) (node (lf 133604958691475) (lf 13422362676) (lf 133604958691475) (lf 133604958691475)) (node (lf 7449731119) (lf 801722103908155412) (lf 7449731119) (lf 7449731119))) (node (node (lf 12349259924) (lf 3539297) (lf 9002947957855609290808) (lf 12349259924)) (node (lf 68723839311931) (lf 9150539902853831098384) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332287348821) (lf 9150449853951027707962) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641320661) (lf 1044938474623066172) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 86441664369572614215221262) (lf 963877532305375248) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1026930679425286276) (lf 117658213859356) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1827035) (lf 13422788680) (lf 1827035) (lf 1827035)) (node (lf 70926889558125) (lf 891816085010481160) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 11476770955) (lf 3277077) (lf 7305757421183091310630) (lf 11476770955)) (node (lf 59927477723179) (lf 14362894422) (lf 59927477723179) (lf 59927477723179)) (node (lf 113813078204559) (lf 95665833541678) (lf 113813078204559) (lf 113813078204559)) (node (lf 15638257865) (lf 9150593984532266614870) (lf 15638257865) (lf 15638257865))) (node (node (lf 3422724115) (lf 3342663) (lf 129755660517446) (lf 3422724115)) (node (lf 135802102669491) (lf 1008885487811067920) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327672045651) (lf 954876376337989684) (lf 64327672045651) (lf 64327672045651)) (node (lf 111225898279995991999184976) (lf 882810541734133802) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14698111123) (lf 3260781) (lf 9002947960054632546364) (lf 14698111123)) (node (lf 68723570745373) (lf 94568469331996) (lf 68723570745373) (lf 68723570745373)) (node (lf 1794139) (lf 954865383906115642) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 990900776048754758) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214830097) (lf 1080971123422527516) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 95669054717996) (lf 127008023109831) (lf 127008023109831)) (node (lf 843877) (lf 8265123239698251857992) (lf 843877) (lf 843877)) (node (lf 1007711) (lf 101164465455116) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 1138823) (lf 8658067553) (lf 91269397528596) (lf 1138823)) (node (lf 1876141) (lf 1597492) (lf 1876141) (lf 1876141)) (node (lf 44535120437257) (lf 7822257251347178405932) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315726437) (lf 14228095060) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293082253) (lf 3244331) (lf 101167015591986) (lf 95118293082253)) (node (lf 1071961176664260774) (lf 116561319788628) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 132505178595529) (lf 11677958190) (lf 132505178595529) (lf 132505178595529)) (node (lf 15906726059) (lf 111057050353672) (lf 15906726059) (lf 15906726059))) (node (node (lf 10537312403) (lf 3277139) (lf 16375513176) (lf 10537312403)) (node (lf 1581241) (lf 837748703850086416) (lf 1581241) (lf 1581241)) (node (lf 134704470319301) (lf 8265006136212335362102) (lf 134704470319301) (lf 134704470319301)) (node (lf 7852679251) (lf 1564760) (lf 7852679251) (lf 7852679251))) (node (node (lf 103914386186389) (lf 3449251) (lf 990899676335767620) (lf 103914386186389)) (node (lf 11806492703664705601592) (lf 100066027552796) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 68725987057755) (lf 117660629778496) (lf 68725987057755) (lf 68725987057755)) (node (lf 113643749955258445950812216) (lf 129749620613208) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 1220741) (lf 3187075) (lf 8117369114535909539860) (lf 1220741)) (node (lf 1908903) (lf 1080971125167358006) (lf 1908903) (lf 1908903)) (node (lf 127557309112516) (lf 900814491796176940) (lf 127557309112516) (lf 127557309112516)) (node (lf 1892455) (lf 7896161339924160348238) (lf 1892455) (lf 1892455))) (node (node (lf 9731956871) (lf 3522871) (lf 120958627840056) (lf 9731956871)) (node (lf 133603213598867) (lf 7084252365015470014480) (lf 133603213598867) (lf 133603213598867)) (node (lf 50033618231379) (lf 12482723892) (lf 50033618231379) (lf 50033618231379)) (node (lf 131957302051044) (lf 909804096918732812) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1499287) (lf 3178845) (lf 7674692312553558081592) (lf 1499287)) (node (lf 103916399648923) (lf 116557896908816) (lf 103916399648923) (lf 103916399648923)) (node (lf 103367511432038939215151126) (lf 8043744286519220420662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329415221) (lf 936846585403932722) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 8117414157133615939724) (lf 3441023) (lf 1098993765584666706) (lf 8117414157133615939724)) (node (lf 1630403) (lf 864776898684125212) (lf 1630403) (lf 1630403)) (node (lf 123709890928797) (lf 8855446067257749012544) (lf 123709890928797) (lf 123709890928797)) (node (lf 8389615707) (lf 14093533192) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1188959098322862084) (lf 3178765) (lf 101166210285606) (lf 1188959098322862084)) (node (lf 102815948431499) (lf 13423370312) (lf 102815948431499) (lf 102815948431499)) (node (lf 1695823) (lf 963864886579478572) (lf 1695823) (lf 1695823)) (node (lf 1908841) (lf 9150548947436481200212) (lf 1908841) (lf 1908841))) (node (node (lf 10035389081661512728584) (lf 3547567) (lf 114362363281476) (lf 10035389081661512728584)) (node (lf 11363464596172608782356) (lf 9150359758868735950864) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 133605361344659) (lf 981894675969933364) (lf 133605361344659) (lf 133605361344659)) (node (lf 16175194287) (lf 936830092729516052) (lf 16175194287) (lf 16175194287))) (node (node (lf 1946378259) (lf 3260771) (lf 9003074058645175894072) (lf 1946378259)) (node (lf 33539064438813) (lf 963849493416689680) (lf 33539064438813) (lf 33539064438813)) (node (lf 66526963769431) (lf 8265042167208377647162) (lf 66526963769431) (lf 66526963769431)) (node (lf 136355885498580) (lf 909834883244310596) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 1564833) (lf 107212048400400) (lf 1564833) (lf 1564833)) (node (lf 47834058006599) (lf 136349911810076) (lf 47834058006599) (lf 47834058006599)) (node (lf 53332555800657) (lf 8265069196502723313736) (lf 53332555800657) (lf 53332555800657)) (node (lf 68726792364093) (lf 1098981670956531720) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 11476885643) (lf 3391773) (lf 101166478721066) (lf 11476885643)) (node (lf 12684992683) (lf 16107044899) (lf 12684992683) (lf 12684992683)) (node (lf 8781650092566125265038) (lf 819750798014988334) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136904835899593) (lf 9150593986731289870426) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10403094675) (lf 3260747) (lf 127556905664586) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 7084369458605781860368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135158293) (lf 1080977167783411764) (lf 64327135158293) (lf 64327135158293)) (node (lf 13577380161132323209296) (lf 945860936517435434) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 8043618171440365453450) (lf 3375473) (lf 9002956967253887303740) (lf 8043618171440365453450)) (node (lf 106115557073053) (lf 7084333436405832597532) (lf 106115557073053) (lf 106115557073053)) (node (lf 104576584825608357357895706) (lf 963872583160873018) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577781975) (lf 111057050468426) (lf 16577781975) (lf 16577781975))) (node (node (lf 6509830161) (lf 837764093187670060) (lf 6509830161) (lf 6509830161)) (node (lf 7896134315035445444742) (lf 837764092583641132) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 942183) (lf 9150593976835685220424) (lf 942183) (lf 942183)) (node (lf 115457138689183988937637950) (lf 114358605185036) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))))) (node (node (node (node (node (lf 286725) (lf 2056439) (lf 129751768203276) (lf 286725)) (node (lf 15100813469) (lf 94566321848355) (lf 15100813469) (lf 15100813469)) (node (lf 44535120453701) (lf 954857684640104492) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925349) (lf 117661569302606) (lf 1925349) (lf 1925349))) (node (node (lf 15944059559947) (lf 3359007) (lf 114360618450986) (lf 15944059559947)) (node (lf 130303739125901) (lf 1015875) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523123217) (lf 7896071250339426730030) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712016073) (lf 1117015861212676192) (lf 16712016073) (lf 16712016073))) (node (node (lf 12013756563) (lf 3457359) (lf 127557308317776) (lf 12013756563)) (node (lf 1515577) (lf 8264961079325340647440) (lf 1515577) (lf 1515577)) (node (lf 48933972254741) (lf 116556554731572) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419347177) (lf 13154902084) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 33537050976269) (lf 3506545) (lf 8560280145480326545468) (lf 33537050976269)) (node (lf 105565801250972) (lf 837755296490618908) (lf 105565801250972) (lf 105565801250972)) (node (lf 138003542139083) (lf 1116994970491748410) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528440393833) (lf 114355585351760) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 873778601320824964) (lf 8657969249) (lf 107762072190996) (lf 873778601320824964)) (node (lf 10846928735012479320070) (lf 117660831105076) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852041) (lf 7379562415175108132908) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852564549) (lf 14362312790) (lf 7852564549) (lf 7852564549))) (node (node (lf 774704907479523466) (lf 3457327) (lf 11946098738) (lf 774704907479523466)) (node (lf 32439284441139) (lf 1008926176385433690) (lf 32439284441139) (lf 32439284441139)) (node (lf 132506252353737) (lf 9150666020136072118318) (lf 132506252353737) (lf 132506252353737)) (node (lf 15772246187) (lf 127550328922120) (lf 15772246187) (lf 15772246187))) (node (node (lf 14295408773) (lf 3424599) (lf 134155988795496) (lf 14295408773)) (node (lf 33539064487979) (lf 8265006115321614434320) (lf 33539064487979) (lf 33539064487979)) (node (lf 134705007206549) (lf 8265042165009354391606) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662547) (lf 15570108479) (lf 16443662547) (lf 16443662547))) (node (node (lf 103914654638229) (lf 3219847) (lf 9003056050843736145988) (lf 103914654638229)) (node (lf 869299194305118368) (lf 7379535384781250838556) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 68725987057749) (lf 12885917760) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303956283577) (lf 9395339272) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 2617319431) (lf 3293443) (lf 7748515297854340235284) (lf 2617319431)) (node (lf 32438747504683) (lf 927848738104918074) (lf 32438747504683) (lf 32438747504683)) (node (lf 12175328519691862294538) (lf 123156845821996) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 6912794663) (lf 8043744299713359953998) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222791) (lf 3391803) (lf 108864268189756) (lf 11745222791)) (node (lf 1089973376620322962) (lf 8855139796094808195088) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 102158438020455122562727954) (lf 900825483422728244) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 131957302001836) (lf 1044940126306500620) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 14429642887) (lf 3318163) (lf 8707709980683172020280) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 136349106503696) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 135804116164759) (lf 9150666024534118629430) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528305913909) (lf 101161445818424) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 778273) (lf 878287698908119056) (lf 1099005860212703320) (lf 778273)) (node (lf 11953868501719538221060) (lf 8043681221830785957916) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 123160135106716) (lf 113263120072776) (lf 123160135106716) (lf 123160135106716)) (node (lf 16846315707) (lf 16375513096) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1138699) (lf 3375377) (lf 114360350015526) (lf 1138699)) (node (lf 837765199746654346) (lf 109964250021960) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 100949364644899552838074382) (lf 1116987273910353964) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13282196222757368004680) (lf 9150593983432754987092) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 936836693155233932) (lf 3293509) (lf 129755526299716) (lf 936836693155233932)) (node (lf 31339772796967) (lf 819734300642934800) (lf 31339772796967) (lf 31339772796967)) (node (lf 8929206034056095482002) (lf 14227767348) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16040714415) (lf 1062930883168428052) (lf 16040714415) (lf 16040714415))) (node (node (lf 6107127827) (lf 3228009) (lf 8560172059089269456956) (lf 6107127827)) (node (lf 68723839311925) (lf 1008885489690476560) (lf 68723839311925) (lf 68723839311925)) (node (lf 66526963769417) (lf 117660227125306) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121147507) (lf 1044942872669577284) (lf 8121147507) (lf 8121147507))) (node (node (lf 1826971) (lf 10469531676) (lf 1826971) (lf 1826971)) (node (lf 98531217821735768159698950) (lf 954848891231698972) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 141302345474257) (lf 8855392028460266979400) (lf 141302345474257) (lf 141302345474257)) (node (lf 114852565098911132447113276) (lf 127550328864776) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 155659) (lf 2023615) (lf 8117414146134136815628) (lf 155659)) (node (lf 12953329809) (lf 1008913530592428078) (lf 12953329809) (lf 12953329809)) (node (lf 48933703852103) (lf 94566321913900) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990887) (lf 136353267253326) (lf 1990887) (lf 1990887))) (node (node (lf 9887652990688889487364) (lf 3162407) (lf 127554758180906) (lf 9887652990688889487364)) (node (lf 130304812884109) (lf 1080977173353726030) (lf 130304812884109) (lf 130304812884109)) (node (lf 62128917192777) (lf 7600959373956556062766) (lf 62128917192777) (lf 62128917192777)) (node (lf 7315742763) (lf 81370235961352) (lf 7315742763) (lf 7315742763))) (node (node (lf 1220629) (lf 3211601) (lf 120960372670546) (lf 1220629)) (node (lf 66524816023605) (lf 7084387473004291375120) (lf 66524816023605) (lf 66524816023605)) (node (lf 64327672045589) (lf 123153624596532) (lf 64327672045589) (lf 64327672045589)) (node (lf 9445818464107210014928) (lf 13557555274) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 85835946946058649289785356) (lf 3277173) (lf 9002902928456405270596) (lf 85835946946058649289785356)) (node (lf 516143) (lf 927827290380206108) (lf 516143) (lf 516143)) (node (lf 9224371956933029675210) (lf 8043681241621995257920) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528306077785) (lf 1062963868517261392) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 4630585349) (lf 17249018081) (lf 115458653700116) (lf 4630585349)) (node (lf 11745419399) (lf 13087244340) (lf 11745419399) (lf 11745419399)) (node (lf 128106595147973) (lf 8265006130714777223212) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908965) (lf 14630748250) (lf 1908965) (lf 1908965))) (node (node (lf 1140973579) (lf 3195187) (lf 103366441533496) (lf 1140973579)) (node (lf 63225878470707) (lf 1080987068958376032) (lf 63225878470707) (lf 63225878470707)) (node (lf 1080987069898670280) (lf 927841584031383604) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129722712109) (lf 765688908842614796) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 3691175955) (lf 3211609) (lf 7674692309255023198258) (lf 3691175955)) (node (lf 32439015923739) (lf 109960827043856) (lf 32439015923739) (lf 32439015923739)) (node (lf 1098999269653364884) (lf 116560447045686) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846315731) (lf 15838576703) (lf 16846315731) (lf 16846315731))) (node (node (lf 103914386137229) (lf 3441021) (lf 1044943972181147718) (lf 103914386137229)) (node (lf 1153027620231119008) (lf 837755300919853084) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 12839492374438441861204) (lf 8043735284817523802176) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153058410315284664) (lf 11945787400) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 945837291514511380) (lf 13355835527)) (node (lf 90067113590792198824411146) (lf 1008913531397734458) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206509461643) (lf 8265069181109560524844) (lf 129206509461643) (lf 129206509461643)) (node (lf 15638257831) (lf 9150566958536455831630) (lf 15638257831) (lf 15638257831))) (node (node (lf 1187857) (lf 3350935) (lf 12617187388) (lf 1187857)) (node (lf 33538661834773) (lf 6715389541134645952528) (lf 33538661834773) (lf 33538661834773)) (node (lf 118211795902611) (lf 1008911876090232884) (lf 118211795902611) (lf 118211795902611)) (node (lf 7584211023) (lf 765693306889125908) (lf 7584211023) (lf 7584211023))) (node (node (lf 101165808402580) (lf 3473761) (lf 882806687940509752) (lf 101165808402580)) (node (lf 35738222026805) (lf 7896161305839299887120) (lf 35738222026805) (lf 35738222026805)) (node (lf 1108007568553951382) (lf 105565599039546) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 112434528969722038816768052) (lf 103360469073980) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 188431) (lf 900827137522073616) (lf 188431) (lf 188431)) (node (lf 117111478853765) (lf 900805695703154716) (lf 117111478853765) (lf 117111478853765)) (node (lf 778327) (lf 123158724870216) (lf 778327) (lf 778327)) (node (lf 1130536563082215610) (lf 101160975794184) (lf 1130536563082215610) (lf 1130536563082215610)))) (node (node (node (lf 5033517067) (lf 3522833) (lf 127554489745446) (lf 5033517067)) (node (lf 1053944579064422538) (lf 14227767331) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 131405666967751) (lf 11677368366) (lf 131405666967751) (lf 131405666967751)) (node (lf 132506789404873) (lf 9150566962934502342742) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 114359947894924) (lf 3227975) (lf 115462009143366) (lf 114359947894924)) (node (lf 93696104730989123407855654) (lf 9664102416) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327403610195) (lf 16107044916) (lf 64327403610195) (lf 64327403610195)) (node (lf 62129856946257) (lf 12819185706) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12550643867) (lf 3178861) (lf 936852082492309564) (lf 12550643867)) (node (lf 33538661785629) (lf 774704901304713244) (lf 33538661785629) (lf 33538661785629)) (node (lf 12691900403601495457864) (lf 12483264570) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 7986667575) (lf 909835982755938374) (lf 7986667575) (lf 7986667575))) (node (node (lf 1564815) (lf 963877533110681628) (lf 1564815) (lf 1564815)) (node (lf 127008023060679) (lf 1008892086760243228) (lf 127008023060679) (lf 127008023060679)) (node (lf 1153045214564941984) (lf 8265105225299742343240) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056863) (lf 91268860657676) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 1138821) (lf 2105473) (lf 8560181039900245147660) (lf 1138821)) (node (lf 352291) (lf 109964249595956) (lf 352291) (lf 352291)) (node (lf 57729259986953) (lf 7084387488397454164012) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990851) (lf 123159530176596) (lf 1990851) (lf 1990851))) (node (node (lf 95118293049483) (lf 3326247) (lf 7453367404769078444074) (lf 95118293049483)) (node (lf 11142328850567594852366) (lf 981901280086278228) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12396716473473078771784) (lf 123156980039726) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16040960235) (lf 103360468844552) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182981046450943836164) (lf 3162451) (lf 14764703832) (lf 10182981046450943836164)) (node (lf 1515703) (lf 8264979093723850162192) (lf 1515703) (lf 1515703)) (node (lf 121510330785989) (lf 105565330604086) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153054011731804368) (lf 13959422032) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 85837127663780156267462668) (lf 3375481) (lf 8117513256112264724548) (lf 85837127663780156267462668)) (node (lf 1564847) (lf 1080949679992504348) (lf 1564847) (lf 1564847)) (node (lf 9224371956382669815962) (lf 900825486912454720) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66527500640313) (lf 1062964968028889170) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 10000375941) (lf 17248821441) (lf 129752305074196) (lf 10000375941)) (node (lf 15503515783) (lf 954870335600754742) (lf 15503515783) (lf 15503515783)) (node (lf 114362699792580) (lf 7896107278036934131756) (lf 114362699792580) (lf 114362699792580)) (node (lf 16443547845) (lf 136355548954736) (lf 16443547845) (lf 16443547845))) (node (node (lf 3154239499) (lf 3359031) (lf 114361557975096) (lf 3154239499)) (node (lf 102816619585683) (lf 131954482577520) (lf 102816619585683) (lf 102816619585683)) (node (lf 8855446076609906933904) (lf 100063880069172) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13429788191944845590572) (lf 882810539720867852) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5838921751) (lf 3359067) (lf 7231970454783723536440) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 9150485859658302554128) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48934106587207) (lf 8265069186607118663734) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007157) (lf 16375513183) (lf 2007157) (lf 2007157))) (node (node (lf 6936696433977169445004) (lf 3359103) (lf 1044949469739286608) (lf 6936696433977169445004)) (node (lf 614467) (lf 8043645193033766928412) (lf 614467) (lf 614467)) (node (lf 123709890978005) (lf 8265105220901695832128) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056315) (lf 13288128520) (lf 2056315) (lf 2056315)))) (node (node (node (lf 891803995751956615) (lf 3227913) (lf 9003001981259928535060) (lf 891803995751956615)) (node (lf 102816082665643) (lf 13087801408) (lf 102816082665643) (lf 102816082665643)) (node (lf 1053955576127045770) (lf 954857687324721196) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577781927) (lf 9150666037728258162766) (lf 16577781927) (lf 16577781927))) (node (node (lf 18143082815497) (lf 3473729) (lf 134153036005436) (lf 18143082815497)) (node (lf 64325524332597) (lf 7822194185559232315408) (lf 64325524332597) (lf 64325524332597)) (node (lf 133605361377491) (lf 927851479636181044) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194347) (lf 882786897200971796) (lf 16175194347) (lf 16175194347))) (node (node (lf 12349341846) (lf 3162467) (lf 945857082723811384) (lf 12349341846)) (node (lf 33539064504365) (lf 954842294161932304) (lf 33539064504365) (lf 33539064504365)) (node (lf 48934106603593) (lf 864793391358541882) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905641205973) (lf 1062954528037240892) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1319067) (lf 1008913528579162128) (lf 1319067) (lf 1319067)) (node (lf 8412670170696942895236) (lf 119857237147676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1827031) (lf 7822347338732888768584) (lf 1827031) (lf 1827031)) (node (lf 68727329366109) (lf 103359999082504) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13624254603) (lf 3293461) (lf 8117414160427787976742) (lf 13624254603)) (node (lf 59926403964941) (lf 14631329882) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125297862) (lf 100067235512366) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905372803301) (lf 1008923972597448790) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5570207763) (lf 3162443) (lf 134153707094086) (lf 5570207763)) (node (lf 135802102669479) (lf 1080943082922737680) (lf 135802102669479) (lf 135802102669479)) (node (lf 51132995624981) (lf 963883575726948404) (lf 51132995624981) (lf 51132995624981)) (node (lf 13577380161132323242088) (lf 882798991828877354) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12550627467) (lf 3309933) (lf 945859281747066940) (lf 12550627467)) (node (lf 106115557187757) (lf 774704906136551452) (lf 106115557187757) (lf 106115557187757)) (node (lf 51133398278219) (lf 8043744288718243676218) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130743) (lf 1044943972181205062) (lf 16712130743) (lf 16712130743))) (node (node (lf 4362346525) (lf 1116999920441557020) (lf 4362346525) (lf 4362346525)) (node (lf 118211393151111) (lf 8264925065921484406828) (lf 118211393151111) (lf 118211393151111)) (node (lf 876645) (lf 8855419050058031251528) (lf 876645) (lf 876645)) (node (lf 974959) (lf 103363488743436) (lf 974959) (lf 974959))))) (node (node (node (node (lf 1204359) (lf 8658067521) (lf 93468420816916) (lf 1204359)) (node (lf 15302230148) (lf 113254932578339) (lf 15302230148) (lf 15302230148)) (node (lf 57730333745221) (lf 7896044227642150830124) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852597349) (lf 119861129461846) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049477) (lf 3309867) (lf 103366038880306) (lf 95118293049477)) (node (lf 1071961176664260750) (lf 981902379597906006) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 114912858284177) (lf 9150512897748741242926) (lf 114912858284177) (lf 114912858284177)) (node (lf 16040943819) (lf 114355585286152) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295408787) (lf 3391829) (lf 127558113624156) (lf 14295408787)) (node (lf 16711688377) (lf 7379562399781945344016) (lf 16711688377) (lf 16711688377)) (node (lf 117112149942421) (lf 8855301946572114755638) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852679219) (lf 778328) (lf 7852679219) (lf 7852679219))) (node (node (lf 121506572230805) (lf 3473785) (lf 1044942872669519940) (lf 121506572230805)) (node (lf 96718788228421268288241696) (lf 8264961085922410414108) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 53332555816989) (lf 119859653066816) (lf 53332555816989) (lf 53332555816989)) (node (lf 113643749955258445145505848) (lf 1044956066809110620) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 13221666949) (lf 3195139) (lf 7231970434992514236436) (lf 13221666949)) (node (lf 15637880999) (lf 1116999922186387510) (lf 15637880999) (lf 15637880999)) (node (lf 1663051) (lf 113261241024556) (lf 1663051) (lf 1663051)) (node (lf 7449944167) (lf 8043735292514105196622) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745239183) (lf 3178809) (lf 127555697705016) (lf 11745239183)) (node (lf 102266796662930) (lf 7379400270195359711248) (lf 102266796662930) (lf 102266796662930)) (node (lf 63227757748243) (lf 954865381221548084) (lf 63227757748243) (lf 63227757748243)) (node (lf 1080994218402152620) (lf 936825694683004940) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1761431) (lf 3195229) (lf 7748479288848530505784) (lf 1761431)) (node (lf 103916399583387) (lf 117657408552976) (lf 103916399583387) (lf 103916399583387)) (node (lf 103367511432038939215052822) (lf 8855401025763917086774) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727597867109) (lf 1062947375842844722) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 8117414155484147122316) (lf 3473791) (lf 9003002015344788996178) (lf 8117414155484147122316)) (node (lf 1663171) (lf 109961632350236) (lf 1663171) (lf 1663171)) (node (lf 123160135155924) (lf 9150593972437638709312) (lf 123160135155924) (lf 123160135155924)) (node (lf 8389615675) (lf 720904) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 9740205138888510980100) (lf 3195149) (lf 103365233573926) (lf 9740205138888510980100)) (node (lf 129205167038635) (lf 954873085252239432) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535523139655) (lf 981879285088993324) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528037642343) (lf 963886876812034132) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10035389081661512712200) (lf 3178821) (lf 115461874925636) (lf 10035389081661512712200)) (node (lf 11363716799950966136882) (lf 774698309066784784) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8929206034056162730178) (lf 1008916274136809524) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16040943823) (lf 945837291984273428) (lf 16040943823) (lf 16040943823))) (node (node (lf 1946378251) (lf 3309923) (lf 7305793462074738245692) (lf 1946378251)) (node (lf 68723570860077) (lf 8265123208911926280208) (lf 68723570860077) (lf 68723570860077)) (node (lf 66526426882121) (lf 8855337977568157040698) (lf 66526426882121) (lf 66526426882121)) (node (lf 1117027414004498644) (lf 936856481008582724) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1826977) (lf 107212853116956) (lf 1826977) (lf 1826977)) (node (lf 98531217821735768226848834) (lf 10469998620) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 106390194929471084095537232) (lf 9150512912042392404040) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 114852675792889672658419804) (lf 107758045659144) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13624369291) (lf 3440925) (lf 103365502009386) (lf 13624369291)) (node (lf 11611234445) (lf 16107044931) (lf 11611234445) (lf 11611234445)) (node (lf 8781650092016033906830) (lf 102266258800686) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712016101) (lf 9150666044325327929434) (lf 16712016101) (lf 16712016101))) (node (node (lf 12013707411) (lf 3293515) (lf 134153975529546) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 7379517363785671557136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133264076869) (lf 113258019799092) (lf 51133264076869) (lf 51133264076869)) (node (lf 13577380161132188991568) (lf 12819251250) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1286173) (lf 3408241) (lf 990895278289256508) (lf 1286173)) (node (lf 864795044787617948) (lf 7379481341585722294300) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 104576584825607806998102042) (lf 8855446063959214129210) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16577781943) (lf 990902975072010314) (lf 16577781943) (lf 16577781943))) (node (node (lf 6510092321) (lf 878304193461829676) (lf 6510092321) (lf 6510092321)) (node (lf 8486430125394151096454) (lf 864785690750517292) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 942187) (lf 1008916276016054344) (lf 942187) (lf 942187)) (node (lf 2105595) (lf 115458116829196) (lf 2105595) (lf 2105595)))))))
set_option maxRecDepth 524288 in
private def p38629 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fec8008fff07c614dc47884c5123b211448e48af877600a4003800304a2226c42088ed247622bc7fd523b8012000491cc64307c548de31d8029043d48d6333896590822592919c6670bfa1d2a916c19101aa033c91652318c5a4842917c537098948b60bf802f005a00a43488851051a0a2490a921f123e405c915d107240708f483350178776484405183d9206a3cb4892807300ee149428f90fd223e44442c887dd0aee38ba48fc02f21ca08f48304881864e1c7c15a485182fe486a348c02b0d21213e219842d202d1a46802823d1fdd092642088ec832302cc06a805b016a033c0c8817f049219140048001000e08a444a884911e60f8c01780290d22486c13f9081210e420c426c3bb0c7622ba348c645001200040038229112a212447983e3111e20f44b1802f005600b401486911ff20eec31d8fed1ffa3fc47fd8281085a401c1eb861d0a52199c80086938f1e4022348c029049e17de31d821e8a271a34222424f805e00ac7fc4249805e00a40e880ab04fe420490a908f2422421a0e8c02f005600a490190051ff248447fe41918166035402d81d303a2072c0e2802f005600b400380030002092444086450452223c448883d108224f44b1889b1232094412785f70bfe1a3c34886930d2a199433388210df625f44bf898310a221344278937136e21f448f894f0ffa063c0c887690f161e1c1b08512a45325bc35b5227888a1d9c44f52218d6e486647b9013934a25ba440c881049209140bf80b301aa016c056802f0052001c001921920260a341449215243e488444888411136094434790e7244b44949089108a44300bc90a8221005a00a40038001044e08a41728647240e485c90890a3205a3c5487680ff23ae14a414d842f221631b412082d7216d485e85090dd1e0e4364813829b086231b48fa921705ae43a2903d0e521e6481c883521fa18a432c90890d2a02702d406a80b30492016c017802b005a00a40048007000600049019221243e094412785f70bf617fc1ac83610452223c44a883d1092262c47983e320263fe41dd827b07ae13a43a892239fda14a4804521f805600bc9018029000e000444d8841112208a432390131ff20eec90f5013805600bc9018029202e40649039012a44300ac017920301aa02cc12492190052001c0018001200a3fe41dd921d0d1e094444d8841112208a4323921f84f60f52902c9a711212206124817f0166035400380030002220411488911082226c128824f0d1e0c9c902921f05120a3486a521f805648767fb828b200d22060038003000217ec2fe864704a2226c44e884110862244458822705ce220490c5211877610cc1ea520b8c6e405629483d8910300bc015802d0052001c0028881064e0ad41689215242e0eec9058241216e408c85990c308624052905c3bb206a43cc8839127085a405629483d69103220414490af114709048694881a42240122bfc397053509ee219842f2029092605980d500b6074c0e881cb038a00bc015802d000e0004124921d0c8a08a44478891107a210449e8963113624644ac827b0bee17fc34786910d261a54332866710421bec4be897f13062144426884f126e26dc43e891f129e1ff40c781910ed21e2c3c383750a27482c2f285130afe16ba13dc0b303a2072c0e2802b005a0024003800304aa0d740c7887b1102214442788c511460cdc13d87c10c3a180a90ec271243300bc0149218a43700a40555207877622be21683d48ecf212447f424984e202cc02d81d303a2072c0e2802b005a00240038001240e486c3228229111e224441e884112c625644578327066209240c7887b1102214442789b7114609ec30e86030cca199c3b386ed0de21ff290dc17f240b033c017802b0052481290cd215043d22be457889b000e001400182b50bfe095290bd0e5048242c290ac62f0c764392909c9a5111d48461208ff4a41f223c4d288bea413265444e52078166072c0e2802b005a001c001800106de063c440884f114609ec3479207044e2244420889b04aa0ab400080b3000e089c448884112b24822906c6450ccd4826015836f005a072c0e2818f1102213c451827b04e205fc067802f0052002400392090c061874902520b83a6072c0048005099213142d1857ca41305fc017802b00521914902c0ab2409481e015836f005a072c0e2818f1102213c451827b0d1e09c40bf80b3019e00a4003800300020a9c12a889b108222441148645015600bc0158029240b087c901c62f0c76404a900c94f23ff261443546c78286051c01346c38d8e181c3614141828a050401351fd827604e401343ad87220eb28fdc0b301b947e646289b9135147de1c483a096a703fc1614763900a200c12c829e8ebb1d8c304875c86af0d5c6a84b4f96aa2d4c2ae8b4ea3eb03fc8f9c729058547c60ec81e103794556100913d827a055a89ac16d02e21162897c61f0f221d2a896d12f226a44b41689154a26b0b5c1649134a25f44bc89e82cd22e947be2058423083e3f828f6c60f057208e28f5c8050ffe09741a451e9878245f45398a77097a29d28f3c8050ffe05bc1a351e5a1aa1bcc86951e39b9e125459751e1891e121470551df809a477602881f0a3b70c5c09e8154a3b300ec1ec51d7806e04aa8eac4ed09fe41428e9c3b30a0e0f1a8e8c27904ea3fc28e7c1ff073d) (ReplayFast.packedGroup 6 0x115a922c391075d490e0e580daa48301dc22c523f8f8a13442c9523b8d46186291cc6290d361b0291bc5cb03fe48b42f1922f91b225464a98950a45b07fc1d1522b806e00a40135225827a082c18a8156a43f1f0c0b48336a4370e4c3e586d71029485e2e985bd0bdd48562ea83930f9a2052908c03f07a9482e399810b0585070605f820f01c906fe0df81d70381421630190850d6d481e169851101ea046a8eec64700960f9242ac20902ad1ed64d388548f631ed440087b0a34f1f5c35b5191805603640475099a032237a84bc603210b25bc4d28956a02f1f5c2878750a02b1a3435a4f398d1e09dc35a48758402054a422c8e5108a21d408b4f2d87923c2e35b8b7f91c625ce4ca897291e71f643a8489991e6226248fc78102920c0247bc8f711e7269446f48ed8e0e1c0440a48eb89fa03dc08d489b8f0205242a7489781ba26ac4d68868911f23dc4d2885c8f431e843d28814909300ec1ea48438db61c52420c1db03b20a8440683028e331b7415047138ba617ca06ac3bf01a91a460a682b3829607c20e8c71310061c620c8c68d0d6d0356353808108ad016e3e58344800f001c00282b2805303f407d81f0801302d402d80d501660644004802d03a218ec1dd802907aa0f642748691246e0a3414490d5221240dc21688ff0a4a446c87a91292242405491d46918c7600a491b828d24490746017802903a2439c13dc635043d093e3338227a416223a0e8c28d21cd00260158ffd049e0eec014863b07aa0744015802d085a3fec91d88ed108224647f680290c760eec1ec84e911fe147c004800520123ffc800871d245d0746127863b077600ac014869111e609ec1ea4191832202cc06a805b016a033c056822703a10a7e1cb829e907b1764373847e8a27066c0d2809703e203ec0518027033606948ee4227805a00a41138843077618ec289883d04e209fc816901f247e0f5444d842d108240a4476923a907b00a431d83bb0c3a0f540528077205640b4346842d109240a4818901d0c8648ec11d88eb204620f43cb889192c6199a289d2370c760a24138827f24360eec355802911fe0f541ec84e91122144c0cd81a5012e04840138897107a247c8398f351e72477248fc61d0fb2421244bc89911d648fc91d9087085a420a448c61d0c8a49044478891107a21044b1889b0cce48fc849878f2115210e017802d1086409a159c71f0565212600480032482224442088f90889210e0178029108609c413f8f071e16420491f889b1082224447692412476418442490d90336069404b83bd00aa07c407d8026908700a410f861d005e18e401480ab014a06bc03a8077218a425c8c890808537176423d4227805a00a4113829b0c763cb41138843053700bc0169027005e00a444b827f21ca43747838f0b123e0884479829b21b20ef42188b7f0402066c04b91fd03e1225e10f862f0c72469a113c02d0052089c31d88971e5b40d4908902c912f210c113484b9096225a421c63b07761aac017802d005217dc1ea83d90512487c42188f324560eec90890171e523cb4837819b034a025c09081f100a2009a479c009000e0004323822907c622c644a8881928e23ca421d207242210bc8764227805e00b41139099204d089e017802d0052001c0008271051209fc90a90e5243e420448f923f0442226c44e8841108622444588229044e220432382e5242d42660178029015602940d7807500ee087c84b86230e6e18bc8b391912131074605980d5016a0742809d0131131488e3fe86fd136e22be4dc897c909f269447b41d1805600b401481d1049e0eec31d922307b1074602d8029049e0eec31d83d507b2074491684e90c4600ac00480010a4a213c7fe9239200610b43eb8ffb115e190c1f19019907a23aa427c02b0c8a4904447883d12c6199c3c7900084f7213c13d9018a483001c000864504512206003800505a22202916c02b005a3fb2914c8eb241726944b148ff8776482a428c9a511311d4e12488f8832348b40c8817f0166035402d80b5019e00b4014800900021d4c42483bb0c762144138828d051209fc289902d206e407c91f83d5113610b442088ff2051144e31d83bb00520024000851321aa44241ea83d9085a13a4292852921ea446c89091290c860f8c80ac78f0fb6187c80a88ea8a2718ec30e921b24820eec01480a307b201dc29285292246144c84987dd107a1a3c91452418fb2187431d83bb0052028c1ec807709d2144c41e9085a47222ba289c0090006226447b923f0a26421291fc00700061a3c12852398f1e1e4485d823b20d5486e1dd80290012001c001800120fe432c347825107aa226c2168841218e23fe4769238909300bc01480070006486c138828d04fe439c840868f04a2227c42488ff014600240018077088a436a91ec13f03e1230e42588c2a3230024003800304ea094444c889f107a21244b788ff0d6e11143ec9190a12f1a3c3469096a02b20f4457c963131648ca3a9d22d032202cc06a805b016a00ac016824f0c7648dc1388fed1ffa3fbc4578ff1050209f48038ff70c760eec014823b1fea1d4c80a90088ea718741dd80290fb20b5c3c883d90012001427485250a3e1d4c8018fff2002262c4c6871d107a210448b892f098e167c2b948af877600a40048005000222bc2fd85ff07aa0f6421684e90a3e)) (q (ReplayFast.packedGroup 6 0x257e4e087fc92bb26f43fe495b936e1ff2301c95d0c0525664ad860292af2564301488d92ae180a445c95f0c05075644581d4910f22340ea4847910e0752009c847002520fe41f8012907720ec009487d83f2172c2f1894b135a21f40b0819313561efc3f18949137223141698336a65300fc2929324866b0e2c19a433787160cda19cc38b067115ee2e6857a8a7b173c29e45418b9e150229fc5cf0a7d11862e8846088cf174423344658ba21192221c3b70885111e1db844688830edc22044c78772131a2f0c5cb0bc1177e2e585dea3ab141c8ea530587764c1297cc1ff25f117ce2e985f2875f084c1d749618ba625828ecc3bb23b14b261dd92c8a527175c94952c387824b0a936c1fd24d948b6415922ca5171a549455257877e495a92cc3bf24b149863999260a4830efc9205217840e485a90fc38b243d491e1df9246a3bb0ed48ee521187764842424c3bb109148fe2ea923e8e330e5c38c405b8726016a14ec39705390a8e1cb82a288ff176423f5327877e47621ebc3bb07ad0f561dd83d48b1f17542c743d387760f4a992c3bb07b10f461dd83d088b70efc22d4455877e1152229c3bf08a511e62ec847888ef176423b447d8bb211f217fc39505fd0c0e1ca8302860b0e5418244df8782137a1a5c39306950d161c9834486870e4c1a144e78782139a270c3c109c110061de84008aa7175c2a945518bae15422a7c5d70a9d0bf61ca82fc86030e54180476381861d8a201c3bd08050ffe1de83fe87f70ef41fd43fd877a0ff222bc3bf08ad11661df845889cb0f04272454b8bae152a2a6c5d70a990ea61c883a8874f0e441d345ef8ba617ba2cbc5d50b2d164e2ea85928b2317542c845958baa165289ac3bf226917b62e985ec8bd7174c2f545f18ba617c297fc3bd25fd4bee18d92fa9137175c44d491f872a247a991c03b246123fe01f88fea64318ac3ad531f820204aa444c88903a94c7601a83ca90ef251c43b8118a637183c3ad5319827e0542494c953125122e64ce88b8a62f1b74388531584020542989c20901d94c460b781b6a61f1d3c1e5930d91ce2642985c0f525b94c2610283aca60f082c1d64657a4fe2642327c6570c9e1eb2982c63307b14c0e1068156a603015421c52ff80aa196420152fd818e030c01343cb87660f2a97dc3950eee04f418052f98b9620ac2f052f7a06643440c39002a3d705dc8f55049a09213bc2848505208d412697b84fd09f2412297bd04f0a224652271c3c109c54bd61cb80bf0e314b5e09f92d6a5e707dc1a992f182c2064a977c4fd232d4bb60fc89550326221646e8884a59b07fc96652eb82d21f0c25e857aa5d308240a745e58b961792973c6d90dae1862972c395027a0bf2971c94d133726744cd52e1a09a468c278919aa5bf415c8d284fb237d4b761d98035023249e41e544e38e66138a96dc3c1077614c296cc16d012e06da96bc5d70efa0fbc2a852d5a1d240e427d9114a5a708340a944e38216138a968c5a30b5239f2967c439087a11a420152cd8b9620ac2f0922f23ed0d1e1c98346a59707840a74961841a17ba450c68f00d2180c1288961119e2282964c04107b14b1e43a92c5840207840dd52c382021392329c6570ca62052960c3c10202138a95fc3c109c54af632180490cce4aee03092b992d621664a38858915f04f418148a5915e229295bc0b305310d261c98348a56b05bc0de52b390321d0c3f152b18406027407542a1872e0a82957c391040a0e9a956c639043d4aae7f88ff704ea401a954c6210ccd4a9e14e92a58dca1b8430c52a38a6e15ba1e3c3b3078d4a8610b806904a517ce25388330be54a7e21e843908de100a94ecb2f177e023461a519fa53a467c20b918c913309dc44c529d884610348d743af906e0eba94dc4230c420f2a94ccfb101b23fd294bc8070ffe1eca94ac81b0fc54a4e09f854ea5230e4c39287290695489e1db8695244e4a2a947c1d703c20542946c3930e4a1ca41a2528b842e01bc1295289851249f2943c75d0e4e14b2942c62507992266312868f0766085c034803304a622641e648e7928e239a941c1d703c2055a940c6390eb549fe4a38876a4fb00e410f527b8c621d6a93cc8e910f3233c43c489d8c1a183c3e74893822a064a435c5630bc111ee2e984a3018211ea1d5c391106e084c1d5476d892a07f441385cb0da20e3c05983251292253c4dc8985110e22944db886b130649d414c80db01ba1bec37e82450c8a011c034802b0d1e1874129889f113a251c4ca884712b6224c0098603045604bc3b681d50ffa056c3db8348a4ef20dc10983aca4eb1b441c780b3052d49ce4d589ad12fd0e8640e838903fe0dac1d052718da21acc37d526f903e0e7a936c5cb104e12542f14513841e0eb2026c09d012e144c0268026a4d70ecc31283c8a4d33fe414490c4a32301a48c852678c461f6435b4159906e0562932c5090231498e151807b0196115a456c9a5115903be62386b31c6903a607781db01d105662e982130be505560aa81d902b1498608584e685e30e34178525f8f6a2382916c3892459497601783c8a4b70ef402780cb08050aee013814105760c0292cc07708a9495e0b8816d08a9495624a84891675494e468925193722292927c94b249b26b443e524b827e055a924c6fd015722bc48140a7814e005c055524780ee) (q (ReplayFast.packedGroup 6 0x51260f48302a88f132c44d544582ca0cda9efc37727bd510e12b934181964d02a20c08f287f2194474401384a6011c009889ea76304449d8543d8cce50ee4b288e0a873088432e8242a86f00ec98254358f96097c1a454038726500aa19d185208214448b15431a6661782a17c1e301d950b632a84008a77233c0b187bd03aa14ec2bd542b82e216e40de5429a3fa055aa13c6070c261d7a9c3c26b04ce1a9c9c354258c0e09aaa0bc25d282d508e493894ca8430fb423e443587d210d2a0fd1f7032a507644188d8a83702d406d541990661c4a9f0c201036d4f7e9f08257075a075c0ed93dea82f0adc0134513906a144aa0ac09d2745504e12293dd82c24f72a08c16b02da009aa07c13f0aa14f761b093dc85f30be4161540d92fa1beaa05c201024a4a3c0db54098cba10e29fcc6d1016625244a7925123fe260c93a93f901b525e64328978a80f1de440a54058daa118aa01c7c7068e1cb63968814a80308149ffc83507594ff636a8296a7f7081495a53f984ee1bea9fbc03d043d4fd646c89510bc94fce3b3888aa7e300cc04853ef8f960d229f6c20102ad4fae2658593100e153a9f4c0b30da24b829bec36d26f94f9e41a9306a7cb02cc06d53e38b5620742f153e184ae1ffc401834903c64e3a9efd38f10120d229eec7bf067148f62eb923ca7b7207c9ecd1f727af1f949eac98f11a54f4e091811d004d4f46116830303d21c629e7c09d27894f36493853ea79720dc9c453c98122199c4b2885ea78f04940aa536183fe4d829e2c0bf27454d3e9a786faa787132c9495335904e4cd4936497192ca25c29e0c30702a94efe2bf82a10dc209b29d4c20927524e8a9dec09b01d14eee0a08302a77302e423253b790de036a927c5ab249d4ed641a9388a7671f342cb538984164e229d8c15d0325493e0fc8495011a49b4927894f039647fc06d53af8d7618629d6c09b012a009a9d5c1db275307a40a753a787ba4e963b781370a7d4e8e10480e4a74312549b0539f827a0c029adc6cf26b54e7605a8465082e1bf29cdc01905854e6630482c2a72f02cc9c95395806e028a9c9d1f726d2036a15ec7c705794e4605e80ec857b05cc15e834aa71b1b449c6538f84ae0a7a9c6d36d2717262437d5389863a49129c3c17b0b29221644289b4a70b076c0f48150a7074cd42f15243a48606529c0c63307a14dfe9b491f6a6fb207c8fb537b840e1c4a9bcc1710b294dde3678462a6eb1964200537382c616943de857ca49f07e49275349840204940dc50178f7e405c368824712fa49444629349052d4dc60bd87cd0b291bfe1f4847d101a154237cc6ff0fda1be29b7c1f90bc54db60fb936b905247da9b4c86d11b14d9e05f829ea6cb20ac8fb524fa4da493c0ca536392a222a29b0c82b23ee4d7e91785e2a6bb04f40a9535b816a118a9acc9830df94d5e36783dd08c9262646d8988a6ab08442f7535389524d461088712a69f4d142f2534d840e17ba9a5c0bf01c94d260e58338a68f178c9a2c951130d4d0e36e829ea6831b9c14f533f8daa0a6296ad04925a94cf606e886f0df94cee48e88e4a6731ef42bd5337824a054299ac7e52667263c4a55331a4da4cbe90080dc875f0e441d7532d91ce222a995d0c120fa42c444c8ff4a61f004c44552eb83aa257a970c0db0df621be4378988a59f1b6c23e52bd8c4e4c3a387c6db0e1d4ade1f48550a54f02d406e529b9f4e3f1413b8faca50b40148928277211d49c64c186faa4df1b7414e5265919a2552931c10b0e660b1292ec015003e04aa91bc7e30c461f923b6c3930ed9013601b804ca4670efc96748a1842e228215dc3950575489e31886bc9e5b0ecc79652078c3e48ca457c395115d47ee1cb92a6a3a7105c95e51cf877e498a8d3d04925c14646016926490d7208c4355017903649c24e1c623202d270631191a6937f0e2491b49bd8b9a4baa4dcc02f253526b6037922687b30efc1ec49ab871e4ada4d3c38924dd26961d99284933b0ecc92e499584ee46424c2c8350e2921060ee884092a700d490343a387120e8a14bc38f052d094e10b825284ab085c12a4251842e0942224c3b70891251e0fd91fa8bc7172c2f143df876a0f7a1f2c3b507c90bce1c682f2845708541154229842a08a214cc38f053111161db844485df0e3417742b584320ad249dc389239d0e7e1c4839e873b0e241ce439b87120e6a1e4c3b30791237601a91d2878b0ecc1e243cd87660f32262c3b909890f861da83e087c70ed41f143e7876a0f9a260c3b9098113261dc84c889870ee426145798b9a15e22bec5cd0af9118e2e88462910f237444348db91ba236a466c8dd119922f646e88bc91572374455486f91ba21ba0eac95303a924864a989209107254c441490992a62422467c953127521b64a9886c90cb233c432485b919e216a009c947002525164a3894490c7251c4314983930a260a483c985120d229e4c288a6916b267445a4927933a249a4c7c9ad135524e64d68938918f26b4463495b9372256a423c9b9108d24de4dc8936924726e449149039372240a462c9b9118922de4dc88b692f725ec4c7494392f6250a499c97b126525064ca89409223265448848fb932a23ea430c99510c124be4d3892e921f269c487488d934a223241dc9a51075245e4d289168ffb26fc3fe49bb93861ff24dbc9bb0ff9) (ReplayFast.packedGroup 6 0x551c79a8393072a0b0430480f125123ac2078d5911e760e541c982c10c260e5c15f802104de3a2c768871b01e23adc16382251dea3bf46628ef2844b0b6434782250fb23c12112cee9042a0e541cb839118ea334c65b8a2d044a0c34446898b0e993a2eac88ed107260e5415f82c10c12184c1cb802104de1c6c0788f3b1d6e0b1c78385111d164a2474a8f189d170ecc77482151d6a3ab4120868f1d163e947634e958a220ecc7748215198a3d0477982410d1e3a547a98fa5937219149964cc58a2200d41c9839105b61f644798cc519a626441a9954e9e773cec7984f6984fe542279dd5171d613b3621192dc9d6f3b3431386231d6e545c7b44ecd87260e5479d86252a323b34a8b8fa4ab331a3c35a5597803a0292acac0190042028aac9c3cd16fe1ad2abbc6292aed23ce27e871d11e53cee1528f3aab230e4c1ca9470ab1f011c030558d8f221d3aac5c68f138156262bb8446ab0f017cac2d2b90cc9560e3cb8666ab03190c332419192f20642abfc753088955f644f88632a2555ee39392beaaf300bc1e5925f00bd55de38486889dd33ba411d94fcaaeb00bcaab5573847255c600a821eaadf1834362556d8c1a1af2ab5c6130d792296a7b88a5135555a634d9246aacf05fc2e3530b8a224c2aab2c79119e1558e309875aaac31c9c0808521257d3db602480609e770e4c1ca8f6d2a323ceaaafc069011d557680c88df133954f6024953caab71a9c040826eaab32674aabc8e92aab216c030495792ae199aaa9c85900c15546347888caa9f49fc08d554d8d2a1112aa5c015264955263068456aa4b03d416995252323195c8c8554787260e54a8c55258c3e0b4ca9243e587ca17f42625545923a23c2aa1c61f0f1e474aa92c71f2a49550610b80f52a7f20eca9ec85300c154ee32c8055047154e634087aaaa6f114c22a860d003a08e2920c69b248154d600e80a2aa6750740c955318c5a4ca2a97c46901a954b632183deaa571604920552980de1a54223552780d60242a92c78f0a121d3aa90c6372a41548e3938758aa43148c8ec42c787260e540858733058d547e34d86bcaa3b1294076550987260e5ca84551b861a046432b874eaa331ca416055178c6a0a3493e551586a63312a89c06901215446315875eaa1f06c48eb550d8e4e1d82a85cb89170e0d545cc550980ea099aa83c4170c86541602483e4aa07102c32192a8aa03193420054ff8e4203e426254fd83d607740ab54fb8e4e4b0aa7cc1eb03ba0542a7bc6d10df550662509418a59f129496754f586ce269aa79c38b0f7e256aa78d4f1198e0d5465d54f186b60d9c6a654ef86aa04dc3b782a706120bc44d388b711a153b6414939383f64e4aa75cb8b19c60d8465d54e989b6154aa73c82d0d061c42396c7310e590bbe3b582a706160bbaa72c7bf0fc9513e01392fd289d538e14f82a104b608c430c54e1841a04fc2f794df90021542a6ec7690abe1e62a6dc6d109261bf2a6cc211095a5062a6bc1db053521c643881189487290c65c54d583c2165aa02c0b92809290e5218ba51aaf0dcc6ab4c17900220343884a438402355c293834d14864a3c0a881b729aa305c1b88cb8a9ab4b6404f91fca8cf16743de881d03f24f8c1b99466a9a7082c1d354d1883e4aa2a67c047005e018492f83c6a99b05ec3e68592a8d32074a3454cb905e1ebaa64c0bb017a009aa63c5bd298b20bc9a65369a6d20e8aa61c1610f7e0cda2f8c2130be1530640e859d0bc552fe41784b30e2552f61be83aca83707f4245941aa97707f424885e4a9731dbc09b82f2a96b0c7ca5a54b791722322a5ac831248948ae03a922aa9671dac17940ef81de38c2a58c5190b2d52be35987e8a95b05242a953838f7a4e0aa55c7690f390416084810503e152a626985c2a94f132c2a554a5802a007405454a38f7a168494a54a1840e16f42f6549b872605bc0f8542181921b6ca104e5782de0d22721ce4309162d5217cd1ed05f12d2e5a58e8316d2122c72b4b4b969612542468e5296972d942448b4aa8bf1b9c065847c98cb526c6325365826e517a19cc24706a21f0c0b493650672527e46388d2a93b01d4a4c549b98c2125456e543da87a0f22a4cc69d04d5525e0ff9364a92b2d1c71984951c6d524e1848b0aa92307ec93a882924a223441d1540d92b65032921c1f510da220c921548f816a07d4245948da7c6522e90080daa91304dc3b781d511760bc2a43c11f024e009aa42c4cb0a9d51e6a3c8175057d520e023822aa8c31b9ca305479a41651e41605481906e17baa3fc125037551f63de87e4a66b4cd40c9547b9c6616ac5ee54798e62164aa35c5a728d551de483894ea8eb0dec95a521f854e487aa39c2a7066d51c607f82bea8df05242a8546d8b4e1efca35d295266649b2a34c5e128cf4ccc3f14c9f816a02cc64f5383903a4e0aa32d2fd0541518e1e083bf0b21518606582a0a8bf1dbc178545d82f216529e6c15702aa049c8fe52e1903607d4359808d25c124169e689048be320dc2f8545b8ffe200ca2cc59528af078c14d545586264914a29c8011006512aa28c88503294cd644188caa4e31acc24a881d24da4cd44a787f324e121f62d5887ca89f096414f457d867215f446788caa89b078c2ca495792ca255aa24c22d053a15fc4069448a7e71194231864327e6111aa25c22d0542)))) (q (q (ReplayFast.packedGroup 6 0x36f606196be844f1914b0982270cc936ae6d5848b1b7957063a195c10bc93f9e3b5886a9fbf3f9c8f78fde90ff22d443f56cb899614aab64c2a72cdd5b1e401880d0f65305640c87430f3930466088c15061230c2b62c859113d220644a888123b95ace0ff96b2834301cc0d080a8ad8708343894c1186160c3c6085557808e555ab60c1ff2bf95afe03a857ead7b06d429956bb87ba14fab5cc1ff0ace5acab5bc1e901c95ad697c922f12755ace41593f512755ac695c805ead5f083c9224c57980e315c3a18c54ad5b06d405356ab820a139ab54c803101a1eaaafec5672bfa1792b53c22d2b795a963b5879ead4700bc02f925f13395a8697185e4ad3f266c4c0569d8e860c3c8a4569b80ea0292b4ccc4d18360d5461456978e921d1c633569583ae078c072569382060b0ab48c3491cae05dc054568f8e3e4af2985c2d326155a36adc83c8a73b124c9ce56198c425862766c6211d99538e95294e2a913173ca4448a184ee228215dc61705753cb63128f2caceb1de4b3a558d8c3e5632b0dc6232c35583e019960e91e70b6c479486b903221aa475c62311d54e0e2ce9382914b1b4445242f980a20be2a57c81b295d4e36414938ca02f0d7c80b539783f64e5a43ec35b10f9473e1cb91ceacff1414b3f56638c92598ab21c1fd2c8558ce3109632ad1700cc1e653e583f64f92927c375249d4d5e2429356a74307f49d0568184ee5a02b2bc835248905160a29656ad130da49b655bd827a56f2a74c77929d1530e1b094c2a6fb07dc9be542b840e50aa9f1c1f927c55276106924a93730ecc4dc493b905624ea143c287293953ee29094faa59f03049675421893a5082b43c3812d0b0e1c0b7834aac2b1884b0a56838c764a22b40c0690d1e0942b3fc62708420f2ab3ec58108b159ee9df8266acf300f4b3bc1b3025559d630b86c7004e0fc42a85673805204aaa37c78128dd59c6324864b102952f610294bc90d7158c43556698b7659a2b37c76b05e159b63178242acd7178ca3b8464acd3132cb3341ad8042006407181ad0145599e0b88592a66f080499b46118c22182c344518d80a60ff27f0cfe1083a10448c64fe19fc2101c7ef566583c207640dc56638d2e18a430c56618ca20ffab2fc813101a175c0a385512cbb013c0f8565bacb62d0c2438e0aacb712442418b3aacb35964248848f168959665a184931c61595e119830288c302d4245846088cf02e436a8466acab440c7df80d92001594e10180bd03e1594639682c48bb3176406081f0ac6f1574b1b564f9282246ab26c34f06a62e52170c2a705c14e7636780b511b2235c436890913064e7406e564b84825926a8b81d0ac8f1b7c30c564590120a6ab21c0b3092a522c93649bf905626fab20c6b310361beab1fc0b5091a58f63678464a903084ca40563b80fe162422c55c39062570ab1cc1f9032553060fe848b298158de41194aaac6b255446d922cac67102c98e5631850e0292a68d43b29a158be394875aac5b00041e5562b81fe04aab14c63723b1559616c956490e71ed443956278c261824362562580ea09aa47ac85b11e956b627995acac4718cc4245551842e1874aa85621835e0e1a9ccc0ff27324fdab0fc2c306955876a1d92a8ac371f5c3a55619883e5344a1d83c8ac2f008409552c98c764b22a1fc3cd287e0242b0ac4231339584e3228047045155d62119574ac231a74136560f883e0f22b06c5271d6d582ea1f83c8ac1316ac71740118aee0edcac488fd0ece24744458011098d4c1601f9304ac0f18d414093f6ac0b1ca4b01c0ff0589580614092acabff544ca1f89a487c7012c32383e2abfb4b8c3cf55fb862e055aafcc2892bd557de2e985d50b7d55be302956eabeb33b45c6859f19d557ce3199328ab1709dcac555f18e520b12af7c5d30baa170a426c041109957b623287ed0bc557ae31c927cabd3046432bc6570ea14ff605c93fca55b00f495655e7a68a178aaf2c56b2bc724bc47041df83da077c0a855e190c2215aaefc8290d9e07ec24695dda6b20e8aaedc827092a49b49a2d3450df95766414839ca6b34d6446b55d783fe20ac3de859d06ce53d4aead3d50fc5574e08084e6aba30404270526187824982ae7c28b2b9b18d49fb55cb8d36114aae4c81d0fd1571e3e6817b069157162fa83caa7b3207c3de93d8ab271a343129592ab87082c1909244a6eb01549ba486b8b96169c3a0886b2b834b8c3ce55bf905a1ecaadec317060556ee1e295b9a8761992adbc04b045156260359588ab6b19341ff55b3aa8a1302ad8c33b04d956be3c78568ab5b15dc70a55ab8d3a0a1436255a98d3a1b02ad3c69b08ad56963538458ab4701ac04755a18b7e171cacfc1710b2d567644d82c2a4ff190c20b804907c51116035868d088923ae16d88f3030e264493f88eaab371a3c13b92a0a9071914a41554f8c86105c3335205a40a20faaa3d5450985546609f854caa1301fc0408348a95b1e04a56541f8c0e181423483ff2443007422b4fa580d61a3491084449ea709740bb83429e8300dc0958f3b804202a278cc58125853bf6412839f198a1e7277ac02101493bce9be884711a13b460fb941e9d8f03e439084c69d6f18c43b04eb585ce0c42756c00f05693a56318950c9d1720943ce83a3198b236c4d1484b92f625d2163c8250745089642588e881e3) (q (ReplayFast.packedGroup 6 0x834401880d2f6d5f8e26885c6afc318c4b175725ae2e5c92ae0c8232b815a863a1963790461574b509636afbf07840f4808323f944f634f846b08a523361068317227922f61c5876b06160a9c4dd88bd119a59beb3781c9066d5f760878154afb71d042b185a728d15f662dc934cafaf0d6c6a74c15998a30524dbcb2d06e62baa463c2a7136e231ca61422b809608aabeac1d90bdd5f4e1ac835b17793f5e2dc9378910b0dcc4424fd39fa63f5abaad7551b4d5f4618983a8af9f1d0c40c81fb061e53d4be6ccc529555f2e34b86bcaf93334c1858d20976f16745db57c783fe1792be2c16f06f60d1ab6ac3e928dd5a763ad969ca92704f4981410b82161392573cae72daa2caa573d493061e0c345735493a92633c2be1d65b165d014609e8050af83266cbdfc95b0fa21e62bdec4951b455b0641296c095972b2c1b3836d15752b2e565836515f15eee15394c2af73126cb6157b7a81e11bc38957b58ed22c12bd9c68d21095cbe406972f2c8d5ec6080852aaf5f12d421b57ad87da015abd5c35b174d54d600a9534af532d945b685ab15915e9e3939280adf3202440696f8af4b0a9c99a54318b5650c2bd1c25d01055e86412839eaf3f2ee46a983611b815e76bce8bdf06aa2ea2bced6ed06a635baa3dd47b1c75464e2cb859509a6171a8b3c0bd00ad0146028881099bb338c66f859d19b93f6e2e385c30a2e165a7e9cfdb083e10ac7e94fdba2ce10847ed4fe586e637127ebd18122c6108c7eb4fe19fc2464c7f2579b80420b12bcbc65107f55ade0ec96b6ae87007400a82330282015a6ddcbbd0b3e36ea15dc14505752ebe1a7836506ce2ebab26c1d92e85330eb268d8117560dcc66150798c8a41e2bb8d48702a1299653297972ee215745304a6594ca2ac2bb8c5672f2d34ae1878d2aaedf5dbcbb8855f0ab2362a94fd29f0ca210e2bccd7972f32157c2ac94871bc95e66bcb8def0aca521c72d4a659546156c53257979542157c531578781fe5e1abcac5670aba36327f3cfe717095e1ebc394c8af2716947145791881a5e3e31296a2ad3b0d9cb4e578d83ee0d94ba6978ba83a063abc4c36506ce2fc2bc3c617058531d65bc836d18e95db61b283671705204640988091022200cbb6578586960e0a8e5c69f08ad46ce8d291cb081646cabc1c0c1095d5e063949280aeff01cc03881f0aefb00fc28f9324aef7005400b80ccaef3041c19e82beaeef013c1ff519f8ed20f748cf853eaeeb0a9c9b2577380fa07c2b2fc803101a503cb2f85eeaee336542ab8db0aedf36e46c685651b59597e328965eaedb194c11c576b833602a2bb4d31303d22152bb3c4ab2e8150be0eb942eaecb14b429987270eb55d8e1e083bb0a555d8600b826aaebf4a443ad575d8e861d045c840eb83b203aabadc98f11115d660b181d4910b1ef42d2816311095d5e2ce8ceaae071d0c4119702a77f007406393beaeab16946cf487f82c21d1c08a82e110fe063aba9c6b319e55d46401880d2a715d3e48488d8add304f418b88548be708342f986d90db6200c406940f0bde597eb74965eae9b07dc1b2839eae97135c39a574983fa122c2f249a783ee0db44d38cc52e595d1e25381d0ae8b183c30986e8910b064c44292b2ae8707a407657418d0a0742075c1e901d55cfe3a19636899b13342a756f58b5a5bd2b9ac8192e695cf69fb93a8ae7704ec42a573583f25cd2b9cc6a12c495cd61b99734ae6f498c44d57358b561d0cb81d7030bc15ccea7987bf06c226a43f15335a9860d840b093348c93192434457318d2e1b02b97c3e92e29591e3719646ae5b20643a0879cae57006c01180a896e30dcc5b85729842652d2b93c22f00ad5ac618496b0ae430c8cb905725ae4618620a3c54f0a96051c1ff572387820ef42a5545587821ccc30c4841862651541168840ae43200c406971f8d0e1ecab52c30d2d495c76b8e8c610ab6316ab8ec5670abe3162b8dd71b0abe155c62a571b98a2159462d5719854a1cd2b8bc4cd25255c56266854aae2708342f9565f901a0fec1ff92932632007cb2f851b033e04aab88c3232b7d5c3e0b884e4ae1b1d043f156d7827e5b5ab82c74310465c12b85c1f915795c2625580e8ae0f169c62657058bbe5c0e4a6894b1336263c3ce87f125655c0603c826aadff4afc2cb56fd9c0637ac3a38ce2adf738ec3a38cf2adf3165c0f08552920b02e409b8904adef1ef40b196f58fc622140c956f38e9233c2a18d43129c924161ee876f12095bc6010801f01990c160a483048a7b04dc29e4dbd9b7a4efa976d2ed0bc557264c795c8addf075c2c94905920a1192b76c5ab06da5ad2b75c567236d5ba600a83fea6bf20ac9af893aadcf209c2f256e5904e177ab58c3652d65467e0e784649fbf467c7ef558180925ac4ac056e389464d42b70c0c1093e4c4a8d5c7d112b5464e8d5840d23255b7e0bd817309c95b760a48302ab6f191cadb56db83ee5b661b689a6838724e4469419982c65144a3e4197822a065c0e18198adaf0f6c2a8487d903a21f2a1dc51b2a1d496e97f925b0afd4aa61ff80c70afd3436954943b078933f600083c895ef33f457b848b1a195b5657e830b15d55b4e03b80a4ada338643598e1cabfb208cafe56cf8d66369ab66c6b31ba95afe71b855d1c45584e0bd834aa4bf497c0324895ac26011c44a885900c5) (ReplayFast.packedGroup 6 0x16c2c6cc5cd0b9e03dc26158d788866356427893cb1a720cc2f558d18eea4a4a0b2c04907c101b6428806d04a6059441d58cf8f2e10ac33558cd85025262c65c58509ca13843bc940e888f1a3422358c98056017aabac0472ae9631e02085f6b18b18bc9fb98c384820552a11d6e7284614fac60c5ab06da4e82c5fc82f12c162f641385e2b17712542468cfaa6bf07fc9af556b8c6255ac93d57c3af86373c2458dc6b1730e543bb881485e71d9440682f304420a829d7c6b9275d62de36e983eb16b1a7436255a581025692c59c4a5017e1c64c56c0553159535ea6b85ecb16308342f6466d8cee19b430c58af900611f277ac0191de9477e8ef8238b15b19641ff5895906a629cc4a9316b1571df42a858a98e5a0b02c4fc4091f6d5beec4f96f32df5629e12083aeadfb5bf4b798cd90e8637a2c52d8a5153a2ae43a38a2eb14b5bcc54d874314495bce3a096f2b1471cbc3958814b1431de440a872f0aa5627e70e8ce70e86386ac4ec63307a9626e061829eb1330c845ee5895875e1b74c4a823b0539625e39287231029625631a95ab24ed624e14480a6af9b07ec41297cd074562460fa8375011a0652c47c6390ec162360fd836b23ed04a6090812925f95dc65509770a67f02e499f588b8c521a22c44c7730ee21862c43c7f30fc11bee367848d0df54da60fd9368a2af455c8ad84f9229d621618d88aeb1071dd4c40c3e9256e61fe0f4847cb0fb1a04adf5369a6d20372178c7772d4d0aa615482f0b0f7128436d88330e2d61e61f4843ab0e7209cc395877889a11fac3ac7f70df961ce0fe84950bc961c628e932489bb1dd42a8406589ba165a031c0650002018ac37c82f093617aa8f7d1ef1f7e446421190e0b0db447489184ff21d147be8f7842b083e3ed2bcbc3fb2f2e61ae32a8814a97b20dca5e586981b24022c2cd4f130b1619e88e82d1214d619694781b880231c740084c2b8abe30aac31c82f0bdd6186091811d072e4bf40f8816d27a5617e18b9154b0bb0d6c1b38d50b0b707ec8fb569f8cc21b44b4f94dcb0b3365c1a78d60b0af07ec414939d23ed600e4109802b023168425e91be98571b3c41086610dfa26044c389271855467e9b480da985724248cf4c1d8e4e137a603c60f0d110d5e1ab8c2b180e0d3c60e4c2b86c60d4465f435798560d5c666580f8cc21e7a8f0d1e13022603ac2ad37f1802309c1b38c3ca6ff4dfc663836b19c54dfe1b183711b2d037e9bf80deaeef183cbbb5827b04e438c89185112065614e302860d0d7d53b624694ecad3f5a7c37e419983ea0dd40468198b0a300fc1e9584f8d46114ac26c8090ffe1c42b9bd737123d6016410848f3009612e3ff88070f5547968f290caa7eb20940ff922d0ace4fd2c24c8090ffe1c52c23d3fd280a611648488a8b0870834c20c82f0e254e2e414938b073960fe34191c7905a1c5a8d8d1c7082e46c20c6c189031a4092c1dc6330d795e7e1de983a9987330cbcf583dad3e1e62b07c6212c1d23ce31188f291d700c447542f982060be219cc1ff06716076381981c899b1de426657158ef25c529dcc6d5277159fe017967eb06320bc9a957178ef25c5ab6ec7812db953a60a194e8aa370c24a8d453b8b9a14ea94fd7ef253d497e85f90b1081642ca6f8d83124be37f42aa8df0acc311bcb30583b8ca21862c1cc8230bc160de5bf83c4b06b5fe43c98797224d497ec18856324bd60c66f28de90aba37828f0d80f0a0a141c81c51a78d3e114a241d83123c2120c7065049a34e412428384ed20a560ce31486c0b0634784718582f83c2164ac16c5af3057250447158299b360da45e95827b04e40e42859026b04f143c28690e8aff71c0c0744bed83ee5fea5f1cbe3179215945f657f3afe65ffa9a3c827268e1beac12c51725915feebfd97feb0475adc42a46e98ca211bc37457f393125fcac10d7fb26d55ff6bfe8dd0ad1f1e3cb4757fb93125feaaa6c06f2a99607e2788503237d4146284850109de4142c0ec6332e614c3e025930eb037386470b84891c0960660179592b02f08240a8581587da10daaa1c02d2a85604e3798fc4b02344742889030b01f43a48708509204d3cee00c8f3ab01343c4870840d1f7d3f86c048fe0a35346a4c04d809084e10647da58099f76108486e51a9a352440aaf3d0f11f7e105c88c525f8ab237ba8e4d1c91f76441c21190dca393472420d84291f6947267e1841d21c91766b26942f01da1764bbb51c186a660228ddc8272bcd46a67df841d21c146864ce802f24bd46668dd91a1235213bc8cc51bba37613b428291c0a377472427c91ba8e670124023906282171ccc0854ba79fbe2e9c8f7cfc3084243925d3c42b23de3ed21aecba71762309c1ae8d4cb01b41fc13b90d4a3a309cc8e89090a6b320a49ac936cb01751dca024c198b3e38525d3cba706d20d4c60c4ba796e60d445d3580982c23b42c03c10509c16016b7386612689600e33086fc828f203432881472f2d600682884f920955ffe41483a2affb12246e357fb90521beabfcd0bb22321e4488e534f904e4d3abfbc1ff105617949179496afeb260c37b57f390521bdabf8c98926d55fbe1de83bb08715fb61de83bb086d5fae3de81630b4a15eabf4c1010e6949969f1926527b95f9ea4285c2a32705d48c957e5afca0d541b68bacafcb2fc41a98d86af6f))) (q (ReplayFast.packedGroup 6 0x11f422581e931561862203c4191ec6101c7b94419881e10647ad5241a4823d8a91dcdfb2476106c265861b07a263ea91dd23b1bf54f5e00a83d531f54d460f081e92c8a165a91dc41b090239fc91d880d101211cca6a854ea47704fc2408e7f07ea0ef420d861b0a9e201c3bc8e810536112c30c4e8183c611d42cb441b8b96106cc864e7f8a9a152c0f4880d08f9387e2e685cb0b9e39b44069292883711ec20d8e1f252538fe9eb839e9c3f12045b1c8012d852d86a0e839e8837106c23dc5cf0b9a387a20dc5d108f6120479b990f08360fa471f441b883608342f68517086d106e10698410e262004401855130fe106a23dc47b321e2d8c2e684811cfe200c417883316c208442f685171b9a186c2e885cd09022d44344864d08fa38225a8c3d916a139fec878b6309020f0430d85cd0b92173c9a8871316c2077473186db31460a6c23e8e1f0a860fd491d8814921b17346e6447b8b9a120479b990f16c611ec48696c29cc7174471fc5cd1c112d866e68b41092638aa23dc5c926a208444018805105e17b4082841b0b8a1384272847b08fa184c2a2913503e12d467cd84191ecd24364178833121a2d4471f849316c138fe7318de296c712040ed87131066644a5b0ce7f0e823a0220dc5d10b9a106c71f4b5196a22d843a08b62b2271734c898dcd0ba217342498e0901822d02c89c5cd1c5564462828f66b21f172cc86c5cd1c51154e0f48552a89b11dc23c88092899515e2c785911012515a9d9c17b2765640e7128e270e82384a20dc5d10b9a106abbed6f908ed398e5a884931cc556be3e287c90c31535e36d829a87af00fc1eb52b180926404728d54507c1393e31399029bf7173c49fc5cb1c41192632486890c9a11f2487c07f08b124366f18dfb0e8237e234ac0c1256115c632587790c31125e70887411c1d106e72787411ca10f6679b869508361bcc2e885cf0b960f64487890d0ae216bc7c884250f1e140424b992b0ad1243e2e785cb1ec63d84212878f09de64942b4490d87b2646434a86f30c363cdc2e885cb121a3e449948ee109fa640448c890f092d244e01d80770145243630d8f37121a142427793291dbd243679b878f0d2a1bcc30f95af126625a433545719f323e4c21284ef324d0f6679b86950de60f6421285d10b96125c48989330ae10f66a6b8f370d2a106c7b1861b07b23b0c4868f990a2e4762486cf370d2a106c7b1803b0de6186c2e885cb2efa24fc4878497080a0f521ecd4d71d463cdc34a841b1ec61bcc30d8429121a645c4898f7d0082250cbbe8f990a2e0f62bbed91f320d535e79b869508363d8c30d977c8837187c20d9913321e243c470899d1d454e0647b806e800717442e68002a48314047b2490d8ba2172c4864911b1be062447e89430b61243621499108d2b646434a8f33121a4b2479b84e92482145c48895af125a245cc8095171d81491e0648026a48313a41dd861b1e6e1204488878f2b5e24b448b990129ae14bc760992d007e48449209929248e0fb41f586190f8a48fc2c780fd00fe009a923d381248e163c2c8880703c2153aa6bcf3709d22444ad7892d203254b43c783bb0cba186c240851f29ae643475d54d7877600ec424843b2482134c26884cb27020fb4b2398e5004d4e062e885cf0b96392c724882f0bd549062e885cd248264742f58803105e535c7274911aa2e3b0a486d9190d2a3ccc32e861b1e6e17442e5848100824b241ea84e9087664bc48895af1f323a8c9c080d90a3e12647c8991512192446c9784810cba186c02083d508764b242748f371222147c9c08f22922324b448b9901126224442e885cb32223a82c97d2c909d23cdc28b8f1f2b5e24b448b99011e3564b680c89172a5a64047b8592b922224c2c94c6990d36163ac93cf991f2656bcc92d8ef3201648e75185091d1d61e677185091f314e061dd861b1e6e17442e784810b3264349c0991f1c2661e4702591f8a02143c770590d8ba217342e785cb0a5e6434c8f8e211c0e387c2f583eb09a2516cc90c69b0c31647e2e885cd07d2132c704590d8b9a173cc86591181b2126234ad9191e123cdc30f9910889300ccc6f88f7079101be2e885cd00de1a54224591d8ba217342e785cb1cda0fa4726591b9f36109c75358d5b1c66354c835919884a10a475159178ba2172cc718497121e23e230dc63b0c3515c63c785cf0b9615c2ad7c5cf0b9656bac86cdcb0996373230dcf091e6e186cc865915922e6402c89c5d10b961bcc24b461b8c3663ecc88d90f1e3d000e477901911f6237c22180030791643e2e785cb0a0a1e3c1e295e30ad1637e2e885cd31bd64363178f2ab21714142858f98b213146c9614f198a363c62c83c5cd0b9663e2c81c4f93205641699d83cab2070f2c99d99018b9a173c38e84c0b1ff106c20c8f9aac9f3d9c2128f628b5f17342e7871d09ea16bcb2784c08b5f17342e587d709ea16bac7ec4ef1ec563eec7d8f63084e3a62c7dc41d08323a8ac7bc5cd0b9e13e438e98f7134963e63eb85aeb1ef4cec26058f58ad6012449698f3a0320f82c78c5cf0b9613c42b598d931df245c49658edaa8a6362c75d52d0ae263a649988f0b1cf18ec1ea58e580e201dc14d58e38ba217343468440b1c300b4ac7491590b62452a96c5d10b9e54b2c6fc06b0885637601a84fb078e4cecc6c58db8312) (q (ReplayFast.packedGroup 6 0x173c24084411ce236d473798b10b322fa4bb18307061a4e7c69e4be98b9a173c1a6836d06aa2fa48f38d76aec71f8c9ea97a0acd3172cc868e1facd210643ff83d90e4e387c2c981e11002173c2e5854f1c4159a620c84810ffe0f643938e1f27af164c0eb85ec9c3f387c2db97171bf5387e2208e1f1bf54d469ea91f6a48f11dc740829a9c3f10641ec8473905e1d72220c41907b21c9c21ac801252510661ec848127ae59a420c87270e4610d422093510a9d11061ec87270b92387c220443587b2106439396690b92120422084731cfd1066b3493d707b2172c24084190c6e18acb8c84351b9d106624096692ec6491c2e48418a48f0f041df83bd2ef91066b238b51083256bc30c844b053607bc9238814aec74f5cc87571987b218dc3158e76ae2b132c70b56cbab5e18642258594acd34f5c6fd49a7861a269ab27c5cf17a9515e39287272ccd138e0bd93b309c6515ab22c5c72999516e0bd94578f9a0d1aa26c321075150767cb84fb1ed54f5e24096c2a56f1dd495b52b1998a1e6a923c8070a863a0291dd6591b9d39dec7f964e89af18dc1e84497877e18c4c904441b12e1c9c39181eb0a9d106e106941887b3110424096c30902106c22084d7100235e41ec85d11c0a11041ec882f1e6e174424b4e75860e52726bcc5b7290a186e0ec85ec87b3135c220841b0c3612045f583d924220f442db84cb0a5d0f6624084d717d6110420d83d90b6e5b2a5f5c803100262021ecc4810c36106c26b88012e462d442208833105e1a241ec4b518c1e0fd420c43d98c361104419841b09023cdc1ec84d7100620bc5f58b511b912fae2748beb08ee0fa41fa83d10d12507226bc4410b9e135c6bc882f1c4935e624096c3088133ee340871689af3cdc26b87410b9e389a5f5ccfb1a6d135e2e885cf1c0e135c220841b0c36173c2408beb0b6e5d8c2f585ed28b620cc0eb81db0422112c91f847d167e388c30c849307d6372a5f5c5cf1c25135e3c2844108363cdc2e78481100617ac2db990288830f6479b85cf0b9648ec22084d717d6507495883e90d0e39d43a38d0897d7135c220923b0836186c2e785cb0902491c95883bd07d20fb41f58e5b2b5e14ac2988e810b3216ec0878e7717d635e422694869af3173c2e581c727660a6c6bc880d2c8e5c6499a52b1890248ec26b8436a48f135c91d8481086e0f04220923b0836186c2e785cb09020fa41f683eb1cb61344b23861908960a6c0ed81e9018a5dc226bc4412476106c30d85cf0b9612041dd93d72562135c1f483ed1cb6134c26883cf004e591c22680c50535135e1dd85cf0b96135c72d84d309a20f3c28b9647289a11f4226924689af135c20c52b1a7ae110491d840508360f6430d8f370ba2173c2409457085e59147518f9125623dcab22c5cf0b961204220923b0c360f6420d93d71e6e515c21784050ba2591448c99011d4263d47b856458b9e172c91d93d7080a24bc2b55457877610142e785cb1f3610ec7ca98f107d20fb41f58ee51cb656bc292803f28ae164c226954aa7af3cdc30d841b088233ec91d83d909024f5ca23842f08ee11e440681e9256e37eaa23cf9b0a123b929ebc4e930fd33ee2749325007e647cc3c858119f6142427e8f9099f73b842778ede888348ecb348cfb24765c5421785d10b96186c1ec841b0b9e3924546944727ae39042028f370b9a56bcb2284d70c321a2cbd28f731d463df402483e111de23ec22057a58ba2172c546861b0b9e392420d8f3707b248ec67d944727ae390428097a532464ca475257a58ba2172c30d83d9083648ec2e78e49151a33eca2393d71c823cdc28485012f4a61e4c3fc03f26495e962e885cb151a186c2e78e4908360f6491d8cfb288e4f5cb8a842f080a47649948eab1db23b6cc6f80490ea60f82b8ac5d10b96186c1ec841b2476173c7248a8d19f6511c9eb8e411e6e3e6c28085091f3e4ca477256458b2e07842a6842f1f3613bc7ca53d7880a132c1e793d707de10bcad78f9b1f2a163cc7885251dc9511e67d85d10b962a342e78e492476101420d83d90c36511c72084cb079e4f5c1f883ef085e56bc7cd8f9531e23b94994859300fe552e0ba8026a88f33ec2e885cb151a173c724923b08360f6430d8f370902552c7cd843b09de0fc41f794471f29552e30d8cfb09d217442e58a8d0b9e392491d841b1e6e5914b34954b288d59a62e785cb0ba24b5c7245645a47633ec21785d10b96173ca8c8e48a88f136426b85810c321144013803f1ae3647cc3c4d379a6e141428084ef1eca16047b04d379ec613e42858f910b023e6267dc5d10b963cdc30d841b2476120421e84370c9a34dc7208e550e9233ea69bc5cb0ba22a34ad785cf1c92071ca2384cb0a5614c4b348d370b32043c5f08e552c8a4ecc6b89335054e33eab22c5d10b96395454695af0b9e3924b348be1021e1664a238d370996071c06a85892c8a115c3099715003233ec161834b2f4a35c2b8ac5d10b962a342e78e490d8e153c3ba8cfb0e86394ab22c5cb0ba22a342e78e4908a25356b8b8618a83b64447cd53d789965c54a53854d100e1df40f086c70c3211442cb523b8ba2172c91d8ddd27ae507420784271d3550767b984111d454f5e2e585d1247637749eb83d90c9a646a9ebc5cb0ba248ec6ee861b27ae0ffa91dc5cb2476373a20cd64708ee) (ReplayFast.packedGroup 6 0x5c4a31483d819620f28f3d1e7261165f618d935cb2f70804a4d551586da2e925d7cba5175e5452cbcc20b106a0c5492259778b5a2f62a4fd3dd293e5b6abf3d7e70b8d0a161428386b2d718c4cb55975b1461392cb9c83326994c461bd9310b2e312940e857a382ee5e8a610cc21312a304acb7c1f90b3e4bb2b6cc35529c957262d596d906da572446946978d2e1a6440a556d8c0a55b2cb6c801248965ae95286190d3a0a7acb4c7ff0e69659e34b869d26cd558e3039562a6f720bc9bd5965899e65260a19948b2c71c9c2725951818a6542957c37d255d50ce24a887ca08b20042a74d7fb12a35fa0a9c20130c2054a81fd43332c640fc2829044b2c7141c2849168b2c30e0c14856bdabf25af28a6d14d09de4542cafc26b04ce1a941a355b9878a1914adc595da55a1ec2b08c5c70b86160429854a9a952171a8c9d1930b85535634e961087df0ef41f794d4b2b736842b18d9ab2b336842ae8d9cb2af00d41e444db877a0fbc0a1854f09b61862caac6210c8a5a32ca9c801101a1c5a756c3271d5a094ab08d61104d201e41505951889e0a6aca7c82f0eea1ecaca6d10b2206141486e594b80820f4aca4c7750a9d57b624580b52bd9651e3ef92730ded47461a691d125550c163c08304ac3b108cb0e9614aafb55f4acd54b7a252402413b9092a43f0d6c153921f296e4d92ca2c6452b0512fe02483b9203220ec25f9506ab6756cca8359378a3264daca1d5a526821152ca0c07b08da1152c9fc8f51ed964f630786090d1164ee2c3984eaa931494c28541fa83e11a41ea8015002e55241ff593988d20ffa728c049082a14dc72884c2b26f1c9cc9ac58109c95d662d4911688c702d40fb83890ba25ffcaef88d92eb2118ac42c777310948662ac879e88c7235c4c188d9121221b441481fb0df61b3c05a861d08c6036c346808d010e1adc90c844681bf07ec1b4808d01bd603e3b4855f301d64ce18e94d2b26309d435b9013251564be0b0836103295136418944c9aef181c6bb5287a50e1d6ac96c1bb2a4206daa85c52325912e96a858baf2fa62e92c95c393072264a61458380b24f18a438486bcb247142cb4559218b0253eaa03c61309c9175e2eb9406b237182435e5919891a608219ac161066935e61028d78b22f148cc8ac6372649644e2a48402b2230e141d658759042235446b899b130661d43cf590d903e058c2d28ed0a9db02d4a765903906a0ea2c7fc48b27c5592eb2580e8b1f720d4b5755798c42108cabc58e78c0a183c3b0527186e249c2c4ac35b11655dce13380792ee54d16368882730e612549a25887904e61cc24a93f8b107160c26f58818d3611621a8c351189a0d5460d435186d60d446b75879ae46153c0f881012991473631286210c4e4732bd2c6150c161af2bbec60d0c0e1a22bb8c39710661b7440a57198d0620b418c87b2a40b1ddc4574229a40a08a2b37c031030e0242482c6450cc91b5636a8904acd31a3c35b418d831a3fb40c58ff6ab1b2f4c70e85ab1c2d4c361e2930d2b19552e4bc9512a8d30104c735451842e01a441d54418e121b0a987c215261d4ffea20899ca7af14dca83523b903e1accc43938aa45f1c742634f498c66547a7a3c4b1312a12ca73ac03b014522ce18582a70f7e1d0c73a88b305bd39f610681509cef20d43884e75916e2314b374e718b5607e4a344e638fc21fcc37b4e1fb0e648bcbff49bd8b4226f26fbc7750a95249649c89248c371d5c3aa8618880f19341fd43d98c360f642408df7080e398c31b85ed0bd6075c4178e1f1cdf1c9c28e87589cc7120430d840707b216dc7374df79bee101e2038e629bef0f646fb862b090263ec20385d1087a371a6fbc4810c360f646fb87250e4e39bc2db93d69cdf610c3ae4df78902186c1ec820d1bed387e2c987ff0bd537de2f698410b6e1d626dac1792a9535e61be93fe9aef184c3b04d3d827e4c525a8c171040206e249fd82b0b611fe680c83de8c37101c2e4c5d10b96382a20cd4510fc5101e20397190b92120420c87f917d611062e58dce880f106440087f92e4612045f585c9080e110440185cb16a2186c30c844b0536030491d461b883220043fc840708820f649e1861a8ff3173c2e4893e8c3720b43ac45c9880e1064417844107b2173c24085c90c3616dc3ac86370c565c6421e8dca8c371204c5845c9880e1064417844110020f642408d7917d61d64b8c8dd31cea0f642208419105e120420388011af21d64b8c8beb106e1cdc3fa81c70fde62c42cc85b9177e36246ea836d2ec5101e22084191002120420383070b9235dc23d45c98b96173420c84070b9e39b4183880107b24a4ca7d8154841f083c1d34407b21e11ec20c88330b9a12043fc840717d637da203c419106617243c2844110020f6424084052e321d6430d84071cee0fd4344461b8a3a148c30d854e8ff310642e6848117d61fe46e649a38f0a1d6a3fcc419106e17241ec87370ff217340e387ef0cc21e6c4d188db0746367a2e4c44108321204c8785c9060e34f44008d77827e0834c58815332124a4a2e4c4190b9234f62e685cf0b9639b44178e6e8b9334f420c880510061ffc1ec85cd0b92172c2408e7d31061e843d38df51e9210947a34d3d883217344178e2c97d308442f64441883259a441b882f1c3e0f6439488010e6e1fd42e681c70fde))))) (q (q (q (ReplayFast.packedGroup 6 0x14ec53699870142283454086d10166206c444453b83ea1dbc09b838d0f7a058c2ab85cf016a0f7429d8887108e23644d9892b121621ec2a093b908ca03e43908a0d0fda284e011836d2db6273c4ea9237032a00c4a8d4a1194ba155c5394a0b861228e2502d3b30b85280e092853093ff45f4276916893f3155453947b59566155454e4749951227e43a4855914e51d264fc8a8313d2513452b8a730e92662c3da8a1d06ce47a23a4c749143927e62de89e893eb28741b98a8893e3660c53a49eb87760ef427684ef0a6e463a4e9ca350612274a4f0c53722bd277ea99985a93bb0e2429d88d926f924e61b28a2e911317340ea888912be24e414149d98ab6297a4eac1f702c6064a4e9c5992bae273c4d789b51172236c9b296db154216f44f749cf8f7a207c3f149cd841a170a4e5c08d1da127262cc83bb078217144f48a77151214c40fb816326fa043ca9941e783ce2052369c5270da5271e3bb82fe938b1ec4678498582de0d0a264c5cf0b9a13224bec1250a5922cea268a56914354545d74893ab86295a42fd83113a2661453a882f041a5c4cbdc997d150229b451a9295016a0e3409b975a906362fc3ad47b58c2e182c3ad94c70ec11b4e012801b2ced017642f87b500b90ea641883a88af71ddcb8c43b18af6185c012860b07620eec00d83bd077e0f047df90e1221a602487890f9009200bc4e286d31466087c50b82c3214e03e4153953d04e2214441d928b00d6422c13f90008da70eec1de980900363efc870802f21e200948ed8f6d30be216c09588e909d20f1a30ac625133915ee1de83bb08725fb42bd86d30d0a1a1c32e848114f62a0c35f849b1042185453685d12f4a2a2444983890dfa446c4c097c112f9224ec538a568da715ec1de83bb08721a1c54188270cba5fb42408a890da65f1cb7293e314ae169c4f48a73063a4f1a369ca890c2a25344cd87990e86287235fc6d10d9e2834cc38a6c8c2b1d943b4972314e9184684c83ca8af70ef41dd84390d0a2a0229cc62504ee1ad45bf899c896f201c3ff87ae874f04f418d9302855f15dca94422b8c8e08aa141c5390af507060fe8495268d02861de83bf0db6128423b40238142008c52b81c1017e4e24c9993a310060a0c9b3420593e22ab44fc41c1ae560702011c0a114ae185c01280230c2a4f3c42082c30c2209b49b38803332e4c22050ca57096e028415793b5074e287410285f186fa64ca102c2050c2e0b9401282c30be252d45058a05312a27fc308c37923cd17c62f889d10b322a0453d9271151117c630b860b0b7a52f43b08a732f4a2a042f8999f151117c61dd83c123310e9e18e89d1276a27d4cc389eb091a277c2cc89f9075e27cc1e0820b248a52d41d3880113ee0d3418597050aba4a4c4f742af8142295c25b89d10b32182c00d82af33326654305801b043e081430b802527be0eb416285f1106252f46bc86bf0c220c5451e46bf862a28ea308d26d1296263c18a8a41146228fc3df835b256517c62f88a10855f21044f040a194ae12dc05093df13a2661c15780b51526291cae186111446625454842af81424f7c4e88599055e184630b8025058a28d42f8c20b062a04f4cb68300855f661c2f893df077e0f04157815b02c6058452685970ffe4e222f8c3bd0782173c2e8951915150abe9ef81f5330e17c44aa95c3055e04b409b86d30d7e570c3088361112622cc51198ff1451224e55898ff15211b4e1de83c10a9a292a157c6170c161d6c1c6884703aa21ec45d88cb055e294450983731126064c524810f25b50abe1578a2f15720c2cb6442af936a0e34cc3829307621efc1b0992f27ba530c15382af144633c440c876b29ca48dc4dd86d3114117c61c693df03ea221c09681370d7e570c2f88a271496625455146bfb3062a92308d5c3026e04b493b834d0be2289c52588b3154517c61de83c10a99028650193b513a202340bf8023003602842cc99870c16185435f85f1200e1acc54445f1811a05fc1df83c1151e2adc1ba861115524ecc2f8948f155d18460fa8163032a49344a594c127962aba2f8c8370426644225bca57130a12dccbc84b7106a4c1c4ee95c313b6182c00d85f127be087a2f8c34d1396273445989c8896f12dccc383bb077a5204bd744b7b30e17c44ed8611290227644e7866113a612144eb84b72dd517c64ec998713a6273c24283bd330a27541ee9991138e66742f891ad13ae16ac4ee599da90212dacc8c2052969261652b8985040a52d4cce9990b33f1acc501599d8c2e182c1dd83c133371d6c2955999840a0e9cccbc60b003666561be821eb32365fc10294b53321664e1dd83bf0782609c87f9123222a15dc54b59918c2e182c3ac8a7314ee2a2454185a10e82448a4c2c98514ad2ab65568ab2b31f1ffc2c74f478ffe0eb2556c59f1559291643680dc930b29144c293b52f492616cc38a810dba20d44c293170d0a3d1a522ca89330e29145018a6d13d202d424686cf25c12916cc393df148a29b44f4848d279629ec43e8a1c93e327c42d285ab154d27c64f9859d13e127b64f685ad0b562a624f6c9ed0b4e27cacc6c1150e925bd2cc5c5b932fd662634397eeb00b159cc0254e586c25392cc3c6e7077a0efc065847eb30b1dd4b91519da372467427c91c4b3070ef41e09518b3030f042b085650aae2ac4c688aa0b2ff) (q (ReplayFast.packedGroup 6 0x39a506c01b01d24c4c05e93ac8fd3081c2de81b88fcf1fa43f587e687bb0f74481892308ca1fdcb5d4a0b9c66383c2448e3694071b3c49c49f9818254724fbc1b113eb01dc9ca49f38e061c2cc4b49f19bfe2f242d28df4908b00d442249ef892a2b52422c845079527b6c28815093d7207caea839c93d3006c9e9815093c74e5498c49db86ce2f7a4ecc647261d275e28284ef232d274e28084ff09d6466a0c6c18d25ed27461b08cd293933324be98d4e937b07e40fb81f5164d25f62e3859092bb25741b3836517cd2576683836d172124e641495dc924b18a435e490780361d543ab94e291934e74bff48c78c4e0f2a459c1fd092a4fa2449c82d262d217e416953885c320ac17043b18ede0ec2418c709174d1ed634382428e93213caa64617905e5c7a305c38902c63bca2f0c81d0bc1177e3a3830f2f9915060179558897b208c2ef44b78ed60c343ce43c1adb24ccc97c43bf860e0eba1ddc3b1124a26f21d8c4bd0a790c8640e836b25f24ccca3e42e1ac6a5f1a141c6db0e210816410969e838b07f4c43416783fa4cba050c36125e100961b08161021e064a011c1672671006e1d8998301420eec1e0885f096e1504c5f89f3003614ac2968737021e28a4559837300462abc0128205154e071444189b3139e224a0e2c163105a27540c98a5703ea0c84b5789d6804b12dc0508541317e008c557801b1566217c4f98a2906e60f041dd852d021e14ac39b8617004a0efc9d9858f149e0b1497d8a3b054e530c46488b505c20c1c3419296804712dc0508541317e2acc514802310be27cc41885cf0c2e00941df83c1038a206c14193b30b1e293c16287b725f628ec3b788c6850712dc0508541317e006c559881b038a217c4f98a2906e60f041dd852b0e6e008c41885cf040a2a9c0b187bd252a26cc4d488cf0506256a00dc01b10be009425b80a10a8262fc54c8ab313da22ca2a0c85f0142185c012860b003625743af812b314a4a3ca319992896f20c405086170c160eec1e085550aba12dcccd8a9a896f20c42ad885f096e66244f144b7896e0d342a0944d1272295a25bc4b701420f041dd87490a561cdc296810f1512167c0fc881d2ded1d264fc8830896f07e425b87491056224a25bc8310aaa176c05083bb077e0f042958a972766163c52487b5096e0c8418d8a57144a53bc51b47499062156c05086170c160eec1e087610a5a29dc48385ab0e91241e0878737077e0f049d994630b1e58140ad87b725f658e443d8883118a26cc3f18a2f14a251cc520483190be02841dd83bf078227bc4838a950a5614b439b810f144e20c455081f912fa2a942d5881d06e65bdc54f93b31496581499a92fb054e28e24bec907152a25761e080a1077614ac30b860b0eb520c61e080a1077614ac30b860b1061241e42f89ef0142185c30583bf078213a44838aa1290208342f78a5730c6205c3ff81f71546163c5528759153e0db42d68741303e5bda483c4e910be27bc012801b0b5222ce09580a107760f048ea904b09e2465a42fc8b310be0284a62895d3312241a4aec0a1298a217c53985550aae662453148b3916629d2495c6cf323122ce42f80a132fe185c30583c10ebe29cc2ac8aab15726294c08485f81420eec1e0897c877b453428284ed22b10286050998310be0ef235fc201259606da1dec3bd3306662453a80a10ab629721dec3bd1256185c30583bb078227dc3ad8a02877b660c05085db0b32185c01283bd05861afc5328cf12dd2276cbf792250d0a295c55a836527411afe30b8025058624ac18c9885047a0554262c5270f610ef6cc188b301420ef4541944d25f6295ccc484c50ab6282c51344c5942e0c2451943bdb30624ac27488b30142176c2628a6519e25fbc12083bd32661afa262d98301421314552855b0e93662453344c5916624ac274854106460ef61dd83bd078244dc8959139227e1d24951853701f21c84c7784c49257028449589c9330625724e4c5550aba2a6a4aeca950ac62a8a495c0a10bb66614cc489070aaa2762483ca9533022982459c0a1004a22ccb3c890733062a542ae87ed153522ce305801b043e09f430b802507760f0445983232b8624ac29887b1024a08f49419205058612dcbc2492b8646149c0aa48b39506660c050885f8aba29d2050c8b3014229ea3a4c40908423f52369d5e3078d02864f885b70b7a1664050834d2796295c5448a7713d228740fb87bd12ba055436989c8814314d43a4892b24ee295c0fb8a890b6e29dc3de8163041a173c29a8599143a25744e889eb0e6e149c42f997d0142274a4f5c5b70b7a27224e8ca1d1512185c305969d1505257640f830706462a0c3a19762875b20dc1d6492b8a6a27d43a448b3916629cc4f88535120e1d244f88559150605fc012801b02561fb2483c617004a0eec1e09679311e4122459c8b333062a82459c6170c161d8454c83bb078227ac88a88898a0a437a3f6c32302a91afe1b28a568a830d341b688b280470e241c78023141d14ee41486fc838b1b3c3688a8d330e283a050c2a514ba155c2af85cf0b3228442de85b713d22a0c53b8a89105e4becc2181630f7a28d4240838d026e1dbc05089d129b25b8c5408a6d0d7e206c1ee895b12ba1ff443d88d11352249c483854126ae4ee407c8721038a284c50640a1826e0e343de816303ea) (ReplayFast.packedGroup 6 0x301e3ac8c070e461c94382870d1029301e603875883bf077c97651e783be479a4f9c1df13e558c60ef98a88d2f077c34b560983be65d2affc1df32f5006e0ef801aabef077cbb955ef83be61e2aeec1df300d57560ef98a0ab6f077cb28515f83be457aad7c1df2efd565e0ef98a2aaa7077cc4b554583be5e5a8efc1df23bd54f60ef98b8aa73077cb39553383be594aa8ec1df2ce11cb60ef872ca937077ca4d4f4783be3d1a082c1df0209500e0ef94028ca7077c329404d83be01323d0c1df0f4123b60ef88eca437077c90d469183be1a42159c1df056500a60ef8028902b077c40a41f183be07c2979c8192e192d860fb835316c24bca6dec1df0132024c768809d04020e5c05f81f132f6465c1178dbcaa37077cc5196aaaa2b077c97683fea9c71e4c95e54dd86da4d7aa46ce0f168e122c7194f258f1e14dc7124e5d99be157466d41ed8ab639720efc1ed03be57dc79241ed83da523215ac721056953260b1996ea98b158c2ac8d08a91b4cdca464d019a061574680530b8c4e4c2a96ec62725b9530638e9550a97b183c3af548f876e5ecaa46c1df2bde3c9247ac8f523b951f620a947ca917104ca3e548984ee57faa43c85310a2566aa3fc64d080551f629b91dd2a8a53fa439c42b00c2045e4398116a8cb00d408d9279078d477629b91dca45f03649ff400f888e003c91754638ace15746f9544faaea5852a0fc0452a7d317e0ff855d0ed2054a2eac55d1cd5166e2d3859b18bd174e2ce8c9483bf077ca0f81250ba61754a18d4291c5238d42d08e16a85350a42d3859b1c5d50a670e859d1c29507e2e985d5282f504471a8e290b4a2f62a08d41117be16745eb54118b3e58229abd35719e53066a0885a9183150465eb859b17a54fa630986090d814f7631986c0a7a70054acb43e580920f929e7c6832b7e1ec40aa93cd255922ee48488baa79b1dcc3b8880d229a539a756c3d307a2005430283fe8a7b1dbc29e43e58a6e03dc2b5892d2032245c1f247518e3e188c3ec868f0ea2262c42888ad1d594f2606280c91e994eee31d93f6a75f147c98253ad8f1e107c1e2920791ca23844bd8965240d4e760bd87cd2b8e0d1c951936fa4164eca9abd75719d94bf646b898310361b4424a98c129ee4bf437e4843906a210a9a4c08d291933ee24e8cfaa6732174a8953358eea1eba965c20126920494965533383fa036a998c8270df94cbe2dd8458a61f07d444253098d6e554c4bb53078996153297ec6b10d661b440fe80b3104e172c1c788d911a22544436925130e6178c06e80db24ea0a643e9802b085601a4322895b0f164f2297cd24d31214bde7688150a5e318ac3b052ed80a659720ccc5a503314b9e413936ea5b7206c3a1830f0fc24f54aec52a5811a4e4a951c0810d4e09aa945c0c9004d49c60fe97da946b1efc51a525b812602647684a378b7628da922c49503fa4cc208cc0752c610006000800d023148de02b8026a45701ccbb547ad901a200c3d652058a364b028fec5b70bde0764a4240e7823a039a440c881045519ae017993f2a0d19a633585f50cd147ee13e98c6a3d300b403051e78ca261aa60ac8b12b6d054e1878c1529e9006e00d8152a3ab006ccb551ad8036519230dc01b0c35469e00d96caa333006cad74571803615c26dac01b1b6904a600d8128a32f006ca08518f803662228afc01b30c1456600d93ba8cdb006c336514d80364eba895c01b2851412e00d97dea093006ca0b4fd580365cba7c7c01b2e853e3600d96469f17006cb314f878036513a7c2c01b29913dee00d94e29ebf006c9e94f4d8036521a7a3c01b24553cf600d92a49e2f006c9d64efb80364f32779c01b25cd3b7600d91fa809b006c026414180360502768c01b23f91b1e00d86c6804f006c01346198036186275fc66129b93a7e1b696db27aa1f9a5f5c49b17d65ee270fc0d53286469cc4d4be78e5e160c273484b8e3a562c425961a942f20b450b4baf90121c5a0f3c1e503cd0f0640f83c094e707e45394ab983f60e8a511c81f144528461b68a1093af14044eb453b8da214ea450c39911412ade01983c6956b0db4c864ab39042603a558c1ff1c3d2abeb2d97c2955b12acc5942a9825e0aa2555c0c72e4d29961068a64955320acbe34aa78caa644a552c72f31052a8e3139922954307ecbff41758ba65dc2032c17500c92a7e36f9950953b10b4a0f4a9b87b23b7254cc3d91e2d2a5e1ec8f5e952b0f6474f4a9387b23e32548c3d91f152a3e1ec8f3c951b0f6477d4a8b87b23afa544c3d91f1d2a0e1ec8f7a95030f647c24a7b87b23e1a53bc01b25f921fe185887e94eb07e49764a73903a50c2536c5a52ded299e183983494cb5edcb2f42bb8ef60aea531c38d29112986284981e94bf0d3cbe94a5d81925eb252bc6832e21294641296a4949f4d0492d4a4da19a13cc86240c181820a6a525d251135522ce41388b294931204c214a47a92e494c14c4a41890228fe41996c2947b0f647a64a3b82e216ec9a44a39a916178a51bc171040251fa51ac161331928ce09f84dc9463428c1939086945f207cc464a29816a4da2513c5ab26c123260fd8829119128963309358925707ec4954a2386aa616a1ddc76f0775287624893f4942f1a043874a138b4a2752508c5a5139d283e1a181d71e8e0d12073c01b0412048c9e994c90126))) (q (ReplayFast.packedGroup 6 0x431cc56905f0c8a3ecc0178423008e561a9d4c0cf081656047d94bbd817e12aca3484a5019e09c433d8671047a1c245de957107fd117e5d3937e80bf117c02f4bbda0be43547d990c5218e011cbc8437186c60dbc1b88bbc83431a6436240bf84e202fccba9517007206849da81d10cae620c7688093070d35766988e21192e1b5470549f1807209c433d821e867337346468dcf1b120ce46ac4287a82227c205fc0bf04e20a1c9da80e92d2a5fecc52870b2b9e18d49d4821f062e006472e83811aba0d2a6ded8ab04710a1e05f80cf0dd65d9c07484a528d236f494293a3017a608c11d828725364f14ac284232d3b42047fc827721cd5616ac28062a78b188430e90e69b7b09c433d82412e790a1e31e86450c860ffc83140bf817e4f1414393b51b7a0a12b12c63524f902fe138962525ea1b7405f823f2d3a628a05fd62525ea4f1411780bf072e08247a38154a78b4f14b12d3b504e2662cb12860724f9664e6e58dd519aa36246e98c5f1b9d662e9d180bb017a5adc13898171ebe0e1acc4ce17137e366acc3c77f060166161059656b3071dfc9cf5981824a0e1acbfc6290d8965ee0f4823f054165d613898c4b2df030c77d566dacda4a22cb6d21102a965ae9fb8154b2cf150c40a59518d521862b3ad64d02a153a6b3a84db29d15f8ebf185c2b287482cb095931806e0552c03c82310323a12968c34b0f8e601a5f2d2d117c9648e31793f6b2332eec5c4830b1735644eaa995970a616396c41922b806e48aac0fc80d10061ebaa99c64d315550be1c988150bb3486cc0f42038d5215c2054d181285e5934a9980390bb2080cada98e501516436403990c867f0cfcafb5911a31e1eaa5dbc5ab176d6436354877eb1ff040c72e56138f9a584a3e7c6970f9d63be8c7885eb1d318c44f98760b17356bc05458b3aaa649eac54d8c708715d4636b861b2ea1629e0ef84029abb1a64a164d27ab2e4afa589cd5d1a4e2c4c66f42fb85f63972c52c1dd03de0392c51ce77070d2ebe3ff8bae84cf099c13480170c0e087ab9bd73725fd55ce12186352ae53a0eaa9928085f30be41a54d7f83be10026a1ce831afe350ac50c0210199626e09f93192b5e3d348eb5897b10656bc0be588d8c0a4fdac44d8870d21509600a801d284a087a17dc2fb05ea090ac43c03d2f0d269e3b589a6b107038c07081f0b0f33d340a8586ba70a0a8217bc2f71029618e2869046b0c3411c28892deb06b1a64c0fc7c70c31175e2eb877d0c3157062d58b8c982330446df459d8ed60c2cae043218b3a0c82938c61304d92d562458d9890d707f493887f110d52c4ec4a8dfc96072d5c5788b55160662545895811887210f424e92feb01f20cc2538716ad5f07a40ed8156a6cf4d9c40196aeb0170af41a598078f961862ba5d1992e95600601c969a9cd7041495f4be59cce39ac2d58be4afdf479c1ff57ed8c6a56a23bfc77f0ef61862befcdb50b291a8e3518814afb71e8c3d38814afa7482ca8c57c78d3a1862be1d25515e95f060868a76867f0cfc0f857b78c6a659c362542d8c6a1b1289ccd15061636527e4cfc9226e103489c518b80a650b28a0cfc9226e10848a0518183ba07bc0765145a28a5edc8c5879323015ede3c887972309195e40288130e21046e32b811aab0300bc3109580a2935b1ca735145a29245143c79140af671a5c362539b848210f28b5d39b043d0ede1da83b722d55ebe3d694e6af5b65743f657a5a55a0552bcbc23b02a95dfe1108ee90e5a0bec34b8618aee74bfc21c5771aa2e03a2a4cd77129322ec2bb8c36b06d22f3abb5c20124795d6e07f8e5caeaf18cc36256cd8c861c1ab46d67f0f1e5b3447054d588fe12d2903c78f0a0a481cb3f549986ea365a383c6212d1901f638094990d3a535403e87068e93011c322958680bf00bc02f874910a5194e3298238ae8756bc052572fab7e1ec4318918eae5718c436247078ce218a438394030c315c9e8cb81f0ae4703fc013571f8fae1f7486b441982c61ef420c550d8c6e1474a8648759da221d2608c30b1a392fee6088bfb17fe5c761868cf0ae3336d42c957118106009ab86d1990b1d1c56400880d0e295c16306826eadef433c800911d223623ac886555ba99a556ab75d8e90ad15b8e4998568987730ec67850ef876a0ee4877555f8fae447242ed55f28a2217272ec72d0585256634799308c07498c9b89260801f188c34683b70aee1c744ac860311f624740074c3b9cba159c2af8d08987320541c98382986f5c7461d8c370aba30e2b6dc1772db305cc01356cd92ca19a2a16c54928595b2e314951ead93147426b5533aa665292b5dd62301d15aaec0593e2ad4b1b44c01569f89220b82b4ec203017e36f40725685873222841c190aeacef0e5409e81f0ace720b43419316ace35a141a24fdd9fba03648ba5663841202fc0f856618b6e521440085eeacbf150c2c18585102a077cb3052f38b5a4bcab2ec7410b5a1f9ab2dc46925fd594e28d95d0983b146460e522f805e48ba98ec049082e47a2906c61f241949e613898c6a0af189c98e49538a22254c93c88c6a0a754e40cd81f0a09b149ca875047a0ae4134829850b208d413627984f52099415ec009056aca301f40f84e718f7e0d847385647986a58e6b668dd09d2b148474a5635863e640a976c17b06920d1c06a94552765) (q (ReplayFast.packedGroup 6 0x4b3a0f6c1ed2ed127264e48cc297cb36943a18da697c7157470b4bab812a07b407192ce973f1ca4c474b77804205dcb0f4855ad6e07b442a4b61827e2d84a0749c9af3a27225b0c80f2b0927e660b87b2925333546e98d591baa625469144ad83ee12b2289cbef173e62545d544ad903e38fa1fcc82516c107b612094d903da0c1c0288be30a26082425689f91252021404a809b25ee3b440878b772ece305c0e8984d0cae0384c41905302b63d345f2823b04fe0874a3491671fa60fe466183fb068a183c5a94b7780a20a34494c20913f22f8c256832329b207b4028970927464d2c07498a52d2a5adc05d80bd090205447a6875d0b8e27b461b8c17309a0a4410d988901aa57bc1a3859507fa2ddc6ae8928986f5adc10481511e9a27b4a6c84ad0b8e1d74b4a98a501d227e428980510d721aecbfd95a70e16373c7e98cc328064dc49618ef307fa2ddc7ef4be380a20a245f14be599be37fc5e48d91103e5e325f1cc370cae6134104831d00a25a54b5b8151095a0e0c13e988906952dde5f18df12f322f947438e672de646ca589cca518f2328c63998951901297e40c87430f3527467e3842121d124a65898dfe8d8f274465c44cd94be355a255c8a12d6907b62558513060e014419181ed013a025404d89292ece0824768815113f24b7c24080e1048208ec13f821d28d2305cc26865725ea414c7a6916707f20fec363860f16a60d145bb43f981c200a4266948507f218645a9805b312d1b1e1fd860f16a60d1436352e9a5d2159cbc48bbaa5d32f142ae8bcc8d8f4ba42b386c6a5d3176ccc952df8482074290cc6130d4a0d7c40a492980a20a340f646c79fa6156c4508db8894b1b1c2a741ed86460144b8481ed0482086c10e98a52d2a5adc60b997107aa08249d181512bde02ec05e8f4d125107b619184ab060e014435c86bb01d26294b4a96b72ff61204252870b095a08249d1966302a202ec0f6940316a663341a141ed817602f47a697090a26014410d8f8502023bcc0f68b769de760dc9494c4f899616425bbcb77189d12ae255828900a131667799950895709042554c4fad661b52255c0e909561294b5b9695314a0c8c0288c37182e08249d18151017602f47a698511252086caf749298eba0ff40f68928986f0a2c0284c2f97ba38ec43e8d6c98271da490c4bff812a026c768981696ef5e7436a4a5184124e8cb5b80bb017a61e24f4d2df30c24bbc823405f8bb6017a494cfdf2dfa44720f6c5db1be215842b381ec8dab345c6428d9d1b121b546cc44ad8412014404e94152d6e02ec05e89e881cf171c2c1853080bf56342d385a917bd0146b74805f17fe63ec0738bfb17fe20b434182432ae6539cbd7931700a24ab497440e781ce12b402f8b7712525ba46094929841227e407384ad00be2ddc6278bff31f630bc9e78c61262658943428c370cba29444d08929274e492c62c4b7781ce12045ff96250d0a4f3cc7d805f16ed4c4e02f96250d0a30d2073cbff262603a405d80bd27563d340738f40ac4b4f3c1048bff00be090c4fc9625095612b4a348c37315a3f7c02f9625095630d2b12c1d12c4a03a29e7cbff279d55ceab797b72ae5175e2eb881497ff4ed4183805f0646592c24084ab095a5e3a5bbcc29186a313462596b906ce300a5b7cc0f16de2ffa5b8cb7716e230cac55c0192b0d628e1b08a72b06f201c2eb580d80fe1152bc7cc4b186a311c9fa8c2898a75c1c62947cf82e21f3a62dc1f7074530f6aa9951096df0db45b747cf83ca079c0b787ce96e730f41b68b7296ef0d9c1b28b7698ab20941ce4203900e080a628cc5118aa31842ac8c5898ab5e3c2aa8c5a98a331546288c52986f492c61b57918c4a60dc35a40eb829e496c075578f8ac631462ae8c5093d71ef44f55771a3ce35fab83d70718815d8630f8748ae7b36d42c8564983c2020c0a0562386e22e241b58b98978716ac5e155d588563edaac3c2c32d0d30666cd97f71c2d168e60c8e291c2e168c5ec51c1904a4702ac0cdcb2b02374aac2d5d531561862ac0c55d1b9d55c61c981f0aad300dca9c54bd80a604fc20154258052041429853a98c1a100a9bfc60529794b3ec98912aa557650ca6642698d4a09a283ac049008e41d24ecc3b513b1474686284211f652ef66e78dd5177e16ac6e793611b112ab62cc936093e3108c7e247019ba61d0c6ea445fa3a26034955435f8c961e0a02fc45f2a2e017a1a8c27106a2353c1af8da680bf117c02f8271155a074222fc05f01d102fe7838e9108463ca202fc45f0e1212aca3491ef095602fc289937f00bd117e255946900be02fc289845f23de4dfa22fc45f13e21c02556c67b24f91c0625584a5155a017c13891d1284a0ffc302860d2ec2087a22fc4ab28d2017c05f851308be27c4255946900be02fc289845f04e20904b5b82093246053a054d00504f2449202fcbbd00be5dc4bb3405f977a02fc074805f218a01f631d884880bf2ef40749649017e3ecc5de90cb083a03a402f80cf04e219c411e905f008e5e3c86a87010151017e05f8bbd2196033c37592cf218e3ecc074841100be434c0e895812c46431202fc0bf2196104402480cf04e219ec11e92f5275255a4b11807d2192431402f907ea753432c2088049019e4354bc7884921892ef605f80cf0dd612ac2529469218a2ef486986212752) (ReplayFast.packedGroup 6 0x2af68578ce31cae59224dbcacb136e2af2b24d861215d107620e90b6a2b3201c8ac4b7f96fe0f2217ec2ff05fa1dfc0f4869b2c91613e0f496488253076c09481b8ad33395cae3984e86a30d44b4c5951900e196a95dc1e300ad455e95d86649ccf14c42a299509c875d3c9dc4c73ab5e028a1dec3bd22ad15c6a9986190ae231ca5accc3b1cce2e525a7cb4f1c862d642ac8b64b36b46148b184f922ed3f36cda80a29f97097c30c4c799f9a31e47e559b580ee098435457e5ac26170a725cce3212938f62458e3d0ac615547254e438ac615545ad4e3d9c86122c2ae8e3ca98b015cbf292369a0333c4a628d00a46f020c8259236b36704fc5b0940f2a32015c10181012fcb09840135095a12a44da5ddd7e5177566c63199210b35f66ac3d859ad94ce66ae47f8154ae375c6c7ef59a991fe10e2cd3cbd3011a2cf22a3c5471cd566960d880a6b347040c16159a1894e1b0accdd29f3335667e01f9538b33b496c9d1599b8f0610e2cccd4bd0871665e01f912aa317462c23f5995841644aacc9c051096166363268d7e9a0334046785299a53242dacc5c6f30cd10a8e37382a2b2eb014405342a381960a8acb8d3ef0c31654629885330a865f9a3c1c81523ce1e0a369c6d30add651e87390c504f23fe2b67d6cf1b4505f60be81deadc723943c796e281571bec055963e83331acc40d8198b287235c4c1991ab26b1b0c86054af8c8a587291dd22d11a6263c1b5923b0bba52bac98c6370a460f427e6c42108123f32c8dc6b30df14d3e368934eb21b040c16258ffa99a482ca2d58fb9cba482c07f852eb19b0d641b98d86b0b33e3423b57d7afae369a6aac34f06ce35ba5ddcbbb1aaa0d846e24bb592ba2ed46664bb1b0b2365c1b98bb0985b58dc61658619baa36241b68bbeb0b30d9c1b28bcea9e361842004ce3a9e2616467148818a6e2202c65cd6906aa38d272cc48d14513956590848d1b31249634b8924969b39645a68b67091a39525a6c489092a2d32c5dcdb53019625e6cd8e1d06ce339ac44c9db19922e341b68cf2af2317ecbc8586d926e15e2256cccd197e341c6818b9111421efc2d584acb0c71414277916093b7276c6d383731765276e1b289da97775f945dd5861913a479ac1bc8390d2d15e60b18578abdb0784af6580b9b6a165a0b9c1733015605e8cc8592a6372034c8650478c0a4c6a72ccb6b1d0a122c72c41eda04a435c169909e8207040c0f64d2b80a21b0a36cc6d90cb527a64f490470a1e34aa561cb1515862d7443e8b58b00f16ec22958018d2e489abfec61308a559f6b3e861332695fee81a912705a642a2bfcc367215d55c68f98729020e040cab882c0afe7408c86182d321395f8ea93902aaf874ffc83e57698e521d8222dd9370b0214640108d7708b51a8eba295528d3f1a7c3515255a4aa5da2ba8d02921ee0b6c86344e18b021382b46d68d006a00cc7f65255a4aa2d142458e0c8907120cba84af795ee62ecbe157b79aee489abd7c6d12fe50dd61ba836919a55e76bf18530af3733bc577849519d957be3d395ee984f1fcc9ed4b7396e6309abccc1db08fd5e5695f92d4af1f517c06a57858b52169c5e757699686382c2468e3093df31244f78c46aecf11f4bb1c80d10121cd47c65753a19e09e48005751affa373ab84c4f323791346268970cad7b430c811851121615ae670b8b3d092a3862b5ad86d2d6a43842859116ad6b141428090e294cf299cbfc90bf0f1e430ab58cf8d08f95a9679e82a0ad1b3fe40189026acc71dfc8ac564b8c26646ab12c5330a6216dc273561fa19e447416d9030abdf1e8c34b861a983731346238c0316ea21f460d55ed83b206da903c423240d572620f968ca45f10749175585882a3db2952c36925491d461688750946b0d6c51a45df8ab2177a305c1f70c1555f60d796bca2bf08048af4b71aea6300a1b8c37116e155ce36c9750a9b307acc7f548989265a924a9c03512a512de41284b69d7f208475f4c2b890a30aa9ffc03329114f3e4109806a74f09fcc00535b872e598a555c48d26b52a9e09d8aaa8f8b014c55340658f8a0192989c5810a2e181c22c80210c121392136c33b0c1209f4303979b04d9277e0fa89de93bb16944ee4463891a118a986c81b328d08a610a8228a5eb189c98652ef805e4ffa305c5cd0c1518061b9998c8a731a3c29c44bf8c0212fa91dc36b247501b610b806c90ff0d6443f49cb86d2272a974c1f92b914b7e0fe95eca36709dcabe519b8212632a8a5c20130c9451e5908b551b4129ce6798cbd19da29cc5c651399b4a369c3a08d9aa12b42548a3868f2f21426e70b8e0509162cf27f2c625078a238c4b99599202a426a779d5c724c13a1e83890f523ba444a687d9591b492fbe29885330b76139a5cacbef1a1e0d9c1b68b949ccf4ba41b283732f2a37126c8c8a11b2138fe6d385ab176505060a083009b83584c1c14d91a9e2365a6aec5970b2a145c2e34d579fca2eea695c4f730c6466a687cccf06e62ee25f7cbef1b820d946874bb59b660dcc5da4d238b8e170c2c2853099bf2064bb14051add20142661d139061234aa65ccc81197232b4b8e8cc89973328c69a8da52d622f72651c30f0616345a640ce3319da0c3c6d04c79882a452a639d5970a9d2eae13e978490ab09741a541ed820e07c2028c05110aa2eac0f64c37812a)))) (q (q (ReplayFast.packedGroup 6 0x18d4145803d062e0c8c3ae88392c961af45a9805b1f1e0474aac96fd19c6435a7c7c5c7099a3e3cadbd58d21a10a7614e8edd0afe20344048a7701fe5fa2ad3c11f024e53ac19195a6ab6b29dc14f55a7823e049c09284e9062e18d4145823b2b4e61848698fb3218a417c0239579097266eaad3c8392ab310f421c964b2f961af425a869907d23f240f287829cc34a4c4078e60a9d73e149d14d6180f6569a6abd05f1f66533c8624bcfabde49ea5d2d4eb174a5eac5e74ba586e60d646b04b2387220e4c26646c7af12355a266c6c7174a228426644898912125459146c791421b1c5d25509a3ea482c29654d997be0d6c5d454c9a3c611faa01c48d1b514d26368895e9a73189c69c4b4d969a1d0c5a54d6f86e60d646b7528ba79e20744138e88a3c703149454a739a8229ca8dfd65923c63742779cef324c522c6a4188b124fd46968258150a17358ec85c51a3aa1262025c4caa517125dc42c295dca33b06a40a8406580ca0afa0d4c1a9033e07c26b9cd7311354656c84858332ce275a8b4c4b51f930fb423884692e213e3e7e48f8ea2af51c45a98d758e62395a1a0c1f10682643269cc069245d275eacb92c093a7274c4eb434fb0ba36cc1a78d7493a7274c8ab850b1a71455e4e99709234526264c497fe9fa338746cd83551ac93f267e484ff0a0245a27e4d1850a16458a730c13f0a9e37164008dc48217571c0858e6093af46744eb91a509da46fa7c7d17f231214148b24e61868a0d0c39796de9cbf05c42c84dc5900e20342eb4db9837a05b47af4db196a60b0c09c81509ae7042cae392629a8333cc5c68361197926264c486f89a77201c406880f0bad243e34d890e9a7313d48ca45d59cbe17547344d279a72396c6b9921f1cc12ef6c308bbc9393170cae389c8803704f400d4cb1834a5d0a5bfcb7f0d6921d6302860d0c1e580ccc146bf90ea1afa141c28303a11a0e8cc85968407090c341820297772eec658830f061234ea665c02f1947011caac4c15af9237125ddccb11a320c2c6d84b8983c607bcbb84283850612c2457cd891ba60c3c66a467b808e19148ab417da9e2007400f817c8ae307f49a4441d80be65dc71a43f9841a20cc2f742038486080c100841d330a1a14382870d02aa53f4941915524960474092998d1a4e30f42b88cc330120fe46614571877a3f446e44203840604f4981841d0e0a3504101839502aa4b9407f870d2b6e014433d88af0efe097c38488070d52086c09586850ae12d666678cd31712332cb558c6a8ce320aca644571ad5e12c422784691f1e3d32101c1551a82107410d86710cf615c4101949d0e121a1425084070e0a083413899850e1a53f494196af0bde055ca9c94d909d2149c968838305223f24661980907062af45dd879313a10fe61fc8ca32b6a34d21fcccf10abe33a2101c41d0ae212846a0827d293a1a1420399850406330cc448abc84071074386820d0bde1664a7e81551a82086cb5795390e0a19ec338827d25063f2c08799850e121a1410183f88ae31074cc28c150d0a2d640aa8d41090253f49418cb91f9a330c382870d1b72156c2b38cf10ef619c433d87050e1a04fc2b84fcd982233c4667830d196536e6338867b3365305685d96af250653f460a8b5902aa350420e86710cf6661434287050e1a36e4a018e5d1f99500e00f811f080231e46f851419c66157c7104db98e121a143828051052236e425889f508fd30565ac8155083a305409f86710cf66614382870d29fa4a0c2b8c5710c262d4c7e6d2d1070530560aa8d41083a086c338867b182a42ea725d59523ad30563848291027e09c4cc286850e0a1c3402886eb29fa4a0c2b88fcb1f9a4a4c08091d709d2392ca01914096b31074cc28b590d0a66e25acd0bb182a350413e99850d0a2d648574c15883a66143428c153373330ccdc8481197166e620e8d4104fa19c433d99850e0a1c3494199b39f964744a01cbbb0ace2e5260ac13f083a35040aa821b0cf609c438487050e1a1baca7e96af0ae21a9c35299b3102a150c7418c14a443208c3cc4cb199e233341868cb09f9b201c7e64fcba8063f2c9104db980a254d4a804d41b246055255ecfb3218a1034863477b9a820c246dc441db18a1dec55e8685330a66e420e4d4583be07c4a8a80c5004d01e60ef81f100f2009a608cc1106120c3c6a2441d80a21072cddcff7219603647d950b58402025c9674abdb30a1a1455e90b50ef666e68d48cc2957b1a14cc290b5051a0a2413f8abcb36f3b4402b477b915e1dec325914d0e2935663bf88ae87f336246e98bbf07f235622efcc0318962b546218c290bbe3102cb8cd891b922cbc6e98dcb0bbe3352a4ccb95092226da43ac09f012e21d2661ccc3293161266d28ca31991594603c9650a933526467855b586123692a4cccab061a331a910d40332e10cfeb80833ea2a303fcadb514f87f60ff4306922096e752645b9441da53210745974fd18eba5bec8ad8fd10842454255ed849083a2af285ac62f24f942567e790b5229d080e38284a7094220cc2f485b73112450413e90bb070631e41c9942f080e5454c0682029f9301443759535311256d47e49094a17311b40f84c15a162430c85c84f91829606686b90d50fae434220ed0b1083a3ec28a9c1b1272942d62069152982b42c47d890c1303242d2565cc1507c5) (q (ReplayFast.packedGroup 6 0x5316b0f94c4a32f465c0de54c5831a609c5c8516b8c6a45aa69cd0b11fea41f47d890c31a7242da896d4f922594eb6c278300a6bb187c28293ac8a9315240f85169af7a2c821cac3950d8544b694784392632629a82ec31726b93e3eb018b53027a57fa79ed5ed262934ee53b8f3d053d0e56a648394946328c48654395872a18d414682812a3e0804c2c404d84423ba40264d3599e633241aa8cbc9a37200469d477b8aaa1dea1cad9330729144ea08851328f52e86218847e8eff1dfc30c8f8d0cea08d41f5865a875b07f4b854395875a00449418ba123b65abc10e828d0502086c68d83952ada20e4be5951f1f96454404192e504663d3268dc281259204ac07f83431f1d32e6c1a83489743633427483ad0022055465c9169213a63341d6801102aa45a42748cb92ab20eb400898cd25060554093811f050245a47e68ae720ba44b425a828d1f922e8421c851f2a32346c68783091a692e861d68fcd15ce4174140828d043a633433a823d174145a6b258b52a0bb525418797bc97432b9c1d6801102aa049c08f92832d5e2e8409f971716a61864a8f912d22d253125d0cfcd1a36343c1848ba11a8e63046a54d1b86160c3c2ae8d1a997333c4bcd8a67047a32e42199103216e1e4c8854cb9880a32e47d8905d299e42c265cccf1080a32e43c99755a1d23f1ca679072a0475d548114cb9af3632e2c66c3ad0022055494193052ada592c5a9821d05024b447c757d590025f52c56c439087a126c20151958a364652c4fc20d087a126cccc8156875b08341d6820d0022055c10e828d0502086ca8f904ab0b3086cc1bd04b02ad5e4e01e9538a13b42bc86182d1213935ce6b9891eaeab5d5481c82d521ad5d5616b82d92049408e85790c305b6408aaf9c103057d144e28997931c695356051807300e21a42a64c31d00214e2e3f9938a9cab39546d15499aeaa2eca8bad5ef0d2d0bd61ca82f50d2d40462b185591c413f767ee9010a2e733b42ae8ce88dc70a6c23c86e3080126b684689ad21f52816502838280230c8c008516fa2de45cc3c79174a75f627c25c405ba9326182008cca31e920a2c6519469051a328c31986bd0d3a1a64345964b2f96532411d831700b61aac12080412592412c27493371cfa4a3ca7c843b10724ebc6ae93ef0f06150c2e18010a993328c146805b0c665f2c35e869d008251a4825842d1cfa4e14a6a517d89e214248be503ba0764612814cfa9206a105c81453afb06e1af27f8cfad1fe203648435231841a4c628dccfc101b2400a82ad055238a13f48dc4693885a532425a435f8d26401202dc05b194600fc91895f30c660f549d78687085e0c5cc58951906bd3c569e4847c86bf20e4c2c8f1506bd46c68d88fe8b143628420158a3845e3e1ac50c7792525016e1458ca3007e18cc99284e9275e57cc3558f490d7a592c345869d023e0c5c092823b05860a3402d8011899a487486990d720be434486690c90c8a187c00848b19f7e446483588b121e1627e21694d49103220488058819f0e08e2c34d869221561e6869878f21ad6166b25951f30b249525a6cb4d15ed619e3c7920c9a1b18846865863a3c611f2c2ec393057d15fe12c857ea617439481a9127261642a2244c4891651222627788889947328cbf4985d194610143268323311561768f78ca2874b0e9441c5809976a54eabf4d8092fd21084c4f57e99f6a105486c55238a565ec42734bb5a6822ed215ecedd057a15fa954ca0f06921f1c1614bb5976a62b430292a8922b1464a91449980c6245424c55ef83ba17ba9b7d53309ba622a564d54d1f592b0e56197e10aba2b22593cac916c924969b782c089ab1354af7448989122c9a1afd64b06be2492be4c2bf0e620d22066c04f0199328e1208ca2af635ec429956bfad7e38c2a6cd9b7004d342646d8aa099470a2c6514ac995922db443e8b1a97e32d9458b8af489ab3b7426a857f94ee15fa5d6d8cd17e20d6c5d64cc19a16330468498a31725328ec998ca29b7336e48a55131a32e16fc0de4d6f9ade536281dd03b05b60b4c898503ba0760b44820503daf92448c82182d120795f865b28b1796ce2c1cc4a8b16af93448c16d960d85a644caaacd867219d1e76411879ca2cf459c78b4ca3aab2583465157c1813e4bdab06cbcf2c962014a7c960d12c1328e1458ca293ff618c4ff5777841a61e2651c28d0476086c140863506460c5caac97770296592c35e8b5300b6328c27493372b6d328eb7d9009224e3f1c87490730056188465157abadf64472bc4d25d2a7262840955777841a547c8d25195ab2e4652bb8c82f32215c469a095a5107955661409558ae135bf486b4be39c362f8c70956df812e027c1008f5f25ed55661469558979f592cab68bcf2f6d0d4e65d8cc706a62e2a5dad341315a3b74bbb857e93d300f411d829c82172ed4266810b13d152be8698fb3218a52bc82f4225844a520ab47d68d21ae07b486990cf218a5a3c84f56ab9f523ed47d789531f8d58ee5918f04abdf15fc0f181e92f81569e27590deaab35564947828b27c2569c191823b0eba57bc2668bb502164b52af7d03f1aad569eaac928f05164f842748317064608ecad383432b6f13346ab55a7afc2482c2985559ab4e55649d19695017602f47af828b007a3e1419180ff02021d741a184cd0b8e274cadb5559ab4e) (ReplayFast.packedGroup 6 0x349c298410b8516042a45dc5072059222694196af01051ed6bf283828e6b172c2e785d11c91136e26d8d5887df45cc678429f91122d0a0f3cc2f0aba359c5ea887d1c4d042e08581e707de1cd4ab597212d5e0a0414f473582aa55ac34387b5252e4a0c14083492c0a4beca9d99a88e47417ca4590c68a27505c289465b8f2e58621f7c1e70216328cbdb950d1e9218c429185292ada1af4ab58bcf2e1a1e8c3d3839103ca07741c99175325a0fba269c8190fbd079e269810b03ce66aa269c1e70216080c1108ee9046e4534391872513e623b421e42378cde196421c41e78646042c11b88ff0d0a10f493d87250e461d7429390470c621c2c38184a713e650bc0f38391247e04941f7c4cd282e3d4211bc323046d0f3e964939a846f08dc3ae810a846f0fbc11b9573307d08de35c868507de2ebc085927b27ce134c2918727079e08dcc69865b282e0a340df465b8216148c318962f251e0d1c146940b0a27133486844d38d0a10f21f7c10b0e161c0c19183ee8957354c6678d1d054e32246db8da91a3a4ee445d936487df53e4c5943c1af3a171a1cac3431ea65b6211bc5932e32163c03f942108ad042e1ca93e7051a08dc57583950d0a042cbdf85132e26476c94784d3175e0f0428b920b068e1334cdd8d7315de40ec1f785dd2fc10fbe821960d23110f061ca82372e26144c085852f0b860f0414095c68783042c11b852f0b320e5435d86b90d0a134c21d83ef02aa0c1c9c294f923b65c4c28997bf0d561334cdd83c10cb61cd415f810303e624ec58b8889099a12acb818b2c92772c2c5ad8b2b16da53bc58d4735872a1a145d799532f7e1cd481d914d07d6523458b88898aba2cfa32dd16f164d0f0667883c115ea157457944d3846e4a3c8ed83952e26144c575810b0cb6145c90584d305020d0c26681ed2bea4342269c3950d7608dc9c2870b29f21c0c32d95971ef6476c9058aeb021612ec35c842d16c212742408155060e4a3cb898513079e1a14bdf86ab09a6516c266823b050248dc21f81ed099a33c45ac8aef03f65e8446a88d9124e2544c3c8cc1155214f4659465b872a1aec381870b15d610b424e8481046e055418394f9251e476cb8985130d0a042c29785990b860a0411d926f2b8e1334b18865b100e357421f81ed099a2c0c5ac465b902a196c8cc4513846e042caf69336846f0a34575810b0a4a0e5411b98d30d0a2ebc28f810f2f7e29cc4eb89b71ac20c1c1408d730a2653341a2834923460a940f194d7228e222416e88b511aa24ec5628b5f16ce2d944de8884911326dc67898791111144ebdf83950d0a042c575851f0a4a08dc5d798d314e60f3c4eb89b71ac210ec18b995328e21cd48a683f32e322bbc28990d09ae745c48b797a89ac3629ca3d90d094e704940854237851a0e54085868515d6127421687030e16149428f86bb14e60e4ca6695cb046e0c5c0a598fb1ea63d34140823b25760d0a11bd2832d5e090c7e597a3046e3d32539c10b2f7e0e543428aeb079e129c24e842d024a1c0c38584810a4a147c27486b90d7613346b98317029a08eca388a731ac240f4289970d32a2163a81ed04122fd358622b801d1ac129ce0a5814d099a13a43558cf1207a00746b08a7320825cf4afa5041a26645e48b69187291641da6b0d8bb1ac2114c159880b0b2540f67a6845700ae29cc0f185912bea448c3c791869ae7133412191451ae633c48578c2f1f99340e89182cd22652bae1ca8685087a0e54342810b0d721aecbdf84050e161c0c253849d15d610e41f794c9062e0a04b1d8d032eca14c4c898d278b86160c3c14d03a5fe58ec381870b09d2047c0a68e5d1a0614ac82095b69a07170cae395b696074d7c6764aeb872a1c0c385810b024a28dc1008d3d0a6253e49c2951a8243048402649d78baa66ec2668b95299a5042444cabb15ea2bacb768af88bab46e488244dbaefe660a1a7c11d0099042e1ca868502164b2421e410ba5920e541a7828d251e4ed434297130dd64f842e38281021640fcac69189230e3f648b295c929890d3e1ca8703093a136c35d814d069e086c14089e92c765e221a7c28d02460e54381849d09b605343428439062e0c1c3858481276a5c4c35c86bb2f7e0a048ab834f25ae346c1f8914d2e9644c21a7c9850d5640f44eb888913a606f458181711a065eac1a785d51a4e50a40fe938326be36ba681cd011a0540f678e8f071a023c1479a8505069d22262cc898513ae5eaccc488891a1e435c4df98ca89b71ae435d821b319a0a0426d44ad8b8e12b4ac6903c9ae7660c11a977e87830f0457a44db8d0a080c21c94c92602196468d8d7309b662021cac3952f7f5efc34387b1289a0042bdfc6bb0d7263ba681cd0328ff33b467385a719e5340ebdf8d02a30b51fc21b51778362392a820d5c70686078ca8d44fda30a45dc27e9040b19b4c140aa58a7b1124512b58c3eb2d6161661b08d66b06b1a1c3d84ae9a4ba4e7c40843c195d62be41e08ae8af7f341c65f83c119990f9627883e4ae4b346cb92569981aa5a623a8c2750ea14fee1bc93faa517176c94557bd8a4e1d72a74c8192f7d0bee40082faa4331824a7446a18d42486220cc5a50831003e27a800ea5db1f349765053806e414a603c62b180d4b6e1b392daae17104c33549dd83ee2772aacc6cb0d9a2232a64d7730485))) (q (ReplayFast.packedGroup 6 0x254c20293a3270a0c8c18e8043043653ac0808ac30b461d74526c0cf149a438a527c0430b8d29368e691a11f812836035844689b313644be435399e233646638b8b06a632ec52691c08957409486684fb21890fce86690d1218a56b4864437592e659a21aed6f32d2e303a107cd8b1a4a0c346f4410380aa009a04cc63707ad024e0818c1a8087010c092820914a2026404992f680875ba45288209041e0254967824100850be65e78fc480872944107809505f2082404d92f71e9a12ac02192cf09d2033c191831d043a09fc1ba83f306ba13321f9c0cf09d212ac17c8c2100a2083c1048a51012a4b3c04d92f71e9a010c13f837508720fc41f98a4f063a0c8c08f8a0d09523e14b708085176e03c441c8c1a976f1334ae383450f8e2eda610ca51041e025410492cf18420c74c308cc0999f4f148e690e499832944107809505f2082404d92f71e9a4b3c1208043095613a4067837498430824528820f012a4b3c255824123dd2dce7d9905f008e0dd68628fb32af2434a1aed28d0eb5083e255820906ba492c0aa820f2dc2648ca64420f85f20d74107837516e608241ae973b249630821bac20906ba0554528973b24960be42558be7324657ac3d891451ba50dc61b8837499674724a808fe0984312ac5f3d7e92a0247ba1aeca5105f212ac104831d0072631410f86050c1236c41ae96e108723ceca5284032c76626a1aeca512a2e631401c84ab041201441ae813f17ce4c621aeca510072087c30295eb2a2e6314255820900a20d740a58be797ce6184b238f5731712f9e9158c2086bb2944255820902a24a3ca7c92f70a6614c409c8d7f00ea2f9cbf4834906ba07b466a4c59a3a2433a17cca5105120be25b7ccf32b8233b217ccc5916de2944104838707225cecb57815725063d1c9c493672cda1ffc17c838499630c241878d4699135c7465a4c5996de055261bcca30d852dbe528828916dd308605f988323912dbe18e838686eb0dd45b74c1bb3465d143c14bef8b1260325dbc5c32a45275e00e93a892a701444a980e88bef505c7c444ab93ae00ec2fb89d7041212ac61b4b278f2e474a255c2090956049c08f8b271f0a03b2593c4ab023e049c0a59469085a53ac9dd823b22cd1c1630f8704958753341c14a059f86105487949d78956047c09394ea93931984c3a4953af060392386d7c91b6112ae1048151027604e49c2863b008212aa2dac1890b691c163c7874a8cdf12fcaa8465783c20e1c1c1834b04ba3b42273c5db28f512ae10f8f1701c90f0637691aa867b439c89490ab12a640da17bc76b2f69039e073812707820494ac882f7063a0e0c19e8691029a5c4c120843903be5c8c03d83172416281429543c185ea5d0425380e7024a0bdc18e849d09565ec40a5814d024e0e0c17a839318e61a1421c84e7282e0e1c37584050781139e1c9817b00f2584a255c51b03661ed406a8a0487df505c0f343c184fa079a17bd39b01ce129c24e8125023e0bdc18b920b057e0b0c295860f0c26182497685c285ef039c34293e705ee14ac092849d094e1bac27483c10996505cc44917f22ca46247ec95c9230d0f062028b273112355a17bc0e70296049424e84a709d2170ca2d93e70d0a0bd42028c172fce2c9cadb41e79f82448487190030a724232073c2f52e8214cc25380e70b8634f40f386dd095665ec99b41e7840214c424e81e70e0a1c34a7c99130781079e17a849d0cae2fba073c2f50cde14cc298831d03ce129c24084cb0b76160c1f783970dba4e1425587190e1a0bdc07344ab8dba6044c3543ef85ea029c18b8387273a099c22f8c1a8783546cb7884e683cf1a1417a849d0cae2fbc5db808505ea195cc26866f13ae14c4299849d094e120427483070782170ca549535099630844e483170872482cccd83db04fe205cb0984cd07de2b0c0f38b13272e12aa610d5350dba00e47c349c9894e584417a82710dd60c1c202821d04fe4a244e491831fca458a5dbc2f50cae12745db8bef840234f49c2912d284a183c5f74bb793ae14c429984a709d2348c17a984d080a0c5c9058bab068e1334b4749d785ea275c337c6810cdd275e29985311af2129c2e18583106a0e4417a820b062a039c4eb8e7690bf3554beb46a1903a179233ccbb71b7519be60b885e81cf1c1433c866f094e14cc29899132c22170c30c80e709961a82073c66f0cf2039a5e7cfad1f663f1c3a88fae81cf0f042e180e718b122ee86e88bb22052db601084cf09492d9ea3797d296c31a1c21e449981b212625afc22d28c12d6631083c4967f08046dc437586ea588a593c23f2ee52c5e6108c6096073fb480482d31fe50bd617a893a891312246d5849528052bd665b93a51a152bce3a097cc91db0dac9ed42f586460bd23c1d85d1cb912b6839901d05a6416a17ac685063a10f43858703093a2bcc21c810b2ade18d411d86c5043e005420182f5021618d410f80190d8a1a64ab796272f8e49f4ae6927b087a668435583070586561c3c188ed229659c496a84ac95e7042c342843d093a668421c962724f655bc31a95cd043e14c400a84031cce151499b4aeb814e00dc6584a73a2463f04ae490e2860b3ed406c8ff885eb0bd418247838d3210e4a7c86970a861e0a476c439225a53e410088ed0b8d275e21c815123ce11bca5e493b82161b0a476ce670a66) (q (ReplayFast.packedGroup 6 0x244c14d92550bed451e89f881303de20140ee92c90a4a17bc0f5804313ea4eba0f5c1eb266d44fe40988051842545c3885137a26e44ee12094fca26f44dc2028099017d44de956828d1dd23ca47488f31008e187447f85411e0d15f61c89620813314a404c416982d215f23e0c42b0bfa17e4ac1424f849e520a158c7c105625112669ccf1196e0c3466951338726075c0f1816f2f2544c61a194350572425e30c908d846a356283dc033287d41e63ec935ca0ef010ca5f50599c3a38546b28d2f243e384a82bd07120b23fbc9ff9060a087410c2868507222d410e81884ff2065410610092d92f823cf20ddc201251e06ea81ec0432f3540ee850902705a643a27f2cfe50fd93fce98a813b04025b7c9884fe586463f927f5cdd51b120d9c66a4fe59fca08040b78123225645547f1837b318a1ec494b929116ed3f96100812322560974c62995c9fc705bc8ab83428c9f639c32745498a9220527ecc69b27b93f2e34790972b313ede96a85311bd1137e26f92c326313e2629592110a5d37166e2854a8d8b042c3624f85a8d246a2207c40f084e3eda610c68528d23082181d84f26360c0a7acc51120ad3d5e316987e9ea30524c044f47885e51a27a0c4212b1d3cee021810a8e9303643a44f39808627da4b8c43328d10246034920910c225ccacd809106c259a22ebc61d0cca25c479c40bb8bae02ea78ec43908d210f278bd8452771399e9b192748d2b12042418695237d39763948f8e9cb3010c25a4ba197420a6a729c6251a4d38068b48da09be3027c9924de7904a1e6a6ddcb3d0922385a6dcd82b079936de8608ff52f8642c207dc0fb310525e6a8989792cd106560e580d3032936ae41a93169b5307a48c54d9389d2364a123c2471979364e95f89d29af3482ca6694789ae70ee4a604d6fa27644fc8a195ad226d039e02880e69acf1c24c194d618bda17bc41984b29abf21248a544afb32612ba6aac38706e242ba4e4c9c91541046e38f80f502351c3e250870e9aa720a472c43dd816a4a9c1ee88669a83461421e4603857e0b04010927088a314ac301926108a25152694c68f04a5349e019960b27e1348ebf8853a987b1e8461e4d1d82aa0834ccb4d018c9a10c4c9c4cc18086028a65dc105326d314e2db84cb23fa17bc40396ee9843090411e820298370a04bf64bff9ba22cbc2468dc6879f0f3c83c91ae979f2f3c209842b1fc52f3e8da84151fd52f2e8748fc70846449a5dbc4cb282d2eae400996893e327c48734b73807e2812352c6a504d52c8e8f892b52bed294686385372199293ea2d85c2949b1fdcafe4a058c5a0f524f6cbdb091e2f624bec78f1ca5254e3198ca28e931bcc3a4487f8a2e4c923f8ce3b0d6638da3bdca05082657523b0c7db2e3e44a22d1d1210fb2448a2cdd0cd219e431c8698f2521ad0f4e6b78d40879f190c323907a86a700ac0188fa8813b188c30e912681372eac1c340438136010c04e92ac817b0c8c3ae409d817a07bca0a8074808701d41e7809d06a602f402194fd06460e4c1c883512df63d621a9c075013602f40d798a48567067415942099f9a2eec68085630ef503ae302860f0ec10386629859b188d02f603a80430412038405e8123023a03a492d83d2817b038405e80ea81c301d4021820901360d4c92d80e086a7608c05ec0750086082405e83530296048c08e80e907a73e148294353817a0d4a070c0e120a50f3e04d8075023a048ca7540eb80ea082407540bd8136052c03a811d024602f4c7294ea817b01d404e94ea813701d41048151270a667203ac0750412026c05e43958fe21e6a04dc241013503b62b289a68137026c07680431e8201d41a9c2092ce903b603a80e8813701d4104809b017b59340ab409b80ea010c10480512dd24ef418e832301d203b405e93852f0e04ac08083cf07a6328c8e48085051209fcc30839506a647946f38bcb1b2634a46af8e0103ee21fa03ac07529f2026c0218f413149026e04d807503d6082412081568137082403a81eb02ae53e478e81ef101e010c19193a323ae497404a809b2592040414480bf2526254c2d18df109460ff22d1c80b0952127c201860d08ae602c59191930b463d424a9c0bf072210e4c308f048ec31d843d8407580ea0824b578155008655a4c1144d9a9c2466ca8c40bba3ce100203ac0432592082402180bb01c255a4b7480cf17fe55a49479319063a6314af5927d047600e430492f71b6239ac03a92d5070e0d0c1ab8b7281cb64f4a8840bb8086082426c84a901765adc4f640bb89b212a4251895301760c8c0218209318a5a5407296b726b64e14ae6803d27ee3e14302860702025454b80951908be5c6c61a40bb92a6136425184a906460c74b748043041201449d1934b19460a44b4a80bb270a035401e8241043a621c7c2810112fa17149aa87ff31120d1c7e9892892fb516cb82868292a70c741c396e927464e14c43969509b20c744a993550ffe2eaa4a9d695008617141c187cd1755136626c8043259113664be98c512fa010c10489532dc25a540728405087202ec05e9385255a4fdcae6803d0c0a181c7c2840308ae13642e085a3149925f61918043041201449d189532dc25a5405e9385080a4b246518a4f05220354120821d043610e47c2810112fa17042d18a4d26fe62843af4a4f949e09040288ca30412) (ReplayFast.packedGroup 6 0xb1a2c6c78f20dd05ae0b5858d280e44d238bc8350e2d427682f86212b710e5e2148396a0a7011c21196a28577359470e8e190576310214cc6d10531405e18482a705b90e563f583948cd72e9c7d890b1216619ac85f4f8f8216631a2b7c5350add3da632184130ccd3d0602184b8933b01a4312922f07661a3c0c2818100563cb45bf899d25de206c46f80d110a25a0436886fd130e0754079804528a13c969898517264a005c00c967c9e1f01ec8f184569dff03fcb15960303665a648f18f8e81f706c407d904c9d6b03d438f95e89c9703dc16d919111e538f602195349be36524ace46538812194a03ac0fd00865654cb1957b0b0601d40ed85e9097212bc36d996708fd01d609f95af00e903f62f385c681f703f407d95949b7b010c0264da98c2648626c0cc212e5d1f0eac8975a82d31f0c0b44d358c4a4052575c02f1e8103c60788aea96db00645b644d18c1e13421a0c80b0681151e3438d3483b307642a343e5882a0f92352c6a5270d285e24e8a169adf20346d440c5818a61da42ac17710a90466021811892a71aec4a943ad83fe010c1d642fb901a0bea5bfc62516fd278e0678e3c80eb01d44f1473198424dba268c60909a10d0639883409a6b0c8cbd6454783d2151a682c2d925b9217e42f8d348ee71dcc3d9471798421c5a681c5b712c132fe3de8cde99074f3452b4be7871a20643b587fc972308048cb4af186461ec23bdc77b2bcd28c695c91e893eb00fc28f931e9023204460049c5947e264e36d86d700a22abc17a810b2ead08d68f68619046a0b0a4acd87f02a924960218b2e8113022441d43ff8a9e153432a83fe90df3f0c06c91068eaf037443793308cfb1d5c33e87b0918710a47df487590ea20a440f8e3890eb368c40d8da690232bb40468b8a8f8f13a4bca41ad94c24152082d52b0b02184cca084e5035a04123b0c0470c4a108c2a046958846188434a474f80165a8a382c42b328a4ae4ac74695ad46002c97746538a6e378230ac04305e901969058925276601922a9d6f92b3e11fc40385528b4725a44bd8704872f0364bb04357a5fe0bfa1aad53b1b790d3ec0c87610b4501369d3804c8577405c648404d809a029c02692ad035e06c40d2819b27ee1824c9198c701e200dc5758ef5014a07a403b812502963e3cb3b813f257e1ec43e38d931cbe64cc1ab8bbb1add048684f90d7059a42ba026c28932660132064c2bb2b4e4382026c355009a0d3c0908241043a09fc14480f10296053418b9053072e5b7c8ab8fe31be2032402784390966358434a90dd2206441451884ff1ac90e5e1a78e4a86ab0d3c8bb432fa0be3ecc023832e869f04840788396857713cc27f910c855f10145f341ef88420aea090c1ef024209fc1468289006e0d3c01080770256413447f8521055e13344ac8f52855f435483f90cd219243447d98c59218a0abc47b8614869f07bc9ca432f9f6643548628c59057718942a041ef806e069404b912a82430a34144834f215e435486b8121213e0b340f781b121a25c7c67941ef806e0a2413f834f0242204486b90af213e0b3483f821d009a021408781ef0256040486682bb09f213d4934932921a10aee65f8af1199a34145c8832f1052616c0fd978a83df0a2486b828d21aa188c27490d70e3e42bc16690cf0f2633c43a787b1132608f44618eb520bd04861a7821d04fe0a2401b81ef057604841a78875057703fc144821d006e51c493182c50c1e184c15d809700e201ccb3b86531ab2433c106823d30f21ec4a3d85c321a107be07f803703dd0d3e13f8289006e0d5407f89c503df58ac04b9157069e07ba4e2c35512b303fc01b895928e20b1426680970575256610e827f051200dc43a81218336025c8ab812127de598a43ac21d04fe0a24078803703ca075c0f08c7286ab09fc144835510234a0c1a1435586aa04942664355851208dc4088cbf199a0d546834811843a13340d88df12d691f1e89983428ea30b5c4e24653a332165c4fb8592872f053401b814b024a31ca1a7c037012e395c1a79158846f427416482d7215901361cb804d051a308460b939f051209fcc26834503a2640c10e8243069e27d4a9a86532b7e4a0cb579713268608e430782370eb64ca42668d5d228a505c6788d032285194ec0480f113ea54d4b5793430ca62044419847f095d12c69648202872f0a3412081d101e200dc0a5814d2b5e454c9ca819b024a3d7c08e81f103be4b248f184391ac212c2026c397009a11466108242809b4a0cb578289320603fc13f828d006e08f402681d1309a305cb1589f5069256fcb0282c5057e498c43a86092e2e59dc2cb82bb099a08342e1941708a23e248bf9189230e45e42168f2522d90e5e01b814b01e2053413f8289062e455c63941ef85760b120f2c34922621f1c5a941dd81e200dca6a40f1810a44dc0ee8f0701e207bc0f2804313ee0e5c02199a503c90e5e7b4828d1e0a3cd477f8eef1e623c3c31383270fb225620f2c1e5072d17de02180a6872f07bc1cb457d820250ea1cbc397036258ea1cbc08503ba03c4783913f226e3da40f7804307260e5c79a8eff1e423bbc782850b0fb60c9c3a88d81163a36144598c8283df0a242be41e5900a57ba0eec1dd0086392c0ee98c7043a37c20eec1dd100a451c389913f1016079428f852503d6164c8c0881303de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ec033869d105e3f94c21820319c612cc8b1900d0472460c491d6391ca51a76b7e875d0d391ea60cf864f07620e642de82011b5e35fc8f391550c0a1834c7397712dfa1a76661915a8c9f16f41ddc2010776067cc28864f1afe479c302860d31ce5dc4b7d8bca8c9f16f41dd98512fd10eee2de994b0776652cbf443bba51e08048f391ee876316f4ca585bd0b72193c6a8869d1a7a05541839315027a0ec409d82010f5a32cc2f383bb1fca47b47ef87a925aa346466643bb827632cc94783bb25aa366a1ddd37f180e35fc7ef43b19b1636346cb8d8f1a2a0ec41dd876f124635344cb8fe52e5a365234ec2010b72193c6a8811d024606c40cf85bd30a21a7491f8db322aa06cc6c490bb157a61247f2885e9b67055c09d8d7f0c0a36cc2f38f0123da30e48254db39966362234ec5b91b661a746d74db38b7a61446a897e91b11193e3278d51863a35426d7c20102960474091819f0352478c6d6c1df07f935460aa81b307551eb6b2993852345137e100869d09bd193e2dc87ad0c9e04fc2a895191a7a1de4c84464f8b7a193a68ccdb31b5a36bc6a8921f1a311eb62dc85bd04021eb4bb7882f1fca47b409d804f23391eb62dc869d827e080498a919d023a048c0cf804f23c635141ff860f3211137e09f854d0aa21de426f464f9b3636242ab8d9c84735edcb2587ad0f625b2c23f420383d2080c3278239268659cc34e8d80a25b5ee4218912ca4a7474cc884a2fb28628ba91fc201249548f602184b299bf0d9c66f44d9827e0834234846d09b207c282cd05919cd42ce361911aa0a30a649298c5aa09f209495890b2835b413c0d69051207133865768cc719c253b466b523782c20cda809d0132cd141565ba81f703ea2b4a827c1ad20aa40e427a904ea45740e43c89034a44f02d455594ed00d64fca05fcac117a212345ed4075817e01d207dc0bf01f5041605f81048ebf02fc3af4549817e152290ec0bf2ca102ee05f80ba9b8b02fc6e24c3d817e30f2591c0bf164532ee05f8cba856702fc1595219817e667a049c0bf0125482605f9792a33b02fc8ce51fd817e57ca639c0bf18e52e2605f8b88a32b02fc8ca41a9817e06a28f8c0bf2f1142e605f90b8a2a302fc8a8417d817e05f203cc0bf00f1351605f8d44867f02fc19f41d9817e07628f6c0bf29e1479e05f998c9cd702fc735469f817e1a7a8efc0bf30011a8e05f86a2a3a702fcc744d7f817e35fa8e8c0bf31653a0e05f8e8285f702fc17d51cd817e5fba8e0c0bf2ed546f605f965ea36b02fcbd94c07817e301a8d7c0bf2a29077e05f81dea35b02fc8f349f3817e27ca34bc0bf0d2d46ae05f9608a34702fcaee519b817e565a8cbc0bf2aa5464e05f9544a32302fc8ef518b817e54e28c3c0bf2479303605f951c8e5b02fc39647a1817e1e82348c0bf0d2100a605f8028902b02fc40a41f1817e07c2604d485099660ba602c0490a8130066788c01181a30146158c08a30b005cb0b5181a3020c6c3d8823d3109460618d97a485a30b3c16890388bb3201c2ec46c58d3a010c3624aaf890601445574a4db00a19842478a4ca2ff005c0108f349e633cc4719457f802e15fa8bcc23b043a086c15e4b0180862c028bbc1f503ee45d60218b20a27702fc10097268aff00842bf5049841a3bea242c493090a2cea79ad8a323593cc671a8d311ad262546764f298b56537271fce3f1b413c861bb99329e0f5bec3ae90389e0b2f94664468580a21a140858c16856f006415b81409e0311a48a74c758e161b0a635cc7518d53bbe0e892549dd304846784d53999233bc6728d5315dd3ac605f97429d23010c9d34d21ab8633c2654c27924cd30e6013825d043d2e8e05f862b1842489cbe586990f4255aa5cdd53b11364bfa0f2c72923ea07940a28777250107963949603255a00f431c96db03c9202e824823310152b5607f904c90271e3c81c480f80862b523f3c043237d1f863f087e719520db465b47e786e60d9469047e197362e141b38ba2857b095c15e46f791ae260c469898f0d621bdc30f87e6872b0e543f0480b84be0974b3147ad9f161eb2402d9a718810e4e01e8b5328e203fc0958609040251d49fb424f871e4d2211bc645049d0046ab58010824308dc090439181664cca0f5c015003a4bda05fc0bf25923ba478082411e523c1c79a861f017e631c1388e910c76202c4098805101e0e440f5992b251209f47988eb11dde00ac1c98f2118721f5c0bf8978872702fc29294f883d70e4c1c88f0503d61332783c0bf1e0e14a4a7c4f07a59202fa774c30729f902fe774913b1e0e188432e80bf19963a423a3c7470f3b1dac3ce51738d36649a89dd13b1e5145c6310943c845302c4114516f80862b9a8b6c68f16fd316e4148c5aa2cf1e44aa74ef396ce3bca08bd2c92a1608ec120851d0a5213a488d98c7206e3f1489290712242045c8898047069a5a0c07b8873031248723afc75f2f3e5f6a23cd1e308f1459680380d9221121ce01688728fb70b6c3ed4117822e44928acc5290eb944fe02391470f1e44fa8abc42b2235045e7e2903721aa41c4890911b222600b4023818b228e03dc08b5147885647a28a1c04708561e3cc64913fa57248323edc7db173144de210911aa26b1574c1c51318f1e429a868c509005a3ad2530c42332a906b60d68a610a1e13dc8de50b383ee) (q (ReplayFast.packedGroup 6 0x1cc4be38f6709ca3bda59fcf631247105474c48f98ba2173c2e598b51dee01bc47e88f9126609242b4952d07be1e147b3863d2aed1fa659886350c4e248c761850508121fa42e885cf11f2213c12488df166758b41f04abd95162a5c55e8a7a96633d6c7b98ebb157b189c28287ac93d751a478484fd18ea18d454f8f372a2e51a4488869d157a46544918ec313d63b0255eced712463aaa54fc7032e6127ae79b85052a2e640448e88e50ea5248e31387ad0a0a3c7a34ed4690d3a13f4a8b8f371d7a2a0c7ae80331efa14142a98a9e922351a434e84fd2a2e3cdc4918eb3006224447ae85111efa154e2e785cb0aa5244679b951709fa1a74a348eb31246187c4888f0893c317342e598da9247248c2e785cb13d6278475e8ec90c521c246b395a92efa3abc3c2806f1d8623f4499856c954756a475749e193d6278454fd4411f0127ae28885091ec527864f086270f592786a208f6692472a2c5418a970c4e244628887ac906f17342e58e9d12223a923f4c06f316a3aba34ec69d15311f1e2e685cb1546142cc16469d8d3613f46b38f370c6a1b047958f1f0e161e3cc88869d08563a4a3d6d8df11ee5a2a3d4c627118e4af447085fd24691d4eb3f8e8c8d3b17442e58ddf094237f2327d8fd1ec113f6a8b8f370086042c75984fd1e3d177e20588c70b434264a9644fd85023bc454c85cf0b9651a478486270066141427e8f1122e63cac2a9c41f2dc6231a27ed3812d151396a96875300dd137e48e98d8877700cc93543418ba2173c024840d07c10c06403834106010ec6949940f041a20bcc5f91bd30850eae3f78da70b9a367c2e78d9d0b9636843fa81cd038e015c106813f176659846cd837d8c02332211ccb7119dd083e812917d09f906be0b88201027e461c85c84710aa5015e10783ab06f608044668057262a34f40aa928f02760c1cb6f87e9229608e42dc87ad0f5241620cecaa12e9e58fa02bc20f0756049410081b30bde11ccc5f88cd06fa4b2402b82412df65ad45dd90c280af083c10083ab036617bc09292c908e662fc0ce81af00ae09c40219713127605fc21c8ccf03be3d7c03396fb2d6a402483d90e88757083c02180572e2624ec100821b09be049408e804d0776139400e85a105220eac92597b9043a61fc021821b2e2624ec61c94c9047a0ec22d0c14b243a0a42272c20f00ae086c26f83bb269a067c10e812530fe08047af912b03be090421c44df84024b6497b43bb841e086c10e8057119a010cb89893b0402049408e804d30fe11cca1583bb25065abc0ab924b225606f409d87ad23d6179c15f8d4117562a7cb588618877720dc9cd823b0bce4ad41d8c85f065d0cfe0fd919e84731fb43ae420f808608e4107833f0246047409280572e2624ec10093f732464b24466860908720b0c981823b063a0ec40cf8079130a0d4419743b184724fdc021820f01e20cfca158057024a4b24c919303060e047430484e5087223341cf8201256a2cfc4e983f120b10cfe10782390246047410081b3033a17bca4081f10ffe29dc9fb88cd0c0e182419f9586841f08e40928057027604fc9fb99232592083a1cfd2ad04710cf63ff96868473010c02b971312761014100817f318a631c2a388cd262a4f2c69e813b027262b430790471b6258943e3833d2da2177a107c6053159080e419871082d7371c6c48dd5165e30d405a881f06d64e4a02bc2010406015c0b5820f1a7a4a3c6af86051afd083e092985082d7015c100816b041e34f494791e6841f080cc5f997302d6617c02b864d0d1218acc9e82010bde1ffc0218d61316211a47eb880129020494961929313a6479c5dd816f20b105ae8f7816b0402080c2f787ff00863584c58805708d23f5cc5f9481013e452c092985f198637546c48feb1b9a5bec6e485a113d5027e10096df012e027c0ef819b25ed05ae02b820102d652740aa9283311a35fa0b5d85f040662c410080431ac2015c23885ef0ffe62fca40816b041e452c0a595ff1251083e10080431d623bd4b4d81e1027e052c96295870c1e35fa0b5c203024600e48a540578402010c1018d610bde200c02b9315270a452c09d847f2dbe00e4b6940578406538410080431ac217bc40187ff317e65cca408125023a048cc28875d23c611fc0b5966713a656941078157227608ec02b420fa9c205acb33812530a2048cc5f813d02963b445dd820f16ee4162107d93d24be37220b5c123023a478c23f8125040257440b580c51da207c2101c5bd0b72137c2de83bb073e0c8c6e5839f30860e9c7f2882f041e193c10085bd0b721eb41d8839902fe010c0aa96af02ae048c0d881b330a204ec1018ce31da247b4259806704721a7427689e08d3b45ec8b0892320150e7e107864f076216e42de85990086617c1cc96fd19860e7c2ac8df31666336c6f681fb06ce32fa1cfccf11bf22cdc701836703f6207c1cf93d5139d083e1d883990b7216f42cc80431bd637845988de303f61ef434e8de930be083cb7e8cdf19b11a761d885bd00862cc40fd8deb1fca0e9c6ad8d2529de3362327c69d02aa0c8c32747a9a5924b52327c69d0c9e08042de85b90f5a0ec4021875d32964b547db8deb1bc22cc4be78cd88d3b193c1d883990b7a010c09181b1036661443d4869d064665c234ec3b1073216f4100817f00865abc0ab91552256) (ReplayFast.packedGroup 6 0x154a1ebc04322a50f361eb8f3700de2a242708a81079a2a443eb87c7152e16bc3f48a9a8b5f1f5c3e38a970b96143c2da894312ea562c54685af05b6631c13e8a3c8b5f143c3608a830fae172c2da894312ea562c54680810d4e25144c881890062188c4e1811b0bfe2a3c4e08ca904e256c451e43cd87ae3cdc0378a8914f6188c2d78a97006614141e688e5126614142e785cb0ad6108454a45af89c22a042e885cf0b963c9428b8a830d1a111447e884f126625bcca58405195228f42778a9b0a1215aa277c1012cf113862708a970b5e2a4453d84ef0a4a2a6ca34840531e113be2708a9714f613bcc808919125e173c2e5994b080a15aa272ce1717d6384a270c03331ed0f5e79b83d709ca00ccc7b84e11e35177e2e885cd1b9a382420484691ee1138679b83d709c213940198623079a23944a199071266240479b83d709c2139447c87d90066188c1e688e51286641c3d68f110b9a172c2c085531c2a38a423485e90b7a12845eb8e2b1222198c2ef8f7292230f643fd87f50b9a1fbc9ac86fd075625fca5a898f1c5a4acc67548f98066188c1e688e51286641c49985cd11f224042c08e2e9203173c2e58f991d4a10842b548f98c461eb478848ef8a3e6142463c78f085615a23bed4a71002314a39ac4692a311cae2e885cf1c261364702464f8a02385a285c5d10b961cd42658e4089cb1394a348f088a0317342e785cb1c42132c71444e189ca3cdc274850109c2642c6b898511ec9138627483d709ca3cdc285864f118e552408088ef1eba3c643be84e10e56503a477c4e90ba21a34222884f12de59e46548f4a918f13a432788c70a12652c76b48c7b2963d8a327c4e90a0a14447708101118e00cc1e186230ba223bc2f3864f1f4a3df42c0913d2355193e27487d90c9d23be27485d10b9a172c7148d371efa111448088652ace549a463c2790c9f59e47a7450b8a16193c019850531ee3e42285c4e93295140679b84e50a02142c274991f30a23d8a1ebc06f07ae3e72360c06b0ba21734c6b89e087af01bc1eb8ea88887173c2e584130f1e5baca9643d780de13943608f6b08860f5c7bc88918ba2173c2e5841531e9110e0378f370a12140477395491f410f5e03786c11ed62a747c18ea900d601bc3608f6b09ca3cdc2e885cd112210ac7d1862d088623f448e894332023e5c1eb88c71dcd224631d806f0b9e172c4488f9707ae3b9c2b589311282231e4f08fa10a2e0f421ebc51f07ad224603798f124223b9a360c4e500de3cdc31380331f3a141433187ad1f463e0c3608f7909fa3aa47cb84211c9d1b0679b85050b9e172c20495e5118d13f62e885cd0c9a11a475483fb0842376c2658dd689cb01bc27288911ed600cc27e8f791f3a10140378f370a0a231c46f90190d812246202806f1e6e10b42198f791f463e74a9686430c3e1e3c80c88908fd3147c96447318ba2173c3f488f111de1cc47bb48ef8b9e172c3c7952d0ad264947b847e98b9e172c48e8933320215a43c78f948ea713a4964469d8b9e172c2b544e589ca101479b85d10b9e1d4c3f48f0908663ddc7cd8ea700920f8447888ef123a24cc47d84451f0223e434e84e909de1404c3f8f9526263e7a34ec43332021a747ca48f99f36173c2e594470ad51fa621684311ecd1d4e2728753085a3c223bec4691a6e5ff478c47539e6e139478f878f080a173c2e587531eb61df42b4892d122e640434e8f708efb3cdc27785011ee260947ba47539e3e1e3c20285cf0b9663aa362c5a124d5139627284051e6e189c22485d10b9a172c36285110a0a642c7708f7d0b02594c7048beb1c511b1634e84e48d830d04754469d8b9e172c2a9849b321e5c5471045538ba217342e78e071c12132c70244fd89ca101479b8627089200cc03785d10b9a10c434e88c70aa623947d18f811286641c23484fd1f3d1a7679b85d10b9a1414c858f7d0b0211a470445539e6e189c224803300de17442e688c70aa623947ce8f7d1286641c2348f9909fb160470444e5880a3cdc0198e4f00de3e5c93588df203207647b884311f2a198c7c841d986823a82037d5171d663cdc27e81d900de1394a8b869d0d8a1a6c3a986350d811d4e2e885cb093a129c70546c59e6e01bc272862703b210142248f108d3b2a2c313840508922a0c34d803332fe2a4c53d86638a0a154a037ca990c66076420284fd1e6e17442e5981d085a10cc037869d0d363f64385849d301e3cac78f991112f901be219842d0c6610142e785cb0cc63dcc7bb878f0ea615a4496884f00de1b1477c475389d214249828ed88cc717442e786632a5a1cc61f080491d4d198e47888ef203224cc47d896300de3c7c79586430c3e18cc2e785cb0f1e15a433184e90a121bac98295a91d9d1a762e785cb1f023dbc7be878f2a5a23c4499856909d214249828eda89cb076420284fd0ba2173c54b863509ca10c474c8f5b00920f8447788fb152e1c24ad492391dee01bc7ae44e59ec62a5c0ec84fd1e6e3d9c3c799a103b2172c27282f50f6238ca272c4fd1a55076634e946909fa545c79b8abd0c6a0764784862732161eb476184e51d921c243a988df109e01bc55144e58b9e172c3c7841f0ad2578c5ac41d989fa3cdca8b94690d3a2af431a891118ea27ac54f91b516621fa476b8f63167e23e427484ef1ec2466c90281d90efa))) (q (ReplayFast.packedGroup 6 0x1e04390869f0b921c8603791f50e522a64b0285510d8a1a9cb6a92c08d4f17342e785cb299a193c234849b0d4d1b1603785d10b9a173c2e585270a42533444d8e6d1c8e126c6f64569ac0a58ac7f2875c8aa301bc01883c3153215a420285508d4f52b4736464f8ba217342e7889b1c8d1546037960523ea193c29081498292005c03d8e5d2c55052639491f525821e040a486a708d21542353c4af0d3f115c239869e8c9f17442e694cd08f638242ffc469295915a6202872923ea149cc9092f1174e226c78044cb801663ca24fceb3006200cc20586c4888302640aa40319e1200c4202946887eb1ffc604420789ee6362018ceb307ea17fc76b84410e42081c26585690d4e127c24e864f1ec605fc01885cd0b9638a471885bb1c6a24ec70b8f6b09e21acc7b087310b023d72327c3f5040e110435383e90e4215a475985ff09963b5c2e58f652cca3d8c2a685030c9d1a9e2e485699d6617fc39083f50882081c26585d10b9a2fac0dc8e0889973b5c2e885cd09962fac5e88e0903123d942db8e05022a1a9a265c5d10b9a172c2b48e4d17c206247b285c71ec6132cc788f608ad301bc39b83d90fea17340e381d30fde172c24f83e91eb62d0c7148bd90312061c7b285c71c6a13a426587e302ca225a103c4410e4237ec2e885cf0936381a0dcc5b902e2081c0dc44418bfe0fd476b8eb30ad211047b28189177d1e86318951e888315a42ff83f508821d4c6e48ed7177e045466a47538b9a16dc6e645698b96015c6e744dd88e247021fac7210bfe01bc2e885cd0b9e172c31b85690ea616643d087f909ba37d46ee8def28ae05c48d38f8d03720fd4bcc44dd8b325994037842d09b91fe62b496650ba217342e78207037205c43fc842d09364d34a6f8e468ff301bc31b85cd0b9e37b41e896c9208a485a3d0c5690b32599403785cd0b9e2a743d082070372495c0b8849b1bda5b242a647a18ad22a742cc966500de137631b8dfb0a9a137473747538bfe1c842b4806f0c6e3c8c2919931322e10b400b87a10ea61d646fd849b0b7211523accdc51bee509a3a9c06f0ba217342e787f90eb2509c3928dc52b42567c3a947f98ba217342e78df70ff21d4c2df47f980de05c4c7386828f4354340374731b1be223ca93456980de3acc398842d08664b24274851d0ad23a3c74d8ea131da16ca2b4c56902ca3dcc26fd8f11ee105960b2889111e2137c7c8456980de18dc2e685cf0b963b8476c8ee51dbe0594ad988f10e3624cc4d185688efb140c44847538936391a398c06f0c6e17342e7993107a20f54b6484e900321cc43a98e8f1dbe3b843be8ed50e5257c416194cd113637b23bec5d10b9a03e47638e5112363b6447d8a9d31be3b6a3a9c1891f3263c47c9473180de64c431b85d10b9a173c2e58bc117922f145e3877d07ea2a74b8647218bfe2a5c53d8a9b00de63c4a868a808d83149c2f4805724111a9e2e88ce48d33059474c45ff9e1223fc03745b3aa5a059475345af8bea1fe449644c98e4203e4264457d883e18841e54517883e1884c8298d88a23188420f95e50795110e20583cd8b4258ca071c6990f4101be1e68eb301c61d4c07192c91e3e038c2be85170b6617fc0718a990b5e3cdc288892f131a1e3c215893312d24834221806f1eea3de4775961b04761f047a245ff9e6e038c2be85170b66110c74d80e30afa145c54c806f1e6e2a747528e9d31aa3aa22d9ca9901c64c8c0378f371f463e6c7cf98d51f022a747bb88911d4d15f66de80e315324c8c0378f370afa16cc7d18ee51f363e5472596831ea916ce0718a991e6e17342e785b31f221c74ad985af1ee516ce0718a9926463cdc21587310b5f10b403e457d9d423cdcc80891713163cdc6de80e300de3aa474788f32d063a5a288c5cf0b96231a0b2c5d10b9e0592071cf3701c61444920851101c6642c79b45118b5e010c07185b3005e15f402680e30b6616bc0178f370a2217fc0378f370d823e62288c06f1e6e3b8c2888ee68b67010c07183cd00de3cdc2e685cb1d723dac7b287d731aa3d7403b86a7127a16ca353c3cd1d723cdc0378f6b01c63d94c6a8f5d00ee1f5c02185cd0b961a9c2d9c5b302fe00e405146a7879a3ae402189451322013479b9019153201bc7b580e31eca63547ae87d70b5e174476b86a71eb611a42998e448d4f17442e7804924fe0f9c7b385fd13860b641208f428b5f3a640718f373216038c752806f1e6e16bc01a85111d5116be02186a70b5d1b062888f9c8d4f013474745af879a3a32288c6270a2115f679b8627079a01bc7658ec50a2336e4c8340e381c63c22272ce8f1db6000c1a040e38b5e2a6479b84e51d4600bc0718ee10a2215f47278f591f22237c2c0901924b20d042348f728afb101420684231ee61a9c7cd40e39d4600bc0378f9d15323cdc47c8405081a108c7b98f9b0c9a15f47c884f90b6a3df44fb846901c61b0247ccf371c9e15f47c848f7805e00d474747c7880a10842048ea71d3611a432686c197de46ba353c4691a022fbc25785e903bd139679b8e930a0a1392331c5d10b9e172c204856b125a24cc80c88e5166514460378f371f3a3b847be80350a2216d22d7c3cd0b5e3ae22ffc51109cb173c2e584e48b6b638c47b89a48b5f0f3476183cd1e6e173c2e585051d1a1396b3f84212bc913862e785cb09ca) (q (ReplayFast.packedGroup 6 0x3f4a4083ab0292173c23d8e23037211245ea434b839a06bc07e8a990ba2173c24d8e050aa616e47034207839a06bc07e8a99006201bc2e88207079a1a6c1a5846d1f323e7c20f84431eea11a48a795cb18a6375a236c0fd00de2a640d7869b06964d340e68eb30b9a173c0c48bd317ae0fd45ea43cd839a3acc01880330b9a172c7d08f9d1f460f3449f857c840f07340d78a99006217342e591731f423e741e685b1127a250c48b88e5040e23747cb840909fa3de20e6c031039a11b424fc50d1f3111b60e681491dc1102e01886211d6600cc20585a1079107360a4839f006106be0a48031039a3c7c0d7839f8a0e13fc77141af9d6607340d798df109e237c78f8149006200cc1e38421106e3a3a0d7cf1f039a05240188eb30b9a172c7bf8edb035e06242d8894311ca23742108836839b3c7c07e81cd0b6e16640a480311d660e7cc6f884f11be583c23685071da511b6759803101fa2a64019806f0e6e1fec3fa85d10b6a381470e930d094238621cfc0fd039a16dc0a481b9153216640188eb300de1cdc1ec87f50ba2071c0e987ef1db606bc5e98e051c3a061c24d84a30fc6372459e89b3084229120e6c1cd073e03f454c803107b21fec2e885cd038e074c3f78e151c12128424d84a30ea638ac5a0841f08424cf21cfc1cd1d6600c4019806f1efa16d43d68f9d0c422e8c7cd41cd81fa3acc018803300de17340e681af0e6209c41cf8bd6835f052401881af1db507360bf84e90b8903f6c8785d10b96382c2e78e21093e11b42cc81cd153201bc39b87f50fde13742a4846f01fa4ecc44d8d691a6238d41b087e31352231491b82a719d903f628c85830a8603f440a454988da0734037854d0a32171a26ec5cb0ba2382c2368a990b021542265c0431589127e2e581cd17b111b60e68eb30b962f6423681891e4511b60a48ed288933acc1ec87fb0312061c7ba849f26b10f360a48eb31dce06247d041cd829217342e581cd16a238a20e6c5cd0b9638a403781cd153216ec8e997b6839b172454c990f02e237ec0e684dd1e1907360e680310b96373c0f0c4091e3d07360e6991d0b9617342e78e6d00de16fc28c9518839b172454c849d080a16640bf80311d6601bc39b87fb0fea173c2e581cd1c4238c471a83e903c23e0c9868621089107867598031006617442e7862524d61acc22488df1a4e132c7b741cd8b76172454c849d080a16640bf81491d6600c401985d10b9e172c2348581039a189493580ef11be09c480c8d2700160f8476c98dd1ee107360a48031078601bc39b83d90ff61fd43f785cb1dce3de4a0e83cd1cca39a437a92730fbd06be2838f7c829311b42e58549029216149b88d6903c2385c087806f0e6e1fd40e681c70fde38d42a5806f035e1c9c0f092c1020211b42e885cb1c1615240b885688b0b01bc0d7872703c24b04080846d0ba2172c70585490b0a171c2b4d1c10246478a0d7c10f029211b42a485cb03c2385c2b485d11c1637ec54c95a10b8e1f240d74569a766172c6b4806f0e6e1fd40e681c70fde397c71a854b8ad22f620f0c54908da052403785cf0b96149c290858f0b22201c0f094851c4115262e685cb1c5211b62e885cd08da38242368057029201bc3fa85d1039a071c3f7854917a23814708860119c915262938521331e340a236c14900de15242a585270a4211b22a5c5491532126c0a4805700de152c3ae83b18eea0ec22a5c10f00de1cdc3fa81cd038e1fbc2e795611c26593c71393b330b25bd22a4ca99041a01bca7d847b2a324a4c23888010d8217ba236c58f07ea1ffc2a441498a9611b40a485df00dd17fe02b925c8bbf62fc3ae454b8ba2172c7058a9908d200c41e1806f0bbe53ec22585cb1bf601bca078d1b0c563c742a545df95321546234854daa3237ea2a5cba71b9d11b60a48a9900de17342e5852108da15442dc85df08d2152c2a6880703c2164c71445df95320524037852108da15442e485b98ba217342dc84691c120fd6629880107e916e62a597d50a99154654c83d90ff617442e78dfb2902381c711847b1b3a126ca668dcb0a921ffc41796671c4a593c2668a248a93340c23d446d8b9e172c2368a990ba217342a484a11066314c704454980de148454c85d10b961cd4705446d9c422a642e885cf0942381a1a5c6310e161af20a4ca9900de149cc90834b08d611a4236849b094215243d081488a9301bc54c85e7232e15247b9849f25e23e6a2a4c0311532179c037872b09da177c7b88587093e30f47ca414980de2a641a5846b08da179c8cb99210a4e0524978855088db173c2e58e2115320d2c234806f324254621a5c10f029201bc293992106965464236434b953211b4c9d8bef0b9217a42f3834b328244f42a4434b80de2fbc06a993b06961cdc3fa85d1039a071c3f785b91c0a2f446b18e110ad30d84b7a45519d6600c40198f971e7e3e747d184c909da4cec2be446d8ba2173c7034149953201bc2e785cb23ea1ca4b0285510d8a0524c908eff002e11b42b48469093652b4710456988ae181cbb4446d80de64842e885cf08da226c6ec446d80de64842e685cf0b9611b423494ad1bda37bc2c485e92ced052654c806f23ea58142a885cd0b9e15a40a494cd0c9e17fc6f6414980de47d4b0286c5029115a60378a9923ea58142a886c50ad2005c39486a72582) (ReplayFast.packedGroup 6 0x11b62748e6b25a90fce42f83f28887545c61083232291028e82190270a06438204fc051013e10b423d82f5086208ec02893a7014e0a24c268039014601cc1a4832f276a133204fc09f00a24f4c236849d0072087c302844288f70554236c05100991126ab98710888734f42014421abae3872209d5812282156c2b38e2488170e042ec9686881308bc8af437f86fe133485743ff831240b21f3caf716960c3c24443e1a40261ca1efc46f07f5093ea1b9305037d000e001824e87b3000c5f343d7800626721e0c00307810f3600192ea8757000ca06439f800653a21a5c00324450d0600188bc8567000cb994249800653ca0eac00303a9081e001884683c3000c44341d980061ff20e9c00313750736001895e838f000c4ad41b989023bba0d8d05d17750506b918140835f5bdc81841a794ba44ea0d2c1a70565066e09e913a82cb190c831414980862b6a082d2a50396272a07ec0fd1bfe2f242d68de481fb5e145e18dea81f70ffc1fe407589da4332037cce3130a6182018c6b91b01001618c878280073c7c2e785cb000a000c01a8507006201bc03a8ea7084208ec2b58eed126a011caaa4075848201bebee8004806300140018507006a173c2e5851080070014001803100de01d47ad863700762124c8a84050a3a137a03acf09000a00c403786370076038c07e840531e261c45404005800600c40378075000a2a6c76b8ed90c6e038e216884880eb00c403780750e4e3b4c29092c101c6083407d8031006e01bc29081010bfe009a07dc07100e6461a071c03100de148408080fb01c606948eb40fb806201bc08094fb006e000c03891e3004e142c02784ff07ae3dd2071c031008600dc07180730336028a071c06f0a421c9c8c392c080eb001476f88f71d1e10842e785cb09da15ac2e685cf125a24cc48b88e5098217e41e540059b7a00c2001c5cf000a038c0a480031f223a84b858f948007038c07d83db174e16cc80c88df029200c4037800314f62a4c54a810513722a6c27f8101209a2a42001c06f0e4e038c07d83db174e05240b281b1035e166475b8075020a06e40018f9c80eb05940d881af01c603ec1ed843902923b943108074835f052447b80e301f60f6c5d385b32032237c0d7862107960e7c24f8ee0835f038c0d741b1829223dc07180fb07b62e9c2d9901911be01bc2748519079618840d7cf9b1dca3a9c3be8f9e82cb01bc393852125820f6c519875c820b05242e885cf0b961024283856b0b5e198a071c0fb07b601bc08281650e4e06bc5448c21086e038a0d7c06f02ca1c9c0d781b11842038eab68f8b0c56622c07186188363041479941af820a3ccc79d944082cb001478d41058cba03ec0d8810509d205947b188911d31059627481b102ca001431281af078a237c80c81d90a02126c2a941b182ca03ec54b81c7152904160a481b102ca001400181cd1d423a8c08284ff09c107360b281c78c4a55741a041b182ca19740d7410580623a8475281051d3901d60b2803100de041427281b100e906e60188f99020a3df20d7c031010a0f643fd85d1038e074c3f785cb1b9e371c25084a31ba22cbc9db86fc82cb03ec0f08b3e800717442e7862531c6000c42783e111be33f20a4c0fb1e1103f60378637109200c207dc06f0c6e001401891d909d214741d58f90800b00c403784bb01f60014a9086371f3223fc4248ee1080a13dc0b28ea2800b03ec0028f6281f70014018806f035e13a427584f101fa06e4264814911fe03ec7b241af800a173c2e581af123224bc0e689230ad507360d78919049200c40378637039a4c8c42484050b6507364488a9483732464124800500de23fc4918698835f001403785d10b9a173cc6c84c3098200342fe83e711e224cc34e8405082a104c0d780991d3106be0188ed715364c8c77240fd806201bcb148ed6800b17442e685cf01fa13b420481af0986130400281b8835f17442e78919123a092447283df07c217d4b1640fd806201bc07e84fb09e629ec77080fb1f310526018806f151e2b5454840fd81fa237c80c820681fb17342e783cd0986130400285f9079610347514031806205241a581cd01fa06bc77084fb31b20f3648c8249040f0d0475141af81fa0d2c0e68eb3006200cc2e885cd0b9e13b420481af098613040dcc00d0bf218441f041af80620d2c0e6840901fa13b475980330ba2173c48c891d04922394ae283de81fb0d2c0e6806f153206bc0dc80fd0bd2081c0a480311dbe3e4428383ab91223a821a5ca99035e06e407e85e90bce052401883c308d22fbcc9d81df235a44b48e641cd80de2a640d781b901fa17a410381491d6600c40198ed91ee607347b885070a2e3dda103c581328232ea0e6c03102923b6428381cd153203f4037862b040e126cc7885531ee1081e07e81b90b9a081c3a98de2840f03f40dc81af00de173c2db85810eb237820e6c1af153206e407e85e90062107c3e341b9829200c40dc8ee1039a108474741cd839a0d2c48641cd829206e477081cd035e2a6401883ab1dca45cc7738625040e198c76c4207835e2a642348206875700c40a481b91dc20d2c0e681af01fa2a642e885cf083e102c6e48ed907ea11a46ec41b981fa2a6410384a1094606e2103c1cd029200c41e185d11c0a154c29641b9869603f40d78a99096611a4a70834b040e)))) (q (q (ReplayFast.packedGroup 6 0x98c1d08b9d03ae2efc178821317b207f4526997917b5084e10983a1173a075c17883152cae0dfa1d0c3a108c2075c0218ac1177e0bc4151830d143a2f621d0c1d700862b04178876b177e2f6c1bf866109262ecc151830d2d822f620ebc1d706430bc43c283be85e312cc01840ab80862b02018c03117b612845ee8043158202acae1988505e22ecc1108b810da202ccc448a4681572f7405595c3176502ae5ce84c317ba00c45ed87ed021e127a018c031330a6264018c4a100a22b045ee8bb309162f440558031060e5a7c26f8bbe806300c42458bd10db6539c5ee403189422ecc4158051158202ac1908bbf2976255446d8bdd17be0e840188b74864302ac2458bd10db62ecc02884a117ba1a0450b849d0d56042c5ba8bdf2c4e55bc1b583212b7e4b345eb88070b32516424b87b08157122c5e886db17662f744168491015633ec5df40ab89422f742ad80ab17a912462458bd11766014456084a117ba0c1c91688d912a2137c5df84910ab613245ea44df8db61274c1f448b97662f74245857b173a130e1848b8c8917014456084a1091611745d9882b0bb62f7491682e11452236448484df177e12bc20a98b70985137e5ee84b330fa4f342a344b386462f72250cbdd027a2f621eec0511582120425083dd17a102fe5608bdb10522f4405f8a2888c34ed45d9413db17e20bc1919729176602ac09e97130836295c6108bbf100e2bc48c99931174d04f609e8bde87e30c8cc2180430966185c3f68687306a4c0c47f87c5087104f6b94988907e25ca45d98bdb10520e9c5ce832301562f543b78043158207ec1c698bf0b3220bc8fb88d111a6263c09e81c70fc61b44367873717022f4457887af019619fc3b88f7a827b010c5609729176607ec5ed882923ee235c4c188d912120fc41919843090262fc2cc89e513ce1fcc3dc87bf0f7a1eec37e86f71752197491396c717a204f4065938e87e32f6c0218ac12e522ecc0fd9843090262fc2cc8b7517be1acc230836b0fe660821dfc3bf17ba4ed418e820b24962f543b48bdb1042137c0218ac103fa12542ae83f116ea2f7c5c694d3271216741bb880110062e745d4944b0f7e000c5c043f1a76a0fc45ef44dfa76a2f7418e820b24962f545ed80431582254425183af17b1128e2ae987288c31acc4764395903611844cd83950f3626c43fb97f488c3206c4c089af1cc50fc65ed86b304e242ca1dfd3cb17b1098e1318bbe86ff2efc1bf826384c60efc5ec437f977e2f6c0218ac1063a0ebc5ec81fd1499098e105830700862b0441185672976253c4c1965717b61984a6d8b81171a0c2c4208b9c84b30c1c05582f317b902ae1cc81d7177e010c560813f0eea6344055882d0f5e56fc393866d2a6619dc36b921b24962054266820d23322f64a0b849126c1075e5d981d717ba1dd4055832330f9075e5d982f3104a1e140218ac103f60e8c46c890904b20f6c1f481d717a258fc5ed4259904a010c56081fb074623644a882a317b204fca07876504c6158c5e9930704b22f6ca0b926c84b3546412c89f5184210e2131c043158207ec41283a311aa266c1518bd90f0a2ac43cf82e117b6197424081d708750966b898bd9027e05540a89385251e0c1c1058bb304c626fc12c805e84c7010c560813f0902122c37f8bd084b35c4c09f859927d6505a0ebcbdd104a010c56081fb07462364484886d12a20a8c5ec839907b60fc41f48bd10946506cba493b908c24b7c0428563170210fc2cc8bd303ae4a3c627941683af049c08f8f4d14ee137c0eb814d0106098c12c837e89bf04fc90e93428547010c09f820d0546106cb898bbf1ac20544aa484dd984247ba261d3b917010bce1878b8c854752745ed882500862b041838aa111aa235c4cd898305462fac5df8493300619843fb879b17be1d0c5c642a380862b045ed830715422364484820d027e2f44b1f95df11920f6c5df94092a3227d40a840ab80862b045ed8a3307b602ac106984305e612045c0813d0da202cc5e882a308c902ae055895511b6010c560839910520c06c44985a815704fc0218ac114660f6c5ec80ab17a24adc5df84950eea2aa4261926c815712540fd8829016a1b3cb1f80ab2cd6242c46d985b0fba2f7a179ca3307b6010c5608bdb041a05f45e8963f0547492c48583071a1105f6c5f882f041a6344519813f0dce46540a8413db08612045ed8043158207ec5c086d106460e9c5ce8b8d061204f449c865d329d04f641797b9177e610c2408bdb00862b0455088d911ae21b44c1813d1702251c29d842b064642ea09ec04315822f6c55088d5117220bc5ea86e7019604f440a953d173a04dc179413d819608340be8b9d063604f4180417d81961b9c0218ac11542235445c8927105e5ee4c5f8bd529720884151817d08fe161cad2417d8f6e2efcc5f8599105e08345ea8043158207ec1cc83db274a155c5e98d0317be62240be93db04ae1acc5ba44c9827e4adc5df877508362f6455489bf098715845e993c3282d128e22e80cf017e122c2438bd92e262efa24fc39931122f7c0218ac11542235c4c188d5116a20a45c6849f177e124c4648bd109461974c8d94db16ea2e049a082572d09128e0218ac1171a2a8446a88b50732622424f8bbf15e223fc8f7449f8d0e2bc439b82e2891314a45cf447b97c6404471285551c65) (q (ReplayFast.packedGroup 6 0x40b439b81e5216e1e4c16c8cf1306a51a20f2d0dd000e40b4881850905aa3eea003c2fb0c7600f499282fb05fa0794833800722120aac8858fbb220613a428f85252202441438e961b1316263480c896506fe43b41c98f47220d0e4e215920c85fb0aac88591030f261e3c85b8241220d079617d863b0556442c0039109220608ec85b8793047a1ec49fb8cf1059a0b5c85190cb23f60a248438ffd05fa13a428f852503c90bf607f803d2c5659e4c2f839285f70aac8858fbb22064374ca682d5acfe0004474910710b62bac90142ab9f76001c884910305aa441c11e9067008e0aac0f790dc85570b54883823d20ce090485b91030912026429490a3080a10bc15542d585aa23fc86e42d5a2060f0c00084e909da08cc88042ab846643b4173888083cb44044259104800f0b547c291030556090485b8fbb047a419cae790cb03ca442c16b87930c6a001c851960719e219ccc429283197251c2003c793000d0b56ae790cb03ca442c1558241216e0b5c88187930d0e33c2003c2e7062222fc46088ad10b2001cac742aba206079488591070f1e573c86582ab0ea242da155c63527ee545c7fe8f3b03ca442c11d90671f76191401594690a85079688192ad1e76026486e81e5220e000474a84ed22010796a8b92ad1e760264b0095cf219618d401e8241047a46a485b81e520ce0bf485182e7059232aa129ce1f2a6d08d628f8f5684671c9cc47422591d2216c57540019f76437432e85511372237c4288001205a00f415590a301fe089485b957520ce0b5488592ad0c721ca48fa960504e2202c17d8d3b046605041928235210e019c345825285ab26e4aba906711c225944728933084618848b38791220643b42b79374844b03fc86e802f0476419c322822505ca47cc2a1910a855743747dd82ab216e26e4211802f0476555c83342ab800240b486e8fbb1372237c48b84230aa21884017957520ce0aac66c8547221614848819101164e53fc876853526e90aae86e89b92aea086446f8851084600bc1d98f13059a0b2488590cb255a573c27e95f904e244248438ffd0d2a4ffc29c88992d02021c06b80d105320aac0b0883b115201140ea40019f76437400090a30aa603d485b82cb1d99000608790dd1f7626e4474885b10f2108c2a88621005e158485b9575263a018483390ed001a00049ba8d05108a0b5488590cb0e5257e41ff84f3311e441428c8df08ac343744dc88e910b6108c11d98e120cd154e86e8fbb0cba47242a945578c820aca2a9c23b299e419a2a8c65d0879152eafc90ca8a8f1e443d445438e6e4374881994d0afa1e3ca684225844a26e224fc62f050b193424f41198a8e3084c58814d0296010c2a18307175e4ed419183170a960a1409281232dfa1d74ae790d719c6395c08c92b4850b1aacc30854d006e1754cdd828707060a149554037806e31ca2a6cb39157e2cd45768b1f166e1d0c974454b98421526cd891c88a8f150c3618ca312a648422a1c04305ea042c9dd453f984210ea29ec629093d14ee1d689bd177114b689291290f1e446a28bc043009a0552288c09f087110a6015861d08521d22285d095080a540463c4501896a350227fcf5126e913f613e92ac87eb16dc1fa43ff87fe3ff2279d02d05b20b2c8859781214513963068607093d138611696a728a65124972880d04ae0a848a893aa89bf209440f8e88899333bc6648d2318dd130e316996c8097012c20a88f523d103ee23880fa82130424b8744a9857e35d416144a59c72125471a421190661c3a074cc0d235a10e204ad713012a24ea060d3b30a86485204ac4c300a24d4c25482111002200c21d843d17d218cc7a4983b0182183436180e9272200ec04a840310fe1292261cc21094112ce1f290cc8943010c49d449f98421a2224bc03d02a9122eb57934288c3118424586dd105a4c5c19187b1232e4754248c1db32dd122e41693170c1a0c8c6c04461864620b498b86dd08c235dc3d84461a38e20b431a92528253078c094441783fa1d5a1eec36d144d0efeaa595988743170cc268d5c86ff10548ee4357aafe49fa190c6050c1a4232179d455330d0bc69eb92291ed10a8e0ac925484c7247c201865506ad096686990cd213e1c8c8674213a8d22e9a0ebc05102161a04449415380a2042c05fcc2103a102ae1908bb305e202ac5ea8769017e2f641d6855d171a054c5ef40bf85e20c845d9882503ae02ac5ea876900862b040fd83a311aa266c05f9713177e157c3cf8927041a084c20b93a50a7e2e7409695fa84270bc40558bd506422ecc05f9713177e157c0eb8043158207ec1098b9d062e3f3a109c2f101562f54b898bbf0abe04dc1ee8a3e817f075c1908bb305e220940218ac103f60e8c469898f11aa266c45c88b501562f543b48bdb15662efc4668b9d2972084c2ac8bd317be2e34c44874314be0aa412c80bf093662c42cc85b7139e2f5a12cc04710e60b8a109c0ab17aa075c178882500862b040fd83a311aa22e49b294b913362f6c5598bbf11ae260c46c8909124e1da4745879f274a14f438f865d0c3e0f6c07c843b0902126c5e880bf016a2aac37d833f0d1a01ac01589d883af075c1908bb283af0bcc17840ab81562ecc12c82f103ae2efc1098bd90ace02ac5d993f52d3e27b40288ac0842702ac5d982a305e102ae05581d705e2) (ReplayFast.packedGroup 6 0x151c8728187223e40d428680f503160b3c8f7946486730ce408cd27b05a227cc0c385470c62046494343398f4e1e8c34b828b28590bd639481870a8e18c4b178eb706365422168c547186d061e2a38c37030e0b444f9927a85a318c40c389150a8e30dc6108c3732a6185488c8a3f2526104a0c3c547186e061c0008a3f132660fa0c3c547186e308422190050f4e1e8c34b972b13e61c0c8e98527206a0a2c869818701561f3c9f041e580862d3c4f181e51c910b164ff99b480eb433c03a90c485073d04000426f8c9a14f2127c64b0a79091e368982083875b4462041bda6fa070c9b940139356004c14b41b9860e06ce00886be8353004498a41a780221fb20d2c0571b41067e008914a83370804008931882e300440aa416d80223cf2092c0110375048eaad95a4823b00440ee410b8aba52ac971913482130b6c81040f185a207b2075c0112081038625c819a814b12d403cd2550001004607095cd01c2631c09280eb06461d74070811d0246052c008819f2a1e069418e8317014a0804078843900f23f8c22f835106ba435a078c0f1311a3512078c75d174e6154b8440e18022067c0918201023a03ac0a581a5024a543c0218057014a06a48f180e1052201e40dc92c903650386085804d895e2abc0004011834a03ac18e814b06460474092812300ae080402180e1009a093c085801102321c2c38184af23c61a44a4d8171121e46ac1f9404d81c20694075831d062e0c8c052812500ae0804021804d060e4ad40de823b052205c40b6875d01e209bc303861330fe04244e98f312df6339c6cd84211c2903c6a3081a681c30694075814b0246080402180f1256a2e440708409277d038610081a5008603ac0a580f1037a05c495a831d064602940928057048e093c17a835101c23f4c19c4247834a080402180eb029603c459181bd02e24ad418e8323024a015c22f80e186a21d741ae80e1231106ce21c8584834b04940758323047606cc08e8123034a478c05281a78eba4b24b7d85832d6a5d52075c1a7014a03ac5788123023a5b1c79a92ac81d7069c7f280a5024a080457880eb2c0a4bec121823fa50646420d5ccd3182a0c241878d4a834f0804925812500ae08fa052c0a5063a4abcc9140a5814a049402b82010356069c9258687047f1d74b7d847b2239069e052814b047e069a0d5cc2100ae010c25a80a50d0e308412081250eba015c021800107ce2d3486141a7823a048c8f181a6814b029461080570086066e8df8000814b308402b8f4080e30144053803900a206ac610804d043e57aca8b8609309a39dc77a93d32d360294ada8071048e066cac34247ad220d44162907f03da091a0d5d8c72bd620240d586dd2e7265d472b94011842014402686eb08860d4481290d321ae431481f9565215e08ec7e9909c8357545c0288803184265d4b5681ab03a201442f78511050517a619198348b630d3c62644778c1216c21acc35908ed04f602b813c872312541c8414f8276053a2efc02f14c1146e3bc8da884bf1f2c12f44df9052137a1efc65107bd13be28d84ee856f008415b45d98c6e39ba119c52104650c8618b83208bab1a8c30c45d18d2612e22e7c2171f9517364068ae88b971884add45c98a0a538a13ac27712f1024613a809087831bc41e0439780560e5a2ddc317212d16e624989c8832b07d40ca45b5880a32ca2d9cbcf236116c63098729330516be0468b450d662d222d0cadd06162b3a123cc6f048e300a2cdc7f11895164661398208ae315c49f181cb25f2252a2c3c6d111660704042859927f5161625780008adf1cdc40d865d0ade0f022c1c40523de3ab43bd457b928e10ac691405980b202c49b4456f8eca1eaa2b5c54705e915a604a97468ac361440aa4083800225c404145538db65abc23e42539842034e2618547010600040e8804301a666b4a4a40d3a592020cc58805701560ebc02180010986149429185b725a6299c716812d168e369471d860b01a62ad2041d4693356055453392c90c76010428b84810986149404194811c664b2ca69821f19e20ddc617408389864b2453385250486369428f810f0a2e10b424096af25064b2ca8c8cf101560d942cd8ac323f638b43388e330936412446682530105154652890ce883b1074ac644c3b35e1a1c220c4c308821ec22a3d4690a8e1284028810b085a25c4c54454b831a06fc055435f86be400214fc29f168d151e2a386c30a963cecb5d454b821651a22a3c0511f1e51a2213c4271f85150e28c996281930324887911709da438a285cfcd092a13ce2798d1f19a20c2c6e144f399623222267d1f726d6137a244cda309262c82074c89d01d111e6285925e868b5dec8f8425f84be0d1222ac1fb08f1114e22989d708a912165ff84851c1a121c5a244619842118223cc81f26a2273a19bc7bf054e0d6c19b447782c251ca1aec35d18ad0ffec9e932085ab0b54867437f9cfe3f54267986285fb11dc23c80ff2ec50bee0ed98ae85ab42bc3cb90d2844b4c6c9d641e5891a39ca003c2252cfd000600392c90001001e17d8fbb000e40b40f2910b0002147488080f70a46441427482d5220e440c833804710e6062c2a583fe85f708ec00381548003001c45d82d50002441a16ac00731850796003902d22063eec0f282410476441c83382ab885644fa0f2d103000e))) (q (ReplayFast.packedGroup 6 0x23644a8806f1c2e010c59e926d027a1072057c009014e32440218b3d006237246cd8f3b015e386406f95df217e3814082c23d28c1037e6cd8043167a07ec01880091b923cec0578e192ffe236448488d51172029c64890c11f62197430e824301a6088411690b11a5e1504a5c80491c2619acb1f83e91c09029e0188dc900123cec05390c11b36029c0218b3d03f600c40048dc91e7602bc70c97ff11ae260c46d86d110520e2406f86fd09025ae4c218057119a386c0558d2f1c3a1dac02d904e81bf010c59e80310012372479d80a7015e38643688d9b03f65ffc4689251016350e44d540af84e21bac6108253217e430485897910b95029e0188dc91b36002402c805f11b2234446b895110da49444c180a702a612c424e8221267e3812053cd9b00de385c4158043167a02cc70c96b9027a1b44c3983910532251ca7b86fd0156022c30e870480df00c46e49713119a08345dd984109360fc202fc043167a07ec0188dc9292e4dac70b97131c3101666cd8009069a06cc4ae400999ce010c00484810062372402c8e191842017c2b581d080bf017c0378e1700b2386400484810086426c36d87171b3631041b1949711aa22e40188dc904a608040088b610962492c82e82211c2634bc5dd94b880bf310402c8e1900121204021806f21361b6c38b8d9b06c6385c053880500be0e1c2e3900e80df016470c803100dd01660218b3d0012120462086eb2d72016405580a706de0564c218e1b0f0a5b0c23996fb070e3f7202cc04300121bacb5c848126f6070c361875d2df644a2004c0430362386462082830156041402c8b3d014e20140048d9b063a3fd2004ce1703f2209c0188a6f14e25a241b492a501be23640e580af01620024a9f8883031e04446734105850602ac0d88e19188200c46e4828f3062201408297291b3504160188dc930622cf41b48829020a53b42cc986f1c090a3e0d8805903861b0c1478d9b0eba5bec18e915c851f0a0c05581b10d8638640e18059006237245f686cf0086381405388050936406a141c0570506366c0d88e1900b231040188a6f14e2385c170922d11ae260c14787851c3a48ecb20991b0c3e1b2c36689570e7a339a147c19b08f50a0e0d88059063a070cc9a41b180b231040d893b51b36014459e80311b920004253849d1c3a6624702881f06d6166405a9393010a067a0d8c051167a016462080311b9202ac40281f5276a366cc14839b11b221b406d80b51c0a1274000405980b2366c0d893b51c3106c602c8d9b036232443688043167a02cc3758c411c3a070c15d92e10156161c02b8e168363082c42094b51a5e386c1858ce680b306841cc83071882033c02c8e19036202ac402982903f600c46e497131c2e20ac17a949683630e6400882010fda06c202ccc4100b202ac09ec30702e1016641481fb060e0ce2018c0311c320a3c6cd8043167a124c02c8e1b0cc204f46208a2f1c3904f61418031051e010c02c80570156386470d86611b362cf40fd8493105204f418383170746232449c8ce71a5e234470287f30da2231464883592886359209ec283051e016470d8d9b19ce0c3c85d855f293a384a02ccce705060e9c69798bf0b3200c41f8813d06461e141478d9b00862cf40fd8e19092620a42ed8a6f14e20c241b283a300b242ec46a88d91172220c43692432762021c045883f125e15b4a5c822128c215ec648428fa7960a0e0188e191c2e123c20282828063014461093b51b3612e441683231c3a207c1478e171b7600c42ad87b30eea384a147d3b500ae610c64184810156366c0288b3d18420a3a25cce1d0972014405593b51b364df446c89510a221402147cc41254a02d41474511984261ec2c145019c2e36ec9f144b99c364ed402880571c2e36ec2b3989718310a3ec3d8e0484f7123495341b7b18202aa0d0c043167900c670e8d9b1c2e1e1460c82e11fa20db41838fe5006101beb898dc880b71bbc3e881d2806f00dc947806f00b6080401b9517036d01be037828f00e101be02d8201062e00dc9da99292622589c31a827b2b560684c55405b98420c8c01b86ab276a1bac18380430a0220cc385800100b601bc2a4854d0a220e1c14784b88a9314043858c210a8e4722037c5010e16000441983230d564ed4183804300de15242a68425884a230a2a4c00100b6545ccdd84b9070d1406191850123a21c0c4e280008a03140438180010db65b0c5574511a1ae3ecc8699025005a187c33d823b20bd140661085010a1b51a48f7450198420c5c01b93b50dd6010cc3085010f061cb400c989d04f64534aca863d05165a34869870721891406c308501070e029c0f688111fed1406c308cd5051607b201bc6ab276a0c1c008803709021c2c28083231b122ef466a8701015637544b085991d3d1406cd884dc806f30842a48a3f029a010c008814b006e1aac9da8307064661842a695cd09730a2ccdd44b58a2210f2248d2831afd121610598368147410c05190e28847108c0304415882a64fc8ee4443890a0002210c42109224e3a210c6e1303e1b9430d44138b5615c2204c1d511950fcec098fc286730234b44836905eb4a9446c81cb11065f740c742cf803a113c280418796c6503a08cc0112c5501be1688c2105ea151c16886150672434c0c381192c0247bcb1a806e830f0ce486982f52152) (q (ReplayFast.packedGroup 6 0x2bca07ec5a30b0e0e644578c2103a212046e7922d11b225444df80bb182e172c14380fd278661841748f290a91172e2c385a3184202ec60b81d10902373c1cc88af137e16642e58071033d172e24089bf0b320b8410e85cb1c06518c2b1940f0022067c6f580e32ec9172e91688d5116a12044df82e10b4e17ac1b387010b9517ae66e8c3b278633622e5c21d0b320b8c16f810f054a172ca3492868b9716640f68289033d168e9da8d888b0f295c2c2cc210b0702ec60b40e1808603822bdc043312515ce89291270fae447a2b8c02b0e0906460c895a28adb010ca4a4269a6e21a94134945c87af01a431283d71a4d154e27880088a9f07ec23d405d80ba2652136c26d043d14fe5d390f121c25b3488c44ff885619ea272c6372c5d136e35995c883a302ec0e840bf817602fa257c0bb0d8511fe0218481308646fa1e6c7bf25e50bce272823d0c5e3562174cbcd178a2f242ae8aa88503308498b4213860e524c661416b8166074c1e688ab05d226aa05dc21302d6120405d853e842700dc0b584810176084c2a98aae842729040b5c16b0db602ec109847f006e5aba109c16b0d360004a1686bb006e3604109849d0e161c2436d80bb28d20a2c5d3990305e5084e9da816b0d360004a168037093a1c2405d821b313a497c14581712c9105ae05d816b080a3084109416b82d60a04c63416b8502000401b805109b612bc1d7816b00ae4a7226dc0010e1202ec21c42819e7602eca3482811fc23ceca3480bb10610a0614080010e123cec14581b928d202ec26d8fb3218e4314869802f0c422c9c86744db9e7600dcc81986085033ceca34828d05020a2c1388001006e640c05d870924be42c485f90af20fa3fd431080691baa36241b68d2685e70bcc6614359816602d464742f3806e0c8426d40bb8882573461080370486308405d99530d723cec35d803705024dd432c84ff30120bcc2a740bb8e161c0c35c8f3b0d760d6432c805526ea453405d872f1cc10d6661083588ad700dc2b3c635051665aa2adc011070d110601b8154835b0a04ad440998a0a15ca03cc1ad029a026447f81ad029a15343d8842f0866010cc5f81db303e11f403c41ad864606b21dfc04324a906b60aa83bf088205c40d6854d317e5abc21784330c5a010c3f492190a520004bb39254835b06b401f80112c560c8c0d6854d0a52147c3d8862d1f120c8c0d68529303e1ec42a698bf008610cc2178f1500f106b62a6938532fa156c905852f035a00222add97d2ae11536191854d2a6205522a6c7b10a4618dc4ac45499b2e380ca3196b28a2305840ea41cd8ed60732285c28b30a514063a094a289a30e0c2669024897f5db463544b98d461d5441c44b7a5b60d9c9c544b5805e0f2a258d7372a7511eebf886f8888f1d6c2689416882f2edc20e42b5af02026a05ccc8d1b8e36246e58dd51b9a02e44ee40f981f20ad21a3d133068d008e3468643076a18744468049076a213c41d84bf0046111a204c71d0b45026604c803f140a1ec21dfc8ff0f610dbe0218912830b01a434786b5077e173c4b78181030a2144a288d292d0203cc158829508110dae62a88d5133612da1b4c03d2e450d6601b824286732aaca3b926c85f717ac17d85ec866b308425a42f581664912177d7f305b20b3481042d184ae584a15dc015003a007cb5794d8851f07544548298850b15740e24123af1e048a141c495082d079636f8ba083bb1dac0e541d78e4a0d1a052c04301490476021811c821b5364768810c8397379c66282c6838730b461841b18a162b9a0d0c1fb03ee2b1a09ec6cf027905be05a86cf24924dda0a9c6d1027b208437e40df9b26274c0809826819f010caca40af83fa28e2053c13f256d020e3f587f30df900de0418615006d020ec638f3b006f00dc168406f8ab2079202fd019109e017c93f8ac91f71017e875954d210501663229170806318b42178284801300c46488ce700b200240378e1b1c3a017c697989522f2359202fc31700b100c60d0805f1b36016418380311b92002479d8083312e029c1bd816f019e1a1c0578985068e0914c2694911c3102be02f80591b3606840fd8ce7060e3874a7a88d91212235445c80ae819f5bec3ae90d6814f359402c83231c3a339c02c8e1b312a0c5c69740838342339c02f8d9b03f60164183803114de29c405583650736235446c88d111722424462806f1c360c5c697876b0552020c08980af014e359417782a704463ebc19a824b2a7d029e02c830700be366c0d081fb19ce02ac1b2839b11aa22e446c8909014e02be02c83171a5e0684183800900623724152920b26ca384c94995190d0a0f6c1f48e192c7e3812053c10f00b20c1c02f8d9b034207ec67383650736234c4c780091c3a5bec3ae8a1103da385413e9612810701640d0806f062e34bc0188dc9060e017c6cd81fb19ce02ac1b2839b11a6263c46a88b50526033c04181dd029a00f409591f10202405c6b28e1d2df61d745088fc730d2385424d964481073c1c037c32300b1017e18e80598012016495783af1c3a10742e380ab1c2e017c70c8043167a49b403789491922231442093df1a5e3594bdd8ce680df1b4493695db092a02cc4a48083248a4944871944f0531017e9da8059801200c46e480a7192202bc02c8e190d0a075c9e88bba80b3366c057805900be) (ReplayFast.packedGroup 6 0x48c48c383450186031c1b482d0830f13a489c8da52e2621d46d19175030e5b0cbdc84811b3204f44c0898713362424609879b2c7e36743b296d6830f369c6d287570eb2015c05585ad2e2621d48ba85e7030e1bdc06c8beb1b3a304c4d08883199262240cb4187ae26061c6cc8beb1b3a156485d8241236d061e43a8da322ea04f44c0898713362424609963f1b3a0f6c0c34759ae2621d46d18057015645d4c588481093636640b7813d087e25fc9b8898f079a353a3abcda72e2621d402b80ab22ee367c0b1837d8f7a0df20f5c20d0bfe07aa3a9c82f2e265ee41f847518936610a388c57b043647ac66046c5892a15743b49423039e097a0e8c4a703a11a063fb893883a31a040e846bd9f8e0b6c7d4410b9046042a1a2c1db06890f361b083cc8d7300dc14843938f1e0e4a027c1e9009d18d600892c68c6300447f94117806e045a314c03721cd159e05d8710850302ec140453d81766132205c0bb18350256324809533610cf619e840a8a7744b4389450d85a63ad208dc2d30235129631c875e81f71294263404f809e03ea19ec8350679142e16990d08317062c3ed44cb930a293a257c62520a50a8e24082a28943396400043e18dd6035c610850c875b2e9c06b42ff974e0142092c12505db0044100872930c90bae02b8386858320bc2f382c0839b0e340e642c1a38a301c8e1428f871e0bac176828e84df01a4a9f425f892a0f84999424f8d8a0eb4265853a835b41745fd4107806e19241d782c1006e06b4250873d0ace18a408394cb231e51a4257828b04be335462c8171099906b639e84a10c5202ec29e850b0c9249dc0d684a1017608f42b386290cba041c01b86ab327a09bc1278edd05fe51a4bf48dd1198e330c63686b903f65eba2b3c0370582041c2b3812089430b040838037095e0a2c161c7b114ce3ba2160c0bb2ad602ec324863109425edc41791df2a3e083441780bb006e17bc83b85271ade4b4a083c649006e524c05d964b0ea20a2c05d863505860b0408394350d791d4605d93e922d5059e24a816730e51d260558c4b011a18ca324c73d01760382241c4810c92120a39ec0bb0941112641680bb0d021122134d2a304d11cd605d8daa8e2b04fc05d93c3260e1c542188c16893b127405f473182aa01e421c472f871e02cc0f045cf8e3a173a329c0bb1085050601e8f8700420502271cf0f0d2112ce105831d2495001693b8057000903a6c5681df08710016067904d2a42090471e91ef000a03a441985e7087a1cba002d5210482033c71e80050b6e138cc73865324666182002c5db019e4134a908037183a0014c3090cf219a3ecc81283e5218e4dd41974005819e548412085f71c7a4a7cc56843d208e179c00280391ea63302074c5db099a13447d986530a3216dc25980e9315912ce8f690c70966433a329d8e72af662b420090c7219e431486680750ca51cbe01b8dd11b224792265c1fb09951cb621c80e08e57302cb218bf28e535a0c2bd957d0af606d4b41801101460022391d035102640c238bc1cf29650e8621d8037093a129c21c871700e60dbc1d08e588e431ccc030444393a24472021c04308850a1e02182868343010c0d04717808639d20d8c04303610b3e02182ce819b010c066448980861222387c0431c010f9e02183e6868b010c1a245a180861682385c04317e116be02185ae853f010c14f453b808614ea151c04305451c260218ce08e0f010c82a47058086354a381c0431ac10bde02182f68dff010c4f746f9808645a237bc0431ca9174602185d08deb010c8f846f1808665c236dc043136d1b1602189bc8d87010c77a46c18086596235fc04318c91aee0218af88d73010c57646a780862b5a352c04315bd1a8e0218acc8d3f010c569469d80862b7234dc043159d1a660218b188d2f010c57d469380862c6a344c04315a11a160218b0e8cff010c58e467780862c52338c04315c919b60218ae28cd7010c5b2466380862bfa32dc04315c119560218b048ca3010c5ad464f80862d5a325c043169d190e0218b288c7b010c59d463780862d0a319c043168d18ae0218b068c37010c56c461780862bba30ac043157518460218b0c8c17010c57e460180862b1a2fcc043161517b60218b688bd7010c58445cb80862daa2d1c0431689161e0218b248a93010c595453f80862c42288c04316b9133e0218b2c898f010c5a443c380862d021e0c1f7099d0e2e1c5851086ff02ec61089f886b30fa41bf433fac5e026a16ad4b10b29080e05d820284db5af46db421184fa09b20bac0bb29cd03f601e81188017002c86940d780a23742006c3b3265a0eea005cfb30cba0f0c7e9861d02aa1504006800b2342035c06c8033077623844b290af219e0b543e0865b319e17ec32080fd04e21acc956920721ad03f637890cf1e0619741e18fd307762394499897b11d2219446f891700664fc479680fd0a0a0264b0d83c112924b9a07ec10f21ae29b41198075098e433205cc2a52f89014602885870b4603f47018b39104a02e207ec5a300a2207c59780b98176308407e8211182e15244198d03309a080c2f9919300ae0744a3481750902161c2d18399115e1bac1ac833f26d200ac29f80b90155152607e80bb1842080c2f985870b460e644578051050d0ba63a087690ab23bf2143cdd51ba62cbc6e58dc90ab2))))) (q (q (q (ReplayFast.packedGroup 6 0x9441780cb0182029c4179965317e0c8cc6885432669032e0538753076100960128c850da245d40598da725c230a437588751a2e029c6d2876b0196367c1fa8009227216b41598d4f0186362433094890aca60f2061c3f517d6030a065cd170ed61bac43a8da7004a3214368838d014e1ef41a583d903a619848ff80db01ba3622012c0a722ea05046d180251002200c4178da71b4a032c6c484890cc2015c055812507ea2db46cf819918523cd40939230824b3624053882f1b4a369c00491390aca16b416080008197345c0538025105e36943b58da7102e050409a8da322ea10145f58d990dee02d436780cb1b3e0fd40049139024a02ac2d692e10566073a065c6cf0ed60e3405387bd025e074a012c0a7028204d46d18d1722ea04fc0128d9f019610145f58d990dee2aac485812f81b6015c05540dba2ea02d41c68a5314aa45dc0b1827b01b607840158087026604ba065c0251b3e04fc05381411b4645d46c48489024a02ac0658da5104219840b789611b3216640a18c290332369a0a1d4432682353c266824502d1032e05381411b121224000815d2479009605380252fb202aa012c0a707ea002409f81411b4645d443a96c3090200945f58d9907e205bc0cb8da4804b029cb6183f502820ec491e8da50dce032c26c8025107904fe0538141026a45d409280ab22ee04fc6cc86f7016a036c0468c290286367c05383f50012050405591771b4e21d46648a3502bd050e0538141027e1bdc09280ab22ea04d48bb8d99016a036c0468c2902fa050c37286e1043a5c920bec125015600240b180a722ee05046d3887506f9050e8bf80a70a2a007c0a19776827f0494055843f014e05046d191750dce032c41e83f702ba369409f80251b3e05f46d38199185245fcbbb417d814e03062e28960804b029c4b0859907ea030401280091a9e220c6d389b3079905760be80a6828320cc1404135814e015c09a800910d2263c9268d17014e45d405581411b3e21d46d385ad004a032c0ae83f103923694c4883cd039f30a40afc0c31a9d0096053820d1b4e45dc8c3817b1a9e0094918415da2ee368c436898710ce240c8ff838d014e294c52a9175015a032c1038d990dee0fc40af86cf0df6369437e86ad0d620f643dc93f2828304d44338937014e08342ba80ab1b4e1714bf585ef097610d209acda310d2493443389371206029c8ba83f51b3e04940558163041a369ca4c98912fd630a425d92932a3220341ed917f2c7e3bec6cc823b28c1049602b80a681bb2fac6cc40af97d63622053c0af1b4a029c26e80c5ae4205d2057c0af014e45d46d084dd05a21e14cad9959027e33240d480ab0e2a369c5f294671b3d02be06280a7184245d46d084dd05a207f40578c8508c236942c18da72d4e0ac2062c12509b902be26e80a7184212746cc91751b420b4420281fd14a629544a68949129e22e4928890323fe4ff499f93b9254e506c03480470c8e0f6c015953f00c210e442982532032484c18383232a0a08ac6d28cc90ed20aa2053d1751b42137416884a109ba03146d280a70d0e0c8c39840a789ba03146d280a71b3a02bc64286e71b4245d41688da3104e07f40ae85e5129a249c1ed83ed274a345c8c0831b0eee05040aa40c59b4245d426e82d11b46209c0fe815d0bca253c8ff840514a6295406283db07d236743b486c52846073c0968131026a03740d4802b0156021ca9f40c5815e32143738da108262a9c2aa8155002202ac33c85a9018a3d3400445558f0a36848ba84dd05a2368c41381fd02ba17944a6899b060e0c5c68b8cc917ca1e72209c41300121e146d0917509ba0b446d1882703fa05742f2894d133602bc6428555060e0c5c68b87471991155685d8b5f3091104e0578c85107a10fc373845d1b4245d426e82d11b46209c0fe815d0bca252449b894d1172249c2098d9d0aaa0314b884555990a10145538f4d02aa476c1838d17274a2b2ca5c4413827e066ca8c9307015612ec2bc8d9e82bb13740578c851b42368c413917505a207f42098da51a1e656c09f819b015605741f48e3f2a3220f498385e3097610fc6cf986d1291104e26e91751b420b4425084dd015e32146d080cb014e36742aa80090826241c2f4451584363cd2209cc291b4e14546d291751b42137416881fd082602ac0cd82010022656482e82b18562345a28ad1751b42137416881a70156104c6d344dd87c20382158c59d1991071612984dc824b45d46d082d103fa1a846d3401380da4ce40598012815f368c36891750166368438781fd14a6295405796e702ce07149a7934504be00044a4861d1e82494446284050ead02be6d186d122ea02cc6d088270e1e07f45298a55024a0ac47a084050a2a38fc2f180af2bb607044a493f90c3a49444628757a4ea26ac32286f9808e024228ac19b034e343a092cda322ea368417a8599024a38fa0aece590561004e0b0815d002504be097953e85631c3c00040918d1e01a401580612a7e214c42b8851111a02441588d2885a32d5424e86f8832f5c4c6d197b91b321b3c8ba80b52d8612044b08599119a345c3b5878510ea015c05584e91b4e44e42e292e1056630a46a780c31b3a6124063c55909d21e1489c8da7015652ac4d0899713326224664875d124222dc4c7965d022a3fa428a87612971030e0bd820d00ae) (q (ReplayFast.packedGroup 6 0x1ec066405b8f12016a037c06f3035036e19d860304ce21041c040cb89021f9c3298aae81830904060802b003e10e41ed843d0936120402b80ab060e5c4c2028323062e0c740129177019609c406d808701ca2a840ce88d519ca29a45358d2d1c1e22e43b580dc81cb29f453f8cef1c6e34cc163876b11aa22e406ec2a92a7e011402394b281b700ac31e85a300c6280c42b869510c2568c86d40cb81561d2416388d511b2235c45c89091306036c31e93b90195036e04680d1189258f461f40cb8c7a168c580813d0d9e225438b84648183007c21e849b0182015c0559713080a08ec183831d004a45dc38283650736235445a8fb5060e043c1dd88e105c625947d58fbf30ce3f0a060c23b003e090439e84051f8a41c406088e90c52585489240c1808e00acaaa40998f1e59fcaf18098815f1b7c354401f8182032c05780db01ba5bec2db83f53162007cbf489710ef5037606d80af0196030406e85b707ea62c400f97e912e223fc2d940ddb0a21d7422140db863a00a2057c0cb018202bc02b8029060e043c06d831d015600948bb887531120e8c46c888301be037471588851c71037e7168a131c7503768bb80dd0926131c44283c281bb198443a9177004a0e8c46b898311aa266cc0189890fee1b2c3668a5f209e2a1c5428e2f0e8a1cec0b190850b5e5e3206dc0570156185c6778cf119e633ac41081630b4a0c74012988913bd032e01480c1015e043c18e80ca818f3354063817b1251032e6e88057060e02ac0128c5b11aa22d4c308cd50e020b8a060c323005102be1fc954910660144bf480af14ca46542c29292815f28fc1fc954900a25fa4106941910660f7c2038566805300a4057883306fd00a605793b510665274106896102ae5064aa4813b231a00a41098c21174d02be057923d09025274106805702ae04ec05580c10cba25c406582af1ba23754492837303ea0ebc0128d23020a3232065c2af19a9030602b80ab29265abca4e810f041a51a490483af01820094c4483c111aa22d44cd80cb23de1c0466182e2819733bc66a8ce919e232b41868ab2818f37544928dd3261e3732060c4c5317d02bea4e810f041a015cc21815702b262c409d95490b6a02ac3788dd51ba633548bb85b7110a3732014c47900a1007e01487ff1006007c057849b3162030406392470536040401e91e2818f08342c48475089a07c434884971da1030600f80af093662c42db8009005220bc02b80ab22ee00940aa830708e65becc449039022a33cc67482e919e102be01487ff015e100406080c70b6e62c4780928f0b29031e3078605105e0834004937f07a24e1423640c1815e10043078605003e00a441787ff24220304004937f2582037c74085e70dc6162434885b5115e0ef2060c5b73162049c78097de815f4dd401487ff102e015c0559177041a009400a801d03be44ac97b815b02f60c1c01b810f099a0e8c46c888303261664c588f010b1e23bc03ac383065d007e106805700ea0ff48c68703002a007c0a885b7025501d697f8057041a101403a98b1085a02bc0ef817b099a07ac27483831aad02be03a98b1085a4bfc014882f10061ffc40b84030c1e02bc060800926fe037a060c60f0c1a62c42188057015645dc1068025023e3d3409381792fbe6224823952f00f6138c8fb91cf03e259dc46c812d2d26032c32b91450c6635b464f838a815f183c3028075316210b4014882f0ffe39f494781390b265d9495f4075805216dc2f3807503d6350203ac0290b6e1ffc03a81eb080501d6302860d0c1e4c94c3f801700324a3c22b96fe8053015c10696c312c2340c004802900ea02bc21680c1235a4dfc3e68aa5099a0e0c16240c1ad8608344b0802900ea10b468180c0815f5b0c106896100ea10c4681854d015e46b4060c53b0bfe100a057c54d041a162cc2598e701d101d68c9858b1b5900a6681800912c25b0c1068057093611a45c493b3099a00a42a6838300e900a602b820d2d862584681841b093611a45c493b3099a00240128029060e0a1c1c180af09ae03947e940af858a6144107402980ae5b0c2348961041a340c24d8b892766133423880090ac21244307937f08da0b140149678804b00946ce80af1b4a029c8ba80c110660a04610987b1b32031c6c4855f090e1b54190831707f6094c5d340c781825c4c05340c1814e176c06081a5015503066d18da7015e03046c484891e0a02bc6d280251b3a30ac6cc86611d7e08144cb899f190a23144c1991b1852510c9a094131a9d030606080af1b4a00946ce80090ab2369c2d6913902fe2064053875d119a3fa468b9849018e061a060d17702fe368c0578da51b4e20640128d9d0ed2029c52a9175199262245f288cd1a2e61241c68137312a353c0658d9f2932058c3de8885083203043f281110226021c1ca89af136626d432f88b903aa1cbc11494b2819716dc6bc961331624dc424d80d4818320643de85a50fc626bc4d4899b038e1bb43cd40af815e362405381d101820fc405340c18ea2029a057c0a7105e0094202820d317e0c8c2a680c1092202bc55382ae815f029c191882f015e03063398772815f029c01283a7317e1534191820d080a124411f82bb055d009601288cd014d009605385db034a00946d180a7184217cc1014025814e1bac01286f7091202ba012c0ab014e) (ReplayFast.packedGroup 6 0x1f6873840d00fa44a43138c0480fb0124206802f223656142a0885310b617d480c88e92a0a237429b90370466444a03dc047278a439c4f8854080e31974a34911b048610b406290f480a34784004404da23243847df85df20d500eeb7d875d0b8e1074891402980520552010c7b1252e171c09785c2803b0dbc7ed400f803a36f40aa801d009a00ec05f8c210a7a003c05d86eb00a201c471e836f00fa08ecbef84a7282e40cc7e09121222e41b4016802080e3014400e8729037501460268051003a1ca4075807080a302fc00e8c2100fa027c1d0404d9842040419a801d803a014424e804d01aa49bc11d848a809b014424e804d003a30840a08583001e1bac072807b047608c4c089293033652f40aa97e7082e08cc539911680f7308400e87350282029c29e80bf0902090c38c830703c601ec4df859902be1654094941680f7007438c81e9015a3084121830724de1bac0268735028202ec0538051080a003c9e28281102e0a4c05f84810c6e38d4676936906ce089c82f827d03520e1a028c105009b094c03d863b1842160c11d86d9003a49bcc63825b0c321c640ed86dd22fe010415e846105025a9c02691590fd251c45d5404d80824bda00ec00f0176057400e804d1f8a014487a911b018b08ec964811720e244a430f878f05560bc481b851f2225014605d8fc5017e003c216915700a1013600e815d009a003c03d823b01b901ee42680be809b0134202946900390136007804d003a057405f84810dd6035c216807b0c3a19944b3897312c6406430e823b318e09c480a8fb921d6419493f9847044d01ee007861d0dd619944b5885912c6406405f801d01ae10b403d90011f4e3fec9eb80491ffe451c3f48fec80f7003c37585d6809b00740ae80bf001e308405d86eb153a1dec06b849d01aa08ec06e804d2002446c2eb908a809b057411d801d017e2a74062873300f66094964851d0a3e003c06e86eb18421dec06b849d01aa02ec026861f0cca25ac4b3885912e6451c81b8fed203e562c81940c5803a02fc0078a9d02ba08ec06e86eb18421dec06b849d01aa02ec062407b801e007405f8a9d02ba08ec06e8c210dd61dec06b849d01aa02ec03d80c59f4e3f142eb8fac80f701ec007801d017e2a740ae823b01ba3084375877b01ae4b2422498c704e2127406a80bb018a045c8388e87225248a41c940c5a1de1874332896712e60314acc9088818b18743328963203203149eb908281bb19140b240c58c3a19944b190191ae655449eb871b250243da03dc01d017e2a74877815d04761bac610877b01ae127406a800f017640047df90f12236422c1e7910d0056187403486650cde258a026c00f01761bac804912920e60d4c010c61d09fd007606280e700fe008400e821d02c6035405d829102ba08ec61086eb01ca01ec093804d080a003c9e285830a7a4ed418b83230d225a3409d817f06f6067c15f80dd01d25aac96a813e81cf03140b18c2102ba1bac0728127009a472c22b81750c1a558c0738143297a06a200ec15d018a058c06a8127009a00748e5845702ea183430386132ac6039c0928142803b30840ae80c502c6049c0268017003a087c30286392466039c0cd814282c702fc610849d08d20bfa09fc67b20ad0316062812702ba1bac61080e523de035c09f853d02c6039c28c8527208e05a42e1928f0b2d05a624e94bd266d058e00485c70eba00448f0413f984214f40ba95732d521b5cad08727094903163758c2123de035c0b1834d0a9603143758c2123de035c0ae812702da039c24e80e50a7a003c2908b9b0b1e05a4956803d027e505a0b6c0090eba5ad20b4d0e31f82177c836415f82be10720b1c6eb184247bc07280bb02ba049c9da8317033e54ec1978387070609f49b883ee82bf4de4a18415d98421bac0ae825301c9057661085832b7e02fc24083e1093a114411083db2a760154131815d2f02299a0aece0f19363c5c99f4143893a0354202812701761bac96485c7083a079a09fc0eb035209f4825413b867e026cb08920b1af24a4c229413598661d0c0e1413384fa3702097cdb505a9049e610856928d230842b48100811b0e1c1b88fb2801f0234191800e81d32fbc3ae82b52ac6601a06ec49d0b02116c07385be801f049c13883e1093a101461080bb0dd64494074800f21ca2dfc0178fc2801f037400740e98d1e03a2007c0bb184202341f0849d024e02fc802912504e2101421690f31f86012409780d521fa01ac11d863b04fa41bc86982150c8e003c81a91e92bc259ba007c8ff0fd24ca48939111001e447a097cc21024e02fc1f0842d21e60ed47e1911901760234802912504e21bac35c908f04760d348378647025e40d447f87e9013a449c2e79110825f191c024802b076a3c9c02581852222176404e412787c2631c202808d184202ec8928fc321ca08ec3128ccb20dd04969da831702da08046d8833c820b3084080c6eb23de035a03bc077198102360e2808c81d31a3484780d521f902360748051093a11441298c2101761bac80290e5224a3f0c0158625079214e447488e3211e216c4b980d521fa34d47b691a121e6023497f923f015503a61298071184202ec375827104fe43948928fc3211e00bc8b640e588720eb206ec07118421ca486980eb276a6222037c06f141503360b8824e80f7))) (q (ReplayFast.packedGroup 6 0xb648138fed1132407a039c5310011018ec6191ee80bb01740318bcb006b01748748063224e188401a8073204500d601a810700b100d604282a500ee0d3402e90e900c6449c3109039006a15ec28b823b036a3f1c8399827299d00d6849868f0d5643a401a9009296e01f40348f2d16fe349c3df8189298647e494a408580ee424c10b805d21d2018c8938621207200d485682cb218600dc02c868f010a09c4002900900fa01a47968b7f055a349c40d86ed001a06242ab408580ee424c81c90ad0596430c01b805900ba43a403191270c421ca480494b700fa01a41928d2702fe0e1203ed0e9006a402444c8115236501de81c807b215a0b2c03b90c280f709f406d407780ba43a403191270c4201ce7e3823b199641ca031cfc700ba43a411e9073008e041c02c81ef2239017681c80631f8e00b4c638241047a001481190c320e64024145827d00fa011c8498971000261a402e4063a0723f1c8938107223a018c02c809d00ca5e5c8394065885619140238a310ccd018e533823b1f8e00e4893911d085640e402391e910a6484ca4182e5020e0164016809d0cf61bcc0008215318e018c002920b201244541dc80f7009654fca2890f700d6424ca9790fe80c700e4391810700b20274bfd807100c60d3488e90ad0f2a0194b4198c716063f1c13e802b008e10ac33d909323d21bb442988512426566ca4183310681019688e903b083e332c7e3406385a644c201cd06b0b1a41ca00ecbad19e1001613f80390512001403180cf198262241e980730e225f44954400580ca0a3402c801d043a0014274827f051236f41388085204a41fc862868f006a01ec4d288df2032213c0539277004a01dc8649529156a029405540778072015c03b40a7801e3964070845d080a55348648469218e0f8cbcb905e814b16f4a63976480cb003c01c806500ee00740028dbd294203849cd815480cb0004146801d043a0014274827f00720a246de8271014a033c660807300ca003cc4483d324ee032c9548a0f27de0efc15c877e814b003c00e8001000a0294a5080fb207a03841b3939b255e1c3a052c28d00b2007400284e9051236f41389025218a432401a959323ca090485a406580b2409486290c9006a564c8f2823d065d007610e800504fe00e41448dbd3266476c0758155251e1fb4c61836f0476007400080e30ef6033c6608067014a5e04779870d00ca273429740a586861334268907f1f660edc83a909f005a550200ecdbd02aa08ecc61928f270a0a2407591db32660014274827f051a120400e98b12d860834291871123fa133486b84d105f2433c86980a38556417a00ec48106de027c14d8809069200742ca8512813f003c0524097801e396203dc6251e162692038c1ed01e20424856400580e201ec04b80050b8e068c2df8639311e639c393868280f700246de807a812f01c45cf8009000a18e413f82891b7a4c9c05185990b7e132c2c084ab014e027c04b83270159029e0539080815b003c6b5409f815a428204bc097014e027c19380ada14a13ec810409f887e021404f40a7a11213ec80f409f9ad214fc19c96431ac64d0463f4097a04e437c27890e0800b00246de800500f74b24051400580e20a241068dbd02aa4c6400240719b7a4b240284063812e00e476882011b7a054202ccfc5013e029c47f805900c6449403d823b00e24302053c05900c614b203dc06300f641c2038c7972235016604f8dbd200e00ac01e8063224a029c797807121ce4f14b0a88df11ca2384428897b12ca513c8b895030cd241c42fd85fd0c8218fc87a8055015a44a402c90ab01fa5c8c05f84e900ce42443a5881b2342036445283ab0f7e095202cc0ad225201c4031912521ce0164860809f1b7a401c01580a722e217f416685c9223502fe0569129013e36f4803802b00e2439c0538063224a016486091710bfa00f407e821109d2435416b92f4815b018c892807121ce0164860944f20e2585447089652a0643d402a809f1b7a401c01580a722e218fc32085fb0cd2237c4568851007a3cbc11992ad0c72444c138869522ca036405684fd21aa02fc85580ff1872581205fc2c919e203e41d48329199220a41d540ad813e4ab413886391b7a401c01e909100d209449508293064a54ec258960508d2089202cc07121ce027c6de90070056018c89280a7047601648384071813e36f48038063224a02b4860823b022e41c4894911b228601c48b240ad80c60c1c069407d860e018c121407b80f64492031c0a7013e02b4873823d20e2018c07e84e9299d018e00780a700c602b432e8241218208f4838807d21ea127c04f8dbd200e374485589c705ce198c06c8cab059a0b24894854f0f4a4e2468a4063815a018c218807d21e902eebbc869080c7027c6de9165015a439c053802f017613a41e388e910b6018a05dc001015a446c21b800f015a439c04f800909da14148899129048255841f4854526060efa056c09f0c5a02b49948433224262c4219842f013e18b411a800f223600042ee90f5013e00fc88984eb0a6e02ec1df83591c4102ee0078e5b1cfe606a056cb73013d029e89b90e7080a027c5b991572249027e0aa809f0482449204fc09f278a27c4873903732ae23a442d8fc5005a5e5c83880470845027e0aa90371f8a090408b823b224a44a483882ab2235) (q (ReplayFast.packedGroup 6 0x3c2cd418f801e17520c6c00f1891062e00783e68313003c6a14187801e13ca0c2c00f07fd05f600784de82f7003c2644179801e0a8a0bbc00f0e1105d6007823882df003c600416d801e21d20b4c00f3279024e007809282cb003c37f4163801e17420afc00f2d7d057600783a482b7003c81e4151801e4a2a0a5c00f077d050e00793ce8283003cb1c413f801e1ba209dc00f0d8104be00786be8253003c2b64127801e20e2092c00f172d04760078cb48237003c34c4117801e360a08ac00f191504260078ca0820b003c6bd4101801e34fa07fc00f0c8503ee007860081f3003c6d140f1801e329a077c00f0bd903a600785ea81cf003c2e540e5801e344a071c00f1a2103860078e7881b7003c63d40d9801e351a06ac00f2479033e0078c988197003c71b40c7801e33ba062c00f1c1903060078e7a817b003c74240ad801e3522053c00f1b0902560078e8880eb047418e824100ea004405e85292fd210e427492ad046608ec053809504ba05dc19192912501029e5d296050706096204ac011048201d421c97e930c200f411d8639006e0c8c19792810eba1c9408f833f03c6536203ac00f255a08cc008810f048200dc0a5814d062e0c7419191f5250245643ae95630e4a149c04a8f4d03be056c03a94cd22f211640558025311247bc8bb83c1018e23641f68883097203040c74075806e004418e832322b208ec2668074812b487442a9960810340048028fa70102032c7f780c50556216c80488e913723fe405685471ffe016430e80950f0a1762040c5071ff2033c80285071ff2151c02c861d0a06400c28490091f4e10ac0168fef018a19ec04a8853014e156480c80012a0e0204c9840cb8196033e11d80d281973fe48029001021e5a342be88e910b605548008fa7047603168028fef008e451a056c0ad20064004a348fa7018a4014219842f00023fec2ee83e4818b02b480184f728d23e9c80080f7033e02ac0628001085a3fec29b83e527ae167caa340c5801e12042ee80a7316238c2056c5230aa6400204acfa700ca3fba042c00f0de610946e8404b815a034c01b8059013a449c8028fc30056010404290350096447c0c4850f04ea046c84790a9042206fc0c590d28097021481a80d3047641bc7e180ad200a0254437982522324444a34804b085a43ca04ac0d3047641bc02398c704e202b4802802b224e00dc02c809d032243f479291192222142c1dc80f711d6434c854885d00f6423a042c63b2652446489380d30fd2444488f84f5006e01640569005047641bc7e1809d012a43f406290a928fa43cc54e808510de193a062cfc3005603f4042841521e502fe89387d921a502b600298c6814f151c052c6f300b1025638e868d0aee562447e897b123a250c3a584c10aba63e2042c5291b7a51a404a842d00b20004069823b010a40247e39127085241ca042cdbd0a3e1494294809501a608ec02c9469080a13a4042835f20063ffc8028fef241a1f5c20440858a4a0254069823b28d210b40008059010a3f0488f842920d90216a34842d012a01643eb808510de131a042c51f012a034c11d9469085a000402c80850de63ef41cb9068810b1e3c3eb8529013a13a438e874b131a2594a348405085a662c0004081885a3fea03bc059069a017481186230fb20b6c11d8fed0482407413c903500ee631c14886bd010a0d4c21480010102029435b902912ee2a7443197e2814b3fb402383530c464c24040c68b0d1a40ac04092c901564cbc2a5407780ba0b6c1a69023048240d411d901d0c8a5a343918076810b016402e818d0d7a188c16d823b1fda40741a98241206a191421480010e4601dc020863b304a0f540d7902f085a0bc4ba8407780c645c4813400d801e041c00680a700b20294b67836300ee166ca6385f7070e3fdc2d780aa80ef003c053810700b20294b678363061e02b4857808500ed02b600780a7020e016405296cf06c602b4867824130f102b605282eb0019029e007800d020e01640528c29014e02b42cd830f00ae3552056c0a7001a60d401440a7801e041c02c80a518520034053859b298e0dc41c3870721ae003c183839b11a220bc1c4810700b23124626856f1145029e0528c29001a31341b38743014e435c2de8386814f0294626874300ba041ccc0834e814b4f2c006c0a5318e003418e8307001e1bfc083805901de30a44df85990a66156c2d8400d801e041c02c80ef014e0034b6783632fee4b34aaf80fa801b003c0538107014a016407783072b86166c00680fb0e865cd4055801100b90036052800d0e5217dc7488dbd0d860c4c2548070801b029cc6390e1001e029408380592b8600041208e590b36029c07098c7015a003c0838ccf080a0164234911d2002446487c87430e7638e4542865f0d1a0032056c00f014a631c120872c814f0294c6380a7001e000472c80e1020e0164077830704821cb41f683e9015a5b3c4df85990a665ec408e803d27ee08ec30494612a4636d41348fc8815b003c07780ad2b86166c2ae8e26815b003c35995c32d7d029e00780e109024e6a052c00f014e041c02c9023014a0382053c00f01c201dc0838059014b648cc1a8a670b3501de007810700b213a402e98c70a2e630c17787b100f6166c03b8325070a05fc13682d924550216c918a6680fb09dc1eb4077a656) (ReplayFast.packedGroup 6 0x209c5bc8b9925fa0c0200dc03700360c1c9e3401b806e000c66480c7019633b402689be800733cc0018d20802f1b444548987135650e437e4003802e031c06585f132660c741bb80030da2006c4548987135650e40a9401b818e33b44a88b6f24d9000e00e8ced0006031c0658b7918d216ac00d404d81424d5a00ec01d26ae00745b7804d014328ec3948a36809b51fc00e40378006339a00ec01d002e031c0658ced108233244df830709c100766568ced018e49b44aa88db019600dc66493a1137e0c1c186801d14460d3400b864900f6095c65e401d869a33c400b80031a0e10840b8801c806f33cc00b85f10156005c9ef8ced018e0a4c00180cb197a006e936894b131e49344a488c503fa209cc9794e501424994a61808b01ea5a0443b889e802f05d40a04003801600dc351816b16ea005c27480c719da000c1a693a1199266441bc8c0f06ba51b45fe4003800664cc664400399da005c063800b006e1a8c936895511b6000c5f9816b16ea032c1cc8aa10036056c678401b860e1e145fd80110402053c00d403799da00dc0588cc9002e031c06589bf009a4d8201bc16b016233246768017018e18549d0834d00062de406581ff317a255446d8aa102fe192401b417f860e33c418684e1170902c6001816b09d2031c67685f10c2a2de40fe93df170e570c6788b992eba1efca35834d29a60c1c18a8fe68007000c00bc4e928fd000e063816b019633b400b8cc903fe26fc9b080b100061854026c34d0371000ec5e894924a2254436893472376209cb2182f524ea26ac01591b306560cb4001804d0f1a0c449079482816333b406380cb199207fcc5e894924a21b441499347237618744df830700161a8c39582f5135615c4058401799da031c41380cb002e33c42b196e5129e260c0bf817529ed05fe06380cb002e33c467685632dca2524928816b0c9217c430a9275048a02c403d8307069a21ac5cc401782d6002c00b86a30be2185200bc0c70da233b493689492bb6494432e89ab0442005a0b5cced0b5205ac67881952b8633b40fc80c7019662f40bf800b19924d841ee834d0db628b4515876d114106560b58cf12b8631bc664816b19e233b406385a902fe19240ca86bb199233b40fc80c7019616a4c5e895511b64df20cad3a1069a0dc401bc195006d02c636880b12689065612b807a82d713a40bf85c719da16a46768563222d056e7f2832306a22ab431a40698da207ec41491f7048e348c468861d046e292a009c9ab008e01a401580128283192402c40cb8196185a06ac9971352488437984d28197056c24080cb02b2332202dd37d11b60db441483890b4a4f6402d845481972924678805710520e642468493090233cc66a8ce5015662245f5937d19d2235446c88d31336220c4c780cb00120354c5885990b6e06544ee8cea81ab124c66a8a4919e233cc02b80ab091a33945f58ce926fa23544cd876911a2041c1c480590de61bbc1cf40cb8ed25974b7985590de61e62054c49b19fd029626e8089803e1fb203dc005052101ce16397ff0195013636880b3071e0a3c0b540438da216acaed40378f0a0076266944d0039003600680008033002c0c6400d814a4392005c00d1b7a002a006c01924f2110402c827123c205d400680088033002c13895ea802f0c7c1214015848205c2005c2710016648cc61800b80160c5c0058271318e00dc11d804d255a18e49479385043e0c8c18e8015002e00648f9807307025d7c9c282710086558c1354043a8c25a9415082650e4e398494f80d5008501ce138845f32be59ec0eb96a4809b09c4005823b318e00dc026808923c201ecca38141241601ca03dc00b006e016413898c7009a02a40a0807b296e4a140dd929a82834784b468ccf23de01649858141037e41cc01c84ad0f5106fe1e588e112ca241435981bf299e14347e341419f5e533c82d40a9ad3a43a47da90e5204e01eca9290a0811309c400598c7009a08ec008831d070e00dcca380a9065d002e026827102aa4ab4044800b27320b0a005c0d32926192402c99470152002c7fb408982aa09c49568a670f6233c40b896af01120034904408984e205c41058386809b40040e2856b00b2446430e8fbf0282101402690bb0112034c533911d21c258741dd85fd11ca23844bd89650cd21acc897874d09d25ad427c91e1059a03f427790a4811309c4bd2404d828210148008fbf005607142b5805904ee422c88c8271318e438403d83b30776429c46f88e70432013488e92ad206208ec07a808920d5013610c8271318e43841d991190c3a1c7c11d906b038601320a0c1c50ad6016413898c723de05020e2d0012ea6433c02c82730816422a003cff9201240047d380071fdd070e32286af111502a602c8279015241e480441bfa0723ea481a90270377136c9ae41b58476555c80e4089895e011c044409191a2231446c886d128e4f94048938c83631be414c413b8bb61372018c0590c4a000401886f307e64014437874f245d02162b9804a8063000401891c90a8e10142128427010900c6000813b000246a40d89843006106c620790f108223efa042c00100b2021488c416582ca0002007c00f090506be00787308087003c02141a3801e0f0203cc00f00f10686007847e833b003c0d04199801e06c20cbc00f059d01be007806e8323)))) (q (q (ReplayFast.packedGroup 6 0x30c6499365054a04cca2d4027804e326a029c027009b014c64b4041804e015c020805319490106008820100ae009c005804117ee41743188b12809307ec2498086804f0124013813a8093325c04480278162033c3368049009a125405a89bf0b32009cc7f89bf0ba63272013c0b50092002c026868700061ddc18c81450f660adc01397f917f1009e8f5821b004d02d6024804d016a0c1cc1a867d0eaa031c94185bb286a4602063c003061219b40678c7d034e63045bd40b5873202c4648866d019e069c25f93a10b4e16a45c140b18ea6325a024c753192e0124648834d019e02c49d085a70b52069c5c140b18ce20124648834d019e169c05a936080930124026866d01620dec03740b1819e06dc64e4049869a32743368c97298e02ac0248c950b4a115439b85e8810f19843a1830f010d01be0058bf4809b327405880cf00de31fc33681b7009a2df205ac3230902123c32d84c316c102c60d3805280df570c02993cb192d014e64e80418cda326c020805302e202c424a81fd060e000c3a1963700de066c643406f8e8612540fe881d07120b1c55889bf096e021c46887d30f1601ba058c1150006317c0cd810880830104029c053015501be37681c680a7033c02998c10049014e0018053286631fc9278f2117e9014e2d581fd01e21d0c259810902160c2c91280da809b125400d4041801617c45fa400f801e1a1c0d0400fa5065abc0b88155090201040b4862f05e6003c5a981592d861ffc04d40418c5e120400a84370c9a5abc0b881550082056498198b12d86524c1c194bd00a604e4bde880328862e8479c8481086e54ec192848104e200f40958c3909d234e4083848122de0c147f880591132001a020c2890902005421b814b07d20104026827d000604a41858155007a05c411e8d5903326654242844d0b86505c8dc8b00809b42ec94c829e80830054240843702aa5abc0b8814b0c2600541f481e5089e112c02695d300121704a1389d2802b51a434380410482005421784330c5a01bc1bb96af02aa489400087e922b251c4bb3817880df51a43438041048210bc21981712d5e055401f80010fd2546405a80c72176032c325806f02324a64058847d0b9a59b2065c0c728d210cc1208155016a1fa494181710cea18b42929817282e42f2063d469086609040aa80b500025abc343842f0316066423e880d047a56f205ac1711a3a62c42929184808351a4964873d002a010403d842f086618b4c6187e911fe149409182fd3162027a02dc0fb0236039ca4f80fe802b51a400a84330016059200ac00b101e005405a94690866000439e8059085e016cc21819080b7002c0c6848d187e002c5ba81fb031a0bec5f585f72caa310c626855900b600242db8c44816b51a42198159004902c64b8945e8153050c0be81511b7d029608f94d880d7436c7da8ff921b21a34035835681433ecc21590d2810f1a040e5408398c207f434e404db02a3d32024c5b7317d0116068820701e6507a01bce6730e5008e1a29208803b54fc02280492845006e43e80038006006c9e58cc88037006c678801d0ea6000a00dc0c719e600dc011801b0156032c00e861700060db49be88d911a6235c484898f130600246748a19143616b497985012cba2fac9218ce50fe61ee43dd80830d62021c05a93f2806f008c0638cf30196209400d801d07120e6430b800319d262240558beb07ea4db46728ceb11a21b3c3de85a508aa4d643c381c6804733cc00d80ab0006007406380cb0ed220941c4861706da4df446c88d111ae286450d89091306008cc58849b19ca02d4367892b29da04f40e386b10d5a021c3dc87bd27e5008e30b8023018e4df446c88cf1106286c50c88d106da032c2748769104a07ec1c480030b3216dc2c8924319d61ac404587bd08aa5fac4ea81c70e7203dcaac88708047006c001802301c600240928559134e233408e40238c2e008c55088d5133600dc00487690ab25cb201bc61700462a8446a899b124e14d4412801b003a000c6838b990ab2304c32e88cd196e2bd409b83db08c602a421d40238006006c18381552606461401e8ed0803b00740528cf0803b185c06380cb03f60e640018037009a007450a8cd70d9e02d402b8b8b30c24df49ac892b02ee2364045808710da233c484827b26ee11947b68853109e008c2d28a0c803b013401b80c70006015c00e83990c2e02844649857061a1f82050c0b10142198430b80cb03f6000c6578a21143e2e3c18680ed03ba0db49be8989127233d439c873f0fae236435686cd07ea222c9218cf90ece11140de40b18c2e157c61585b9061a32ba00ec00300ae031c065804d0c2e198451780370f0a07ec18b801d02de02846158b8f06da4df4691935911a631c43f986c9131e45fc979904919e9028630b8cf717260db4c2b404d806e1e1430b80c70732000c6ea8cff119230ac0d5801d1a1500de67980c71052185c065803730b6235446b899b1306335433098030fee1b2402687852de615943cc404d8006185c06381fb019611ec1cc817502f60024a30917f0476412201bc00306da00dc02b8b8a806f0db430b80c7019607ec1cc80030cc2015c1b884cd288612fc3688939060e0c34a498b84803b0c5ca4e401b80ae000e30b8003199233b4063801b318233ca00dc01b003a000c6648ced018e) (q (ReplayFast.packedGroup 6 0x276c197404584fa0212016c0052d1a3cec11d83170006101401a8ccf23c2006c016920b0a620142016d68d2ff612b481d878f0c8a586200ec48104760c5c10d8003000a10b400e80bf01164b24001950d21de546439b838f049e4a3c9c2821b000a101404f852308ba02ac01280730a960d9446a88d911a209f427288b510da00b408682e305be0a7c03381130102060410c8045128d02a63ae97812502148c392809b0a95022e001842d000a086c18b823b003a02fc24080031e76101401a800500ee02a404f845d011502a6b0f90d32ea24094aa18fb28117093c012807311b221b405580a9251e3cec02c821d00060014202827d07060c94016808b25ae2d9c968402da0624004458906b1f7e0b84845802d0222088c10a8a7904dd022e14f815f128e4e5c0459491290e1c8205fc23b006f024c04b401d89023cec02c840504e2083424d92f713b602ac01280b7006e07dc46c88d11212494405f8e0f1a5a0314535863d14d202f400e836a817f50149fe843f048a469205ece0f0e863842036c29300d9014e149805280df0a4c03740178526005a00cc2930031008e149802281730a4c0c740279e6a009a05bc57f004d02d614983548163135401340ad976a009a053c9e9004d029614986f4812b0a740134093a8c2009a048c293027d023e7bd802681130a840134087845e009a030c22d004d011e001916f030e06647e680b3268a1b44c39934f02ce097c4a4861d005649444d580470c8a0184429885b242625b4a41830b0ccd01b63e1808716a500fe216803f023e025c0b193c900da1a42043c613027d0216baf83828083010414c4083802a02fc025407f802a0212037d53b0872330a036c07f0149014e24d85e70125010605980b7011d007e00f84dc806f0e6caec819c8027086c105938900261d8c8954017804e1b4400c8013071e015c00882010336417400b800322de00dc41480410cd619442fc922d0ede235446888b9038e5dd49b287b701721a4a020c0030402004482e819b00ae0104315865518be1842020c201002241740cd804100ae18c438540418006010428898950c6219da020cc5f098d00de0d2860b0b0e1524413876b006e265cb9f84ce806f22dc0e3977526ca1edc05c8684802f0064009800b004e005c00180eb034a07f405986d1080a0e3c0d482ed025a166493682f52c86576c0e089490056494410389ab24ea011c347806110a62144909806d2b36520c52d989514b1005e0138019002620a4100801120ba066c02b8003006e0c1c60893c70412005a01bcf3b10520804008905d00ae2ae4a4888d9048a254403d837b05da16649368f30803b02cc4148d2330b61e5c30e865f292241449b480470121006e7df90e1047612d4aab906a8033004c00c800b004e007400d4017892a005cc39401d833608040d3801100ae000c0d6801d18661a946318c6718ba1574558401d8336015c00e869f02921a7462f861a803b015c054819b003a0d9c01b401d834a125400e403780ae616c97e8c46803b069461881fd0269006e009800b16ea0dc41c3801b004a009c00c800b26fa234492886d1003a26ac407401d820e0884c63832e8037002c626401792a2005a009d5c30036006400d93cb0026002c62340138036004c19284b3063a1014013801d001600dc0b88b750b56010434e855d0c35010636880b303820bd4b21926d0d5a00ac4a4925105320a5c02392a12d8a018201bc325004e006c2028041016607f424a987304be00dc0b3934f12921a3c950802b24a2227c14c88592b1d010618e922521761684001401d8966002c1928c5d18ce1a942ae80b303fa12549a2825f006e4d3c30e868f20264a82009c0270da212cc00d93cb080a0e3c0298827002601040058c5d140e319c50486a50ed2157405981fd092a128c12f803702ce2524125802b038e00741998131040d01066c38c250cfe0a146be4013804e4f2c00d8053104e1b442598405071e004c00589fb183e27f43448c230aba128c05981fd092a097c3b48949269e071c3e980408027009c005922509660c740378b75278e5c1c62887bf104e1b4400981fd01061a6c3538087039a1d04124895101aa12f2009d3ed025a209c36885e1129225549288249010e02cc12f803705ea1cbc10b824d1402004a043c2f70d3901be91288270da212cc18e81f90b560d840b08155021e064c53a887b092a04bc17b824880a74894029800b162e000a029c00b18c5006e9e580270036570c79092251e6101360c480bc8037489400184b31e42570c2f880ab03f2006c02480b3009a025405380c1015a0584153830b14c501360fc804d022e038406c8161066e04dc1c588ca809b16ac0fc8743009a0414072830b021501363a198951ce21574080404981de03a407398950235006e2f895c31e42082c05592252712205c00184b3063a1b4402484c7003604a491284c70b564e2440b800309663c843a182f7056614fa00dc1f900361a4c33b869706165a82024c1f9071e02cc24a801712a221b493683910306055c09681d4808302cc368926d2bb60bd44a4861d0cbe494446281b124e9009e01393cb0081009e01380252b860132020cc85004f01040558c9d019e20a4020839900a612fc0018027061e0e74469898f11aa22e43a18a1100de19b464a8049191a233463b989518fe) (ReplayFast.packedGroup 5 0xfc79d8405004603f492e812b241204e40f9820d00820c84cc1891f273e509c40380d302425324919827d015d010605a8209008d008e00b8307043a001401d8243002200f401f8405023e034c0378439087a4c0446681030902008c61c82610b7611dc6408025099a299c2739360807f00ec008803d002e0c1c001824300c25abc10e808f004e03f48c28bbb2412146c1068c110332082485382cd05924474bfb97bd2eb26462013c21d2d5e023c1218087007a047cb8b802701a64a7a01dd3c1002d00b60028f2721a609f40164039ad1a3ea47f69027036a0eea017c78f071e4d741e28d0d0fa21f5447488e30bf6190431f864503b221944b986b51f563fbc453802f008100b68729005206a3f0c03e908e80474a0c7e48096802f005c01180112d5e00b4904820d007500b60118011002e090c10e802d0466149c2949563208e42f49808e61313e48cc223402d8046047c2748003002e42ec0088fb1000a3fd40158243043610140698a67087242c498086c70da6196408190af0a6a48cc13e88888047005c0aa401d89360834029993b0cad005e11d83170436000c002801d00ae0804008819b2622067c97b80b7002e0134024802302be5952011c599090226fc07c401d9e76016411d821b043a000c002801d00ea0534016939b000210ec01c812b004601ec04182450de6002401f8045172a1b1c36d85632ca901163798fb31fee417c1cb90d6807f03f438987ff068e1334cdd805a804703f403a827d014e008c1f58173070500e600080590a4a62c4094807f06be00e402284291f8d00b679d8059003a01d404e823b062e0874001802d00a208ec001821d062e007479d805900ea0274016821b08720f6c1a6827d014e00fc138812700da04cc1c18325012e1ed4a0b845d08d226b201fc481029a01d4202849b014a13a405580252eaa068c72180bc805b01d479d842d0fd24ca4a8c802d069e276c2a88e26805b10b479d8075265201fc06e87e9021e0164138827d014e00b49648075013e00fc9e480bb2ec500b61a6848109360e0c0b680ab004a5334ba688d511b222d4441890905c60b7406f80bd04321c7c3a1948f28090076002928f003a4e6c0548f3b000a0074000939b00b208ec0018405006a00b409480458e860d7c01c804b0f1e10a47df402d80063cec0028077003a10ec1ed8001270a08ec18b821b080a176c10687131cfa4bdc3ff812d008a02ac01281f70346235446c88d1116a2424016404580e247ac8fe402da5ee02dc1c7928f000a09f404d91a5054a10fc16e84670102060424c82071f560a547d6401da51e000c00e802d0476087479d804500a3))) (q (ReplayFast.packedGroup 4 0x11bc22e805f00d6237c55b40138bce0572008c0130006041c00280772046587c120823b014261e400894ae8027004c00181550476090402e8001020e0164311827d069a001413880632d1a4784016803900361e3c00b9619005e02b406e4013800251a2007c0010126051c044400d8002007a004c27100620032003c323000200a426e8001800200840094001804200240008003047a3cec0d9801500a1000600480210d0e0004317827d02e24a0c0424001800a008c0048021047a0054003803d0c5e09f404a80030cea3cec02c834d0d0e1974202827102e2003c00084310576009400e80cd004e3564b6e92e50606065c1b44027a2de061c608804701661b44aed8d2305061664c8c802b0e665ad4021872103de5d5442b90810c460dd200ed2832d5e05c4a499303041a0e0c825918b25a20074905852a804b3ec485d90b10e6607ba011c15500430904004c00900260c7400440179f6a0194830401180b201dc01a961f010640940518fb28013005c3c28f3b080a09c4011803d00f2004401d87b1000a000c31c8233250606bc5b0824331a21964240875300aa596c341941700423f0480180c921f6016488f90e3217a00940048695311200ccac9830900d2009a01dc323002d008e3f68017802e000c183821d00765abc1218011007a) (q (ReplayFast.packedGroup 3 0x160078005001605540048a67000d00160aa800500121ec2000c0010031004e000808c802300041c3400f80026312006c001318d002600092ac800f000462540058d0e1372000c00d000251a400980050a960044001821d0026055412091ef0476001c3ae962f0eb65e9c274872500120964c9980011baa0d6c1b380070eba290cbe28bb0801300140088155047609048f78001020e001cbd3956301ae0024027800f01223a0c2f384dc8027055411d8001020e001c008818500b247bc00280d70012086c10e803901024a1c0038001030a0d34083805923de00b4b17827d0eba13a405890472ac6004c74180b908d6) (ReplayFast.packedGroup 1 0x93cb001e000c00080570022276c00690c50026176c8698fd3020e433c04c90d70012055411d832e8003003c002823b001a137400080370879)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38629 : (runProg 6 (evenMask 217) (s38629,get4 s38629 0) p38629).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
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
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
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
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h68 h76 h82 h84 h88 h90 h102 h108 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s38629 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3249 127),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u1 Z3 1)⟩,⟨(R u79 (R u76 Z785 76) 79),(R (R Z4279 u38 38) u102 102),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1815,(R Z5330 u90 90),Z1815,Z1815⟩,⟨(R u49 Z2522 49),Z5786,(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3455,(R (R Z7401 u24 24) u88 88),(R u65 Z239 65)⟩,⟨(R u82 Z1109 82),(R (R Z4612 u38 38) u102 102),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2030,Z5450,Z2030,Z2030⟩,⟨Z2690,(R Z5867 u126 126),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z441 65),Z3670,(R (R Z7546 u24 24) u88 88),(R u65 Z441 65)⟩,⟨Z1390,(R (R Z4829 u38 38) u102 102),Z1390,Z1390⟩,⟨Z2148,(R Z5566 u90 90),Z2148,Z2148⟩,⟨Z2886,(R (R Z6354 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨Z676,Z3828,(R Z7724 u108 108),Z676⟩,⟨(R (R Z1548 u90 90) u126 126),(R (R Z5093 u38 38) u102 102),(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨Z2326,(R Z5704 u126 126),Z2326,Z2326⟩,⟨(R u127 Z3063 127),Z6619,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3269 63),(R (R Z7082 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z917,(R Z4391 u90 90),Z917,Z917⟩,⟨Z1833,Z5359,Z1833,Z1833⟩,⟨(R u49 Z2544 49),(R (R Z5803 u38 38) u102 102),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z294,Z3525,(R (R Z7491 u24 24) u88 88),Z294⟩,⟨(R Z1180 u88 88),Z4680,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2064,Z5496,Z2064,Z2064⟩,⟨(R u113 Z2739 113),(R Z6007 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z492,Z3713,(R (R Z7562 u24 24) u88 88),Z492⟩,⟨(R u76 Z1439 76),(R (R Z4850 u38 38) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2172,(R Z5607 u126 126),Z2172,Z2172⟩,⟨(R u49 Z2932 49),(R (R Z6386 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z705,Z3863,(R Z7761 u108 108),Z705⟩,⟨(R Z1630 u24 24),Z5125,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2354,(R (R Z5721 u38 38) u102 102),Z2354,Z2354⟩,⟨Z3099,Z6695,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3320,(R Z7123 u108 108),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R Z4468 u126 126),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨(R Z1892 u38 38),(R (R Z5383 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2596 49),Z5819,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3586,(R (R Z7510 u24 24) u88 88),(R u79 Z335 79)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z4759 u38 38) u102 102),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2104,(R Z5526 u90 90),Z2104,Z2104⟩,⟨(R Z2802 u102 102),Z6079,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u79 Z550 79),Z3745,(R Z7638 u108 108),(R u79 Z550 79)⟩,⟨Z1492,(R (R Z4871 u38 38) u102 102),Z1492,Z1492⟩,⟨Z2215,Z5641,Z2215,Z2215⟩,⟨Z2977,Z6450,Z2977,Z2977⟩⟩,⟨⟨Z723,Z3885,Z7842,Z723⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5149,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2396 u102 102),(R Z5749 u126 126),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3137 63),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3375,(R (R Z7310 u24 24) u88 88),(R (R Z165 u12 12) u20 20)⟩,⟨Z1059,Z4568,Z1059,Z1059⟩,⟨Z1999,Z5413,Z1999,Z1999⟩,⟨Z2664,Z5843,Z2664,Z2664⟩⟩,⟨⟨Z383,Z3633,(R (R (R Z7526 u24 24) u88 88) u108 108),Z383⟩,⟨Z1311,Z4803,Z1311,Z1311⟩,⟨Z2131,(R Z5548 u90 90),Z2131,Z2131⟩,⟨(R u127 Z2847 127),(R Z6151 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z621 15),Z3774,Z7691,(R u15 Z621 15)⟩,⟨Z1510,Z4896,Z1510,Z1510⟩,⟨Z2253,(R Z5671 u126 126),Z2253,Z2253⟩,⟨(R (R Z3016 u90 90) u126 126),Z6547,(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z747 79),Z4140,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1787,Z5168,Z1787,Z1787⟩,⟨Z2477,Z5768,Z2477,Z2477⟩,⟨Z3199,(R (R Z6851 u68 68) u108 108),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3254 127),(R (R Z6958 u24 24) u88 88),(R u1 Z7 1)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z4311 u126 126),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1820,(R Z5334 u90 90),Z1820,Z1820⟩,⟨(R u113 Z2527 113),(R (R Z5791 u38 38) u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z250,Z3462,(R (R Z7405 u24 24) u88 88),Z250⟩,⟨(R u82 Z1119 82),(R (R (R Z4620 u38 38) u102 102) u126 126),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2038,Z5460,Z2038,Z2038⟩,⟨Z2694,(R Z5872 u126 126),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z450 65),Z3686,(R (R Z7550 u24 24) u88 88),(R u65 Z450 65)⟩,⟨Z1395,Z4835,Z1395,Z1395⟩,⟨Z2152,(R Z5573 u90 90),Z2152,Z2152⟩,⟨Z2897,(R (R Z6363 u24 24) u88 88),Z2897,Z2897⟩⟩,⟨⟨Z689,Z3832,Z7729,Z689⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5104 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2330,(R (R Z5708 u38 38) u102 102),Z2330,Z2330⟩,⟨Z3074,Z6638,Z3074,Z3074⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3273 63),(R (R Z7086 u24 24) u88 88),Z35⟩,⟨(R Z940 u20 20),(R Z4408 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1837,(R (R Z5364 u38 38) u102 102),Z1837,Z1837⟩,⟨(R u113 Z2568 113),(R (R Z5807 u38 38) u102 102),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3542,(R (R Z7498 u24 24) u88 88),(R Z298 u102 102)⟩,⟨Z1238,Z4700,Z1238,Z1238⟩,⟨Z2074,(R Z5510 u90 90),Z2074,Z2074⟩,⟨Z2750,(R Z6023 u68 68),Z2750,Z2750⟩⟩,⟨⟨Z503,Z3722,(R (R Z7566 u24 24) u88 88),Z503⟩,⟨Z1454,Z4856,Z1454,Z1454⟩,⟨Z2182,Z5614,Z2182,Z2182⟩,⟨(R u113 Z2947 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z710,Z3873,Z7768,Z710⟩,⟨(R Z1654 u88 88),(R (R Z5129 u38 38) u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2361,Z5728,Z2361,Z2361⟩,⟨Z3112,(R (R (R Z6734 u24 24) u68 68) u88 88),Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3326,(R Z7132 u108 108),(R u1 Z92 1)⟩,⟨Z1032,Z4488,Z1032,Z1032⟩,⟨Z1897,(R (R Z5387 u38 38) u102 102),Z1897,Z1897⟩,⟨(R u113 Z2621 113),Z5824,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3593,(R (R Z7514 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1289,Z4766,Z1289,Z1289⟩,⟨Z2109,(R (R (R Z5533 u38 38) u90 90) u102 102),Z2109,Z2109⟩,⟨Z2806,Z6091,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z557 79),Z3758,Z7642,(R u79 Z557 79)⟩,⟨Z1497,(R (R (R Z4875 u38 38) u102 102) u126 126),Z1497,Z1497⟩,⟨Z2235,(R Z5651 u126 126),Z2235,Z2235⟩,⟨Z2984,Z6483,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z731 15),(R Z3996 u90 90),(R Z7848 u108 108),(R u15 Z731 15)⟩,⟨(R Z1735 u38 38),Z5153,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2401,(R (R Z5754 u38 38) u102 102),Z2401,Z2401⟩,⟨(R u127 Z3164 127),(R Z6818 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3393,(R (R Z7314 u24 24) u88 88),(R u1 Z200 1)⟩,⟨(R Z1071 u81 81),(R (R Z4589 u38 38) u102 102),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2004,(R Z5419 u90 90),Z2004,Z2004⟩,⟨(R Z2672 u20 20),(R Z5849 u126 126),(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3641,(R (R Z7530 u24 24) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1349,(R Z4814 u90 90),Z1349,Z1349⟩,⟨Z2136,(R (R (R Z5553 u38 38) u90 90) u102 102),Z2136,Z2136⟩,⟨Z2855,(R (R Z6238 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z634 15),Z3797,Z7696,(R u15 Z634 15)⟩,⟨Z1514,Z4901,Z1514,Z1514⟩,⟨Z2263,(R (R Z5676 u38 38) u102 102),Z2263,Z2263⟩,⟨(R u63 Z3024 63),Z6562,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4156 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1796,Z5178,Z1796,Z1796⟩,⟨Z2495,Z5772,Z2495,Z2495⟩,⟨Z3203,(R (R Z6877 u68 68) u108 108),Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 Z3260 127),Z6991,(R u1 Z15 1)⟩,⟨(R u79 Z793 79),(R Z4372 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1825,Z5341,Z1825,Z1825⟩,⟨(R u113 Z2532 113),(R (R (R Z5795 u38 38) u102 102) u126 126),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3500,(R (R Z7409 u24 24) u88 88),(R Z272 u38 38)⟩,⟨(R Z1126 u88 88),Z4644,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2048,(R (R Z5474 u38 38) u102 102),Z2048,Z2048⟩,⟨(R u49 Z2713 49),(R (R (R Z5974 u24 24) u68 68) u88 88),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z465,Z3691,(R (R Z7554 u24 24) u88 88),Z465⟩,⟨(R (R Z1418 u12 12) u20 20),(R (R Z4840 u38 38) u102 102),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2156,(R (R Z5585 u90 90) u126 126),Z2156,Z2156⟩,⟨(R Z2907 u88 88),(R (R Z6371 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z693,Z3848,Z7747,Z693⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5108 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2343,Z5713,Z2343,Z2343⟩,⟨Z3086,(R Z6655 u108 108),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3297 127),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u1 Z40 1)⟩,⟨(R u84 Z950 84),Z4424,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1850,Z5371,Z1850,Z1850⟩,⟨(R u113 Z2572 113),(R (R Z5811 u38 38) u102 102),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3557,(R (R Z7502 u24 24) u88 88),(R u15 Z305 15)⟩,⟨Z1254,Z4716,Z1254,Z1254⟩,⟨(R Z2078 u102 102),(R Z5514 u90 90),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z2764,(R (R Z6046 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u15 Z525 15),Z3727,(R Z7583 u108 108),(R u15 Z525 15)⟩,⟨Z1465,Z4861,Z1465,Z1465⟩,⟨(R Z2186 u108 108),(R (R Z5621 u38 38) u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2956 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z715,Z3877,(R Z7790 u108 108),Z715⟩,⟨Z1659,Z5138,Z1659,Z1659⟩,⟨(R Z2370 u38 38),Z5736,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3121 u108 108),(R (R (R Z6794 u24 24) u68 68) u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3341,Z7159,(R u65 Z128 65)⟩,⟨Z1046,(R Z4512 u126 126),Z1046,Z1046⟩,⟨Z1917,Z5397,Z1917,Z1917⟩,⟨(R u113 Z2632 113),(R Z5831 u126 126),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z354,Z3614,(R (R Z7518 u24 24) u88 88),Z354⟩,⟨Z1295,Z4787,Z1295,Z1295⟩,⟨Z2115,(R Z5539 u90 90),Z2115,Z2115⟩,⟨(R u63 Z2815 63),(R (R Z6114 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z3762,Z7651,(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1502,Z4884,Z1502,Z1502⟩,⟨(R Z2240 u108 108),Z5656,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2990,Z6518,Z2990,Z2990⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4016 u38 38) u102 102),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1759 u102 102),(R (R Z5157 u38 38) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5758 u38 38) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3182,(R Z6828 u68 68),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3412,(R (R Z7318 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1076,(R (R Z4595 u38 38) u102 102),Z1076,Z1076⟩,⟨Z2010,(R Z5423 u90 90),Z2010,Z2010⟩,⟨(R u84 Z2680 84),(R Z5856 u126 126),(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨Z406,Z3647,(R (R (R Z7534 u24 24) u88 88) u108 108),Z406⟩,⟨Z1364,(R Z4819 u90 90),Z1364,Z1364⟩,⟨Z2140,(R (R (R Z5557 u38 38) u90 90) u102 102),Z2140,Z2140⟩,⟨Z2870,(R (R Z6295 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z648 79),Z3811,Z7714,(R u79 Z648 79)⟩,⟨Z1518,Z5077,Z1518,Z1518⟩,⟨(R Z2267 u12 12),Z5683,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u127 Z3045 127),Z6579,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4172,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1800,(R Z5192 u126 126),Z1800,Z1800⟩,⟨Z2504,Z5777,Z2504,Z2504⟩,⟨(R u63 Z3237 63),(R (R Z6932 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3265 63),Z7019,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4385 u38 38) u90 90) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1829,Z5353,Z1829,Z1829⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z5799 u38 38) u102 102),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩⟩,⟨⟨Z284,Z3517,Z7450,Z284⟩,⟨(R Z1154 u24 24),Z4660,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2052 u38 38),(R (R Z5478 u38 38) u102 102),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u113 Z2731 113),(R Z5991 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3699,(R (R (R Z7558 u24 24) u88 88) u108 108),(R Z483 u12 12)⟩,⟨(R u84 Z1429 84),Z4846,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2168,Z5601,Z2168,Z2168⟩,⟨(R Z2911 u88 88),(R (R Z6378 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z697,Z3859,Z7757,Z697⟩,⟨Z1606,(R (R Z5114 u90 90) u126 126),Z1606,Z1606⟩,⟨Z2348,(R (R Z5717 u38 38) u102 102),Z2348,Z2348⟩,⟨Z3092,(R Z6675 u108 108),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z3316 u126 126),(R (R Z7094 u24 24) u88 88),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z969 u81 81),Z4448,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z1868 u68 68) u108 108),Z5378,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R (R Z5815 u38 38) u102 102) u126 126),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3575,(R (R Z7506 u24 24) u88 88),(R u15 Z320 15)⟩,⟨Z1274,(R Z4732 u126 126),Z1274,Z1274⟩,⟨(R Z2082 u102 102),(R Z5521 u90 90),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2783,Z6063,Z2783,Z2783⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3735,Z7634,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1471,(R Z4867 u126 126),Z1471,Z1471⟩,⟨Z2192,Z5634,Z2192,Z2192⟩,⟨Z2966,(R (R Z6400 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨Z719,Z3881,(R Z7833 u108 108),Z719⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5144,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2378,Z5741,Z2378,Z2378⟩,⟨(R u63 Z3125 63),(R (R (R Z6798 u24 24) u68 68) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨Z148,Z3357,(R (R Z7293 u24 24) u88 88),Z148⟩,⟨Z1052,Z4547,Z1052,Z1052⟩,⟨(R Z1922 u102 102),Z5404,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2636 113),(R Z5836 u126 126),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z366,Z3618,(R (R Z7522 u24 24) u88 88),Z366⟩,⟨Z1304,Z4793,Z1304,Z1304⟩,⟨Z2122,(R Z5544 u90 90),Z2122,Z2122⟩,⟨(R u127 Z2837 127),Z6135,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z3767,Z7677,(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1506,Z4890,Z1506,Z1506⟩,⟨Z2245,(R (R Z5663 u38 38) u102 102),Z2245,Z2245⟩,⟨(R Z3012 u126 126),Z6530,(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R u79 Z743 79),Z4040,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1763 u102 102),(R (R Z5161 u38 38) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5762,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3195,(R Z6835 u68 68),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3420,(R Z7365 u108 108),(R u65 Z232 65)⟩,⟨Z1096,(R (R Z4607 u38 38) u102 102),Z1096,Z1096⟩,⟨Z2025,Z5439,Z2025,Z2025⟩,⟨Z2685,Z5860,Z2685,Z2685⟩⟩,⟨⟨(R u1 Z426 1),Z3663,(R (R (R Z7541 u24 24) u88 88) u108 108),(R u1 Z426 1)⟩,⟨Z1381,(R (R Z4825 u90 90) u126 126),Z1381,Z1381⟩,⟨Z2144,(R Z5561 u90 90),Z2144,Z2144⟩,⟨(R Z2882 u24 24),Z6315,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u79 Z659 79),Z3817,Z7719,(R u79 Z659 79)⟩,⟨Z1529,(R Z5088 u90 90),Z1529,Z1529⟩,⟨Z2317,Z5694,Z2317,Z2317⟩,⟨(R u127 Z3056 127),Z6595,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4188 u126 126),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1811,(R Z5326 u126 126),Z1811,Z1811⟩,⟨(R u49 Z2511 49),Z5781,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3242 63),(R (R Z6949 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3250 127),(R (R Z6955 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),(R (R Z4280 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1817,(R (R (R Z5331 u38 38) u90 90) u102 102),Z1817,Z1817⟩,⟨(R u49 Z2524 49),(R Z5788 u126 126),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z244,Z3456,(R (R Z7402 u24 24) u88 88),Z244⟩,⟨Z1110,(R (R Z4616 u38 38) u102 102),Z1110,Z1110⟩,⟨Z2035,(R Z5453 u126 126),Z2035,Z2035⟩,⟨(R u84 Z2691 84),Z5869,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u65 Z446 65),Z3680,(R (R (R Z7547 u24 24) u88 88) u108 108),(R u65 Z446 65)⟩,⟨Z1392,Z4831,Z1392,Z1392⟩,⟨Z2149,(R Z5568 u90 90),Z2149,Z2149⟩,⟨Z2888,(R (R Z6357 u24 24) u88 88),Z2888,Z2888⟩⟩,⟨⟨Z680,Z3829,(R Z7725 u108 108),Z680⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z5101 u126 126),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨Z2327,Z5705,Z2327,Z2327⟩,⟨Z3068,Z6623,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3270 63),(R (R Z7083 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z934,(R Z4392 u90 90),Z934,Z934⟩,⟨Z1834,Z5361,Z1834,Z1834⟩,⟨(R u49 Z2546 49),(R (R Z5804 u38 38) u102 102),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3531,(R (R Z7494 u24 24) u88 88),(R Z295 u102 102)⟩,⟨Z1181,Z4688,Z1181,Z1181⟩,⟨Z2065,Z5504,Z2065,Z2065⟩,⟨(R u113 Z2743 113),(R (R Z6011 u68 68) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u76 Z496 76),Z3716,(R (R Z7563 u24 24) u88 88),(R u76 Z496 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z4851,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2179,(R (R Z5608 u38 38) u102 102),Z2179,Z2179⟩,⟨(R u113 Z2940 113),(R (R Z6387 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z706,Z3864,(R Z7762 u108 108),Z706⟩,⟨(R Z1631 u24 24),(R Z5126 u126 126),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2355,(R (R Z5722 u38 38) u102 102),Z2355,Z2355⟩,⟨Z3101,Z6703,Z3101,Z3101⟩⟩⟩,⟨⟨⟨Z88,Z3322,Z7124,Z88⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u88 88),Z4472,(R (R u84 (R Z1021 u68 68) 84) u88 88),(R (R u84 (R Z1021 u68 68) 84) u88 88)⟩,⟨(R Z1893 u38 38),(R (R Z5384 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2597 49),Z5821,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3587,(R (R Z7511 u24 24) u88 88),(R u79 Z340 79)⟩,⟨(R (R Z1285 u81 81) u90 90),Z4762,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2105,(R Z5528 u90 90),Z2105,Z2105⟩,⟨(R (R Z2803 u102 102) u126 126),(R Z6083 u108 108),(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z551 79),Z3746,Z7639,(R u79 Z551 79)⟩,⟨Z1494,(R (R Z4872 u38 38) u102 102),Z1494,Z1494⟩,⟨Z2229,Z5647,Z2229,Z2229⟩,⟨Z2978,Z6455,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z726 15),Z3886,(R Z7843 u108 108),(R u15 Z726 15)⟩,⟨Z1712,Z5150,Z1712,Z1712⟩,⟨(R (R Z2398 u102 102) u126 126),Z5750,(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨(R u63 Z3140 63),(R (R (R Z6803 u24 24) u68 68) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3378,(R (R Z7311 u24 24) u88 88),(R (R Z166 u12 12) u20 20)⟩,⟨Z1063,Z4576,Z1063,Z1063⟩,⟨Z2001,(R Z5414 u126 126),Z2001,Z2001⟩,⟨Z2668,Z5844,Z2668,Z2668⟩⟩,⟨⟨Z394,Z3635,(R (R Z7527 u24 24) u88 88),Z394⟩,⟨(R Z1314 u18 18),(R (R Z4804 u38 38) u102 102),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2133,(R (R Z5550 u90 90) u126 126),Z2133,Z2133⟩,⟨(R u127 Z2849 127),Z6155,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z622 15),Z3793,(R Z7692 u108 108),(R u15 Z622 15)⟩,⟨Z1511,(R Z4897 u126 126),Z1511,Z1511⟩,⟨Z2254,(R (R Z5672 u38 38) u102 102),Z2254,Z2254⟩,⟨(R (R Z3017 u90 90) u126 126),(R Z6551 u108 108),(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z748 79),Z4152,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1788,Z5174,Z1788,Z1788⟩,⟨Z2478,Z5769,Z2478,Z2478⟩,⟨Z3200,(R Z6855 u68 68),Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3256 127),Z6986,(R u1 Z8 1)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z4312 u126 126),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1821,(R Z5336 u90 90),Z1821,Z1821⟩,⟨(R u113 Z2528 113),(R (R Z5792 u38 38) u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z258,Z3465,(R (R (R Z7406 u24 24) u88 88) u108 108),Z258⟩,⟨(R u82 Z1120 82),Z4628,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2039,Z5461,Z2039,Z2039⟩,⟨Z2700,(R Z5954 u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z452 65),Z3688,(R (R Z7551 u24 24) u88 88),(R u65 Z452 65)⟩,⟨Z1398,Z4836,Z1398,Z1398⟩,⟨Z2153,(R (R Z5576 u90 90) u126 126),Z2153,Z2153⟩,⟨Z2899,(R (R Z6364 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨Z690,Z3842,Z7731,Z690⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5105 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2331,Z5710,Z2331,Z2331⟩,⟨Z3079,Z6639,Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 Z3274 63),(R (R Z7087 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R Z941 u20 20),(R (R Z4417 u90 90) u126 126),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1838,Z5366,Z1838,Z1838⟩,⟨(R u113 Z2569 113),(R (R Z5808 u38 38) u102 102),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3543,(R (R Z7499 u24 24) u88 88),(R Z299 u102 102)⟩,⟨Z1241,Z4704,Z1241,Z1241⟩,⟨Z2075,(R Z5511 u90 90),Z2075,Z2075⟩,⟨Z2753,Z6031,Z2753,Z2753⟩⟩,⟨⟨(R Z510 u90 90),Z3724,Z7567,(R Z510 u90 90)⟩,⟨Z1455,Z4857,Z1455,Z1455⟩,⟨(R Z2183 u108 108),Z5615,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2952 113),(R (R Z6391 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z711,Z3874,(R Z7777 u108 108),Z711⟩,⟨Z1655,Z5134,Z1655,Z1655⟩,⟨Z2364,Z5729,Z2364,Z2364⟩,⟨(R Z3118 u108 108),(R (R (R Z6765 u24 24) u68 68) u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3328,Z7133,(R u1 Z104 1)⟩,⟨Z1037,Z4492,Z1037,Z1037⟩,⟨Z1911,(R (R Z5388 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u113 Z2622 113),Z5826,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3595,(R (R Z7515 u24 24) u88 88),(R u79 Z346 79)⟩,⟨Z1291,(R Z4767 u126 126),Z1291,Z1291⟩,⟨Z2110,(R Z5534 u90 90),Z2110,Z2110⟩,⟨(R u63 Z2808 63),Z6095,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u76 Z594 76),Z3759,Z7643,(R u76 Z594 76)⟩,⟨Z1499,Z4881,Z1499,Z1499⟩,⟨(R Z2236 u108 108),(R Z5652 u126 126),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2986,Z6495,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z732 15),Z4000,Z7850,(R u15 Z732 15)⟩,⟨Z1736,Z5154,Z1736,Z1736⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5755 u38 38) u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3165 127),(R Z6819 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3395,(R (R (R Z7315 u24 24) u88 88) u108 108),(R u1 Z201 1)⟩,⟨(R Z1072 u81 81),(R (R Z4591 u38 38) u102 102),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2006,(R Z5420 u90 90),Z2006,Z2006⟩,⟨(R Z2673 u20 20),(R Z5852 u126 126),(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R Z403 u88 88),Z3642,(R (R Z7531 u24 24) u88 88),(R Z403 u88 88)⟩,⟨Z1350,(R Z4815 u90 90),Z1350,Z1350⟩,⟨Z2137,(R (R (R Z5554 u38 38) u90 90) u102 102),Z2137,Z2137⟩,⟨Z2859,Z6259,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z645 79),Z3799,Z7697,(R u79 Z645 79)⟩,⟨Z1515,(R Z4902 u126 126),Z1515,Z1515⟩,⟨(R Z2264 u12 12),(R (R Z5677 u38 38) u102 102),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u63 Z3025 63),Z6563,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4160,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1797,Z5179,Z1797,Z1797⟩,⟨(R Z2501 u108 108),(R Z5773 u126 126),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u63 Z3232 63),(R Z6882 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3261 127),Z6998,(R u1 Z18 1)⟩,⟨(R u79 Z794 79),(R Z4376 u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1826,Z5348,Z1826,Z1826⟩,⟨(R u113 Z2534 113),(R (R Z5796 u38 38) u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z275,Z3501,(R (R Z7410 u24 24) u88 88),Z275⟩,⟨Z1129,(R Z4648 u126 126),Z1129,Z1129⟩,⟨Z2049,(R (R Z5475 u38 38) u102 102),Z2049,Z2049⟩,⟨(R u49 Z2718 49),(R (R (R Z5975 u24 24) u68 68) u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z476,Z3692,(R (R Z7555 u24 24) u88 88),Z476⟩,⟨(R u84 Z1425 84),Z4842,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2160,Z5595,Z2160,Z2160⟩,⟨(R Z2908 u88 88),(R (R Z6373 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z694,Z3849,(R Z7749 u108 108),Z694⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5109 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2344,Z5714,Z2344,Z2344⟩,⟨Z3087,Z6659,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3298 127),(R (R Z7091 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u84 Z951 84),Z4432,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1856,(R Z5372 u126 126),Z1856,Z1856⟩,⟨(R u113 Z2573 113),(R (R Z5812 u38 38) u102 102),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3563,(R (R Z7503 u24 24) u88 88),(R u15 Z308 15)⟩,⟨Z1259,(R Z4720 u126 126),Z1259,Z1259⟩,⟨(R Z2079 u102 102),(R Z5517 u90 90),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z2768,(R (R Z6047 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u15 Z529 15),Z3729,Z7584,(R u15 Z529 15)⟩,⟨Z1467,Z4862,Z1467,Z1467⟩,⟨(R Z2188 u108 108),(R (R Z5622 u38 38) u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2958 113),(R (R Z6395 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z716,Z3878,Z7793,Z716⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5139 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2371,(R Z5737 u126 126),Z2371,Z2371⟩,⟨(R Z3122 u108 108),(R (R (R Z6795 u24 24) u68 68) u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3351,Z7162,(R u65 Z129 65)⟩,⟨Z1048,(R (R Z4517 u38 38) u102 102),Z1048,Z1048⟩,⟨(R Z1918 u102 102),Z5399,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2633 113),Z5833,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z357,Z3615,(R (R Z7519 u24 24) u88 88),Z357⟩,⟨Z1298,Z4788,Z1298,Z1298⟩,⟨Z2116,(R (R Z5541 u90 90) u126 126),Z2116,Z2116⟩,⟨(R u63 Z2823 63),(R (R Z6115 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3763,(R Z7655 u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1503,Z4885,Z1503,Z1503⟩,⟨Z2241,Z5659,Z2241,Z2241⟩,⟨Z2991,Z6522,Z2991,Z2991⟩⟩,⟨⟨(R u15 Z739 15),Z4020,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1760 u102 102),(R (R Z5158 u38 38) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5759 u38 38) u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3185,(R Z6829 u68 68),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3413,(R (R Z7319 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z1084,(R (R Z4596 u38 38) u102 102),Z1084,Z1084⟩,⟨Z2015,(R Z5427 u90 90),Z2015,Z2015⟩,⟨(R u84 Z2682 84),Z5857,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u1 Z408 1),Z3649,(R (R Z7536 u24 24) u88 88),(R u1 Z408 1)⟩,⟨Z1366,(R Z4820 u90 90),Z1366,Z1366⟩,⟨Z2141,(R (R (R (R Z5558 u38 38) u90 90) u102 102) u126 126),Z2141,Z2141⟩,⟨Z2871,Z6306,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z656 79),Z3813,Z7715,(R u79 Z656 79)⟩,⟨Z1519,Z5078,Z1519,Z1519⟩,⟨(R Z2268 u12 12),Z5689,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u127 Z3049 127),(R Z6583 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z758,Z4176,Z758,Z758⟩,⟨Z1801,(R Z5313 u90 90),Z1801,Z1801⟩,⟨(R Z2505 u108 108),(R Z5778 u126 126),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3238 63),(R (R Z6946 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3266 63),Z7020,(R u65 Z23 65)⟩,⟨(R u84 (R u82 Z902 82) 84),(R (R (R Z4387 u38 38) u90 90) u102 102),(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨Z1830,(R (R Z5354 u38 38) u102 102),Z1830,Z1830⟩,⟨Z2541,(R (R Z5800 u38 38) u102 102),Z2541,Z2541⟩⟩,⟨⟨Z285,Z3519,(R Z7463 u108 108),Z285⟩,⟨(R Z1176 u88 88),Z4668,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2061,(R (R Z5479 u38 38) u102 102),Z2061,Z2061⟩,⟨(R u113 Z2732 113),(R Z5995 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z484,Z3701,(R (R (R Z7559 u24 24) u88 88) u108 108),Z484⟩,⟨(R u76 Z1430 76),Z4847,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2169,Z5602,Z2169,Z2169⟩,⟨Z2912,(R (R Z6379 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨Z702,Z3860,Z7758,Z702⟩,⟨(R Z1627 u24 24),Z5116,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2349,(R (R Z5718 u38 38) u102 102),Z2349,Z2349⟩,⟨Z3093,(R Z6679 u108 108),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3317,(R Z7102 u108 108),(R u65 Z68 65)⟩,⟨(R u84 (R u82 Z998 82) 84),Z4456,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R (R Z1869 u68 68) u108 108),Z5380,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R (R Z5816 u38 38) u102 102) u126 126),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3578,(R (R (R Z7507 u24 24) u88 88) u108 108),(R u79 Z328 79)⟩,⟨Z1277,(R Z4754 u90 90),Z1277,Z1277⟩,⟨Z2083,(R Z5522 u90 90),Z2083,Z2083⟩,⟨Z2792,Z6067,Z2792,Z2792⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3739,Z7635,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1478,(R (R Z4868 u38 38) u102 102),Z1478,Z1478⟩,⟨Z2193,Z5636,Z2193,Z2193⟩,⟨Z2969,Z6410,Z2969,Z2969⟩⟩,⟨⟨Z720,Z3882,(R Z7835 u108 108),Z720⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5146,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2381,(R Z5746 u126 126),Z2381,Z2381⟩,⟨(R u63 Z3126 63),(R (R (R Z6799 u24 24) u68 68) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨Z154,Z3359,(R (R Z7307 u24 24) u88 88),Z154⟩,⟨Z1053,(R Z4551 u126 126),Z1053,Z1053⟩,⟨Z1923,Z5406,Z1923,Z1923⟩,⟨Z2645,Z5839,Z2645,Z2645⟩⟩,⟨⟨(R Z377 u24 24),Z3619,(R (R Z7523 u24 24) u88 88),(R Z377 u24 24)⟩,⟨Z1307,Z4795,Z1307,Z1307⟩,⟨Z2125,(R Z5545 u90 90),Z2125,Z2125⟩,⟨(R u127 Z2840 127),Z6139,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z618,Z3769,(R Z7681 u108 108),Z618⟩,⟨Z1507,Z4892,Z1507,Z1507⟩,⟨Z2247,Z5665,Z2247,Z2247⟩,⟨(R (R Z3013 u90 90) u126 126),Z6535,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z744 79),Z4044,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,(R (R Z5162 u38 38) u102 102),Z1765,Z1765⟩,⟨Z2454,Z5763,Z2454,Z2454⟩,⟨Z3196,(R Z6836 u68 68),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3451,(R Z7389 u108 108),(R u65 Z233 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z4608 u38 38) u102 102),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2027,Z5440,Z2027,Z2027⟩,⟨(R u84 Z2686 84),(R Z5861 u126 126),(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3665,(R (R Z7542 u24 24) u88 88),(R u65 Z434 65)⟩,⟨Z1382,Z4826,Z1382,Z1382⟩,⟨Z2145,(R Z5562 u90 90),Z2145,Z2145⟩,⟨(R Z2883 u24 24),Z6323,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z660 79),Z3823,Z7721,(R u79 Z660 79)⟩,⟨Z1534,Z5089,Z1534,Z1534⟩,⟨Z2318,Z5695,Z2318,Z2318⟩,⟨(R u127 Z3057 127),Z6603,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4265,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1812,(R Z5327 u90 90),Z1812,Z1812⟩,⟨(R u49 Z2514 49),(R Z5782 u126 126),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3244 63),(R (R Z6950 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3252 127),(R (R Z6956 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z787 79),Z4308,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1818,(R Z5332 u90 90),Z1818,Z1818⟩,⟨(R u113 Z2525 113),(R (R Z5789 u38 38) u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z247,Z3458,(R (R Z7403 u24 24) u88 88),Z247⟩,⟨Z1111,(R (R (R Z4617 u38 38) u102 102) u126 126),Z1111,Z1111⟩,⟨Z2036,(R (R Z5455 u38 38) u102 102),Z2036,Z2036⟩,⟨(R u84 Z2692 84),(R Z5870 u126 126),(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨(R u65 Z447 65),Z3683,(R (R Z7548 u24 24) u88 88),(R u65 Z447 65)⟩,⟨Z1393,Z4832,Z1393,Z1393⟩,⟨Z2150,(R Z5569 u90 90),Z2150,Z2150⟩,⟨Z2891,(R (R Z6358 u24 24) u88 88),Z2891,Z2891⟩⟩,⟨⟨Z682,Z3830,(R Z7726 u108 108),Z682⟩,⟨(R (R Z1551 u90 90) u126 126),(R Z5102 u90 90),(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨Z2328,(R Z5706 u126 126),Z2328,Z2328⟩,⟨Z3071,Z6631,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3271 63),(R (R Z7084 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z935,(R Z4396 u90 90),Z935,Z935⟩,⟨Z1835,(R Z5362 u126 126),Z1835,Z1835⟩,⟨(R u49 Z2547 49),(R (R Z5805 u38 38) u102 102),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3536,(R (R Z7495 u24 24) u88 88),(R Z296 u102 102)⟩,⟨Z1235,(R Z4692 u126 126),Z1235,Z1235⟩,⟨Z2066,(R Z5505 u126 126),Z2066,Z2066⟩,⟨(R u113 Z2744 113),(R Z6015 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u76 Z498 76),Z3718,(R (R Z7564 u24 24) u88 88),(R u76 Z498 76)⟩,⟨Z1447,Z4853,Z1447,Z1447⟩,⟨Z2180,Z5610,Z2180,Z2180⟩,⟨(R u113 Z2943 113),(R (R Z6388 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z708,Z3866,Z7765,Z708⟩,⟨Z1645,Z5127,Z1645,Z1645⟩,⟨Z2358,(R (R Z5723 u38 38) u102 102),Z2358,Z2358⟩,⟨Z3108,Z6710,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3324,Z7127,(R u1 Z90 1)⟩,⟨Z1023,(R (R Z4480 u38 38) u102 102),Z1023,Z1023⟩,⟨(R Z1894 u38 38),(R (R Z5385 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2598 49),(R Z5822 u126 126),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3589,(R (R Z7512 u24 24) u88 88),(R u79 Z341 79)⟩,⟨(R (R Z1286 u81 81) u90 90),Z4764,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2107,(R (R Z5531 u90 90) u126 126),Z2107,Z2107⟩,⟨(R (R Z2804 u102 102) u126 126),Z6087,(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z555 79),Z3747,Z7640,(R u79 Z555 79)⟩,⟨Z1495,(R (R Z4873 u38 38) u102 102),Z1495,Z1495⟩,⟨Z2230,Z5648,Z2230,Z2230⟩,⟨Z2980,Z6459,Z2980,Z2980⟩⟩,⟨⟨(R u15 Z728 15),Z3934,(R Z7845 u108 108),(R u15 Z728 15)⟩,⟨(R Z1733 u38 38),Z5151,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2399 u102 102) u126 126),(R Z5752 u126 126),(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨(R u127 Z3162 127),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3380,(R (R Z7312 u24 24) u88 88),(R (R Z167 u12 12) u20 20)⟩,⟨Z1064,Z4584,Z1064,Z1064⟩,⟨Z2002,Z5415,Z2002,Z2002⟩,⟨(R Z2670 u20 20),Z5847,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3637,(R (R Z7528 u24 24) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1341,(R Z4812 u126 126),Z1341,Z1341⟩,⟨Z2134,(R (R (R Z5551 u38 38) u90 90) u102 102),Z2134,Z2134⟩,⟨(R u127 Z2850 127),Z6159,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z630 15),Z3794,Z7693,(R u15 Z630 15)⟩,⟨Z1512,Z4899,Z1512,Z1512⟩,⟨Z2256,(R (R Z5673 u38 38) u102 102),Z2256,Z2256⟩,⟨Z3018,Z6555,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4153 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1789,Z5176,Z1789,Z1789⟩,⟨Z2479,Z5770,Z2479,Z2479⟩,⟨Z3201,(R (R Z6864 u68 68) u108 108),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3257 127),(R Z6987 u108 108),(R u1 Z9 1)⟩,⟨(R u79 (R u76 Z791 76) 79),(R (R Z4336 u38 38) u102 102),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1822,(R Z5337 u90 90),Z1822,Z1822⟩,⟨(R u113 Z2530 113),(R (R Z5793 u38 38) u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z261,Z3467,(R (R Z7407 u24 24) u88 88),Z261⟩,⟨(R u82 Z1121 82),Z4636,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2040,(R (R Z5464 u38 38) u102 102),Z2040,Z2040⟩,⟨(R u49 Z2706 49),(R Z5955 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z455,Z3689,(R (R (R Z7552 u24 24) u88 88) u108 108),Z455⟩,⟨Z1401,(R Z4837 u126 126),Z1401,Z1401⟩,⟨Z2154,(R Z5581 u90 90),Z2154,Z2154⟩,⟨Z2902,(R (R Z6367 u24 24) u88 88),Z2902,Z2902⟩⟩,⟨⟨Z691,Z3843,(R Z7736 u108 108),Z691⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5106 u38 38) u90 90) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2339,Z5711,Z2339,Z2339⟩,⟨Z3080,Z6643,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3295 127),(R (R Z7088 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u84 Z948 84),(R (R Z4419 u90 90) u126 126),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1845,Z5367,Z1845,Z1845⟩,⟨(R u113 Z2570 113),(R (R Z5809 u38 38) u102 102),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z300,Z3553,(R (R Z7500 u24 24) u88 88),Z300⟩,⟨Z1242,(R Z4708 u126 126),Z1242,Z1242⟩,⟨Z2076,(R (R (R Z5512 u38 38) u90 90) u102 102),Z2076,Z2076⟩,⟨Z2755,Z6042,Z2755,Z2755⟩⟩,⟨⟨Z512,Z3725,Z7571,Z512⟩,⟨Z1456,(R Z4858 u126 126),Z1456,Z1456⟩,⟨(R Z2184 u108 108),(R (R Z5617 u38 38) u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2953 113),(R (R Z6392 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z712,Z3875,Z7778,Z712⟩,⟨(R Z1656 u88 88),Z5136,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2367,Z5732,Z2367,Z2367⟩,⟨Z3119,(R (R (R Z6779 u24 24) u68 68) u88 88),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3331,Z7136,(R u65 Z126 65)⟩,⟨Z1038,Z4496,Z1038,Z1038⟩,⟨Z1912,(R (R (R Z5389 u38 38) u102 102) u126 126),Z1912,Z1912⟩,⟨(R u113 Z2623 113),Z5828,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z349,Z3596,(R (R Z7516 u24 24) u88 88),Z349⟩,⟨Z1292,(R Z4785 u90 90),Z1292,Z1292⟩,⟨Z2112,(R Z5535 u90 90),Z2112,Z2112⟩,⟨(R u63 Z2811 63),Z6098,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u76 Z603 76),Z3760,Z7646,(R u76 Z603 76)⟩,⟨Z1500,(R Z4882 u126 126),Z1500,Z1500⟩,⟨(R Z2237 u108 108),Z5653,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2987,Z6507,Z2987,Z2987⟩⟩,⟨⟨(R u15 Z734 15),Z4004,Z7852,(R u15 Z734 15)⟩,⟨(R Z1737 u38 38),Z5155,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5756 u38 38) u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3166 127),(R Z6820 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3397,(R (R Z7316 u24 24) u88 88),(R u1 Z211 1)⟩,⟨(R Z1074 u81 81),(R (R Z4592 u38 38) u102 102),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2007,(R Z5421 u90 90),Z2007,Z2007⟩,⟨Z2678,Z5853,Z2678,Z2678⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3644,(R (R Z7532 u24 24) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1351,(R Z4816 u90 90),Z1351,Z1351⟩,⟨Z2138,(R (R (R Z5555 u38 38) u90 90) u102 102),Z2138,Z2138⟩,⟨Z2860,Z6283,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z646 79),Z3800,Z7701,(R u79 Z646 79)⟩,⟨Z1516,(R Z4903 u126 126),Z1516,Z1516⟩,⟨(R Z2265 u12 12),(R (R Z5678 u38 38) u102 102),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u63 Z3031 63),Z6566,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4164,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1798,Z5188,Z1798,Z1798⟩,⟨(R Z2502 u108 108),Z5774,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u63 Z3234 63),(R (R Z6887 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3263 127),Z7002,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4381 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1827,Z5350,Z1827,Z1827⟩,⟨(R u113 Z2535 113),(R (R Z5797 u38 38) u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z276,Z3505,Z7423,Z276⟩,⟨Z1141,Z4652,Z1141,Z1141⟩,⟨Z2050,(R (R Z5476 u38 38) u102 102),Z2050,Z2050⟩,⟨(R u49 Z2719 49),(R Z5986 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z478,Z3696,(R (R Z7556 u24 24) u88 88),Z478⟩,⟨(R u76 Z1426 76),Z4843,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2162,Z5598,Z2162,Z2162⟩,⟨(R Z2909 u88 88),(R (R Z6374 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z695,Z3854,(R Z7754 u108 108),Z695⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5111 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2345,Z5715,Z2345,Z2345⟩,⟨Z3088,Z6663,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3299 127),(R (R Z7092 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u84 Z952 84),(R (R Z4436 u38 38) u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1865 u108 108),(R (R Z5373 u38 38) u102 102),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R (R Z5813 u38 38) u102 102) u126 126),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3566,(R (R Z7504 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1260,Z4724,Z1260,Z1260⟩,⟨(R Z2080 u102 102),(R Z5518 u90 90),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R Z2776 u38 38),Z6054,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u15 Z530 15),Z3732,Z7617,(R u15 Z530 15)⟩,⟨Z1468,Z4864,Z1468,Z1468⟩,⟨Z2189,(R (R Z5623 u38 38) u102 102),Z2189,Z2189⟩,⟨Z2961,(R (R Z6398 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨Z717,Z3879,Z7795,Z717⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5141,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2374 u38 38),Z5738,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R Z3123 u108 108),(R (R (R Z6796 u24 24) u68 68) u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3352,(R Z7163 u108 108),(R u65 Z130 65)⟩,⟨Z1049,(R (R Z4519 u38 38) u102 102),Z1049,Z1049⟩,⟨(R Z1919 u102 102),Z5401,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2634 113),(R Z5834 u126 126),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z360,Z3616,(R (R Z7520 u24 24) u88 88),Z360⟩,⟨Z1300,(R (R Z4790 u38 38) u102 102),Z1300,Z1300⟩,⟨Z2119,(R (R (R Z5542 u38 38) u90 90) u102 102),Z2119,Z2119⟩,⟨(R u63 Z2826 63),Z6119,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z3764,Z7672,(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1504,Z4887,Z1504,Z1504⟩,⟨Z2243,Z5661,Z2243,Z2243⟩,⟨Z2994,Z6523,Z2994,Z2994⟩⟩,⟨⟨(R u15 Z741 15),Z4028,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1761 u102 102),(R (R Z5159 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z5760 u38 38) u102 102) u126 126),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3188,(R Z6830 u68 68),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3417,Z7344,(R u65 Z226 65)⟩,⟨Z1085,(R (R Z4600 u38 38) u102 102),Z1085,Z1085⟩,⟨Z2016,(R (R Z5430 u90 90) u126 126),Z2016,Z2016⟩,⟨(R u84 Z2683 84),Z5858,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u1 Z414 1),Z3651,(R (R Z7537 u24 24) u88 88),(R u1 Z414 1)⟩,⟨Z1371,(R Z4822 u90 90),Z1371,Z1371⟩,⟨Z2142,(R Z5559 u90 90),Z2142,Z2142⟩,⟨Z2880,Z6310,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z657 79),Z3814,Z7717,(R u79 Z657 79)⟩,⟨Z1520,(R (R Z5079 u38 38) u102 102),Z1520,Z1520⟩,⟨Z2295,(R Z5692 u126 126),Z2295,Z2295⟩,⟨(R u127 Z3050 127),Z6587,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4180,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1808,(R (R Z5318 u38 38) u102 102),Z1808,Z1808⟩,⟨(R u49 Z2509 49),Z5779,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3239 63),(R (R Z6947 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3267 63),(R (R Z7054 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u84 (R u82 Z903 82) 84),(R (R (R Z4388 u38 38) u90 90) u102 102),(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨Z1831,Z5356,Z1831,Z1831⟩,⟨(R u49 Z2542 49),(R (R (R Z5801 u38 38) u102 102) u126 126),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z287,Z3521,(R (R Z7489 u24 24) u88 88),Z287⟩,⟨(R Z1177 u88 88),(R Z4672 u126 126),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2062,(R (R (R Z5480 u38 38) u102 102) u126 126),Z2062,Z2062⟩,⟨(R u113 Z2733 113),(R Z5999 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u76 Z486 76),Z3703,(R (R (R Z7560 u24 24) u88 88) u108 108),(R u76 Z486 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z4848 u126 126),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2170,Z5604,Z2170,Z2170⟩,⟨(R u49 Z2920 49),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z703,Z3861,(R Z7759 u108 108),Z703⟩,⟨(R Z1628 u24 24),(R (R Z5118 u38 38) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2351,(R (R Z5719 u38 38) u102 102),Z2351,Z2351⟩,⟨Z3094,(R Z6683 u108 108),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3318,Z7103,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z4460,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5381 u126 126),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2594,Z5817,Z2594,Z2594⟩⟩,⟨⟨(R u79 Z331 79),Z3579,(R (R Z7508 u24 24) u88 88),(R u79 Z331 79)⟩,⟨Z1280,Z4757,Z1280,Z1280⟩,⟨Z2084,(R (R (R Z5523 u38 38) u90 90) u102 102),Z2084,Z2084⟩,⟨(R (R Z2800 u102 102) u126 126),Z6071,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3742,Z7636,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1479,(R (R Z4869 u38 38) u102 102),Z1479,Z1479⟩,⟨Z2212,Z5638,Z2212,Z2212⟩,⟨Z2972,Z6423,Z2972,Z2972⟩⟩,⟨⟨Z721,Z3883,(R Z7836 u108 108),Z721⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5147 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2387,Z5747,Z2387,Z2387⟩,⟨(R u63 Z3127 63),(R (R (R Z6800 u24 24) u68 68) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3372,(R (R Z7308 u24 24) u88 88),(R (R Z162 u12 12) u20 20)⟩,⟨Z1057,(R (R Z4556 u38 38) u102 102),Z1057,Z1057⟩,⟨Z1977,(R Z5407 u126 126),Z1977,Z1977⟩,⟨Z2647,Z5841,Z2647,Z2647⟩⟩,⟨⟨(R Z378 u24 24),Z3620,(R (R Z7524 u24 24) u88 88),(R Z378 u24 24)⟩,⟨(R Z1309 u18 18),Z4797,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2128,(R Z5546 u90 90),Z2128,Z2128⟩,⟨(R u127 Z2841 127),Z6143,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z619 15),Z3771,Z7687,(R u15 Z619 15)⟩,⟨Z1508,(R Z4893 u126 126),Z1508,Z1508⟩,⟨Z2248,Z5668,Z2248,Z2248⟩,⟨(R (R Z3014 u90 90) u126 126),Z6539,(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4048 u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1770,(R (R Z5163 u38 38) u102 102),Z1770,Z1770⟩,⟨Z2465,Z5764,Z2465,Z2465⟩,⟨Z3197,(R Z6838 u68 68),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3452,(R (R Z7399 u24 24) u88 88),(R u65 Z237 65)⟩,⟨(R u82 Z1107 82),(R (R Z4609 u38 38) u102 102),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2028,(R Z5442 u126 126),Z2028,Z2028⟩,⟨Z2687,Z5864,Z2687,Z2687⟩⟩,⟨⟨(R u65 Z437 65),Z3666,(R (R Z7543 u24 24) u88 88),(R u65 Z437 65)⟩,⟨Z1388,Z4827,Z1388,Z1388⟩,⟨Z2146,(R Z5563 u90 90),Z2146,Z2146⟩,⟨(R Z2884 u24 24),Z6326,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z669,Z3826,Z7722,Z669⟩,⟨Z1540,Z5091,Z1540,Z1540⟩,⟨Z2319,(R Z5697 u126 126),Z2319,Z2319⟩,⟨(R u127 Z3061 127),(R Z6611 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4267,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1813,(R Z5328 u90 90),Z1813,Z1813⟩,⟨(R u49 Z2515 49),Z5784,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3247 63),(R (R Z6952 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3253 127),(R (R Z6957 u24 24) u88 88),(R u1 Z6 1)⟩,⟨(R u79 Z788 79),(R Z4309 u126 126),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1819,(R Z5333 u90 90),Z1819,Z1819⟩,⟨(R u113 Z2526 113),(R (R Z5790 u38 38) u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z249,Z3460,(R (R Z7404 u24 24) u88 88),Z249⟩,⟨Z1112,(R (R (R Z4619 u38 38) u102 102) u126 126),Z1112,Z1112⟩,⟨Z2037,Z5458,Z2037,Z2037⟩,⟨(R u84 Z2693 84),(R Z5871 u126 126),(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u65 Z449 65),Z3684,(R (R Z7549 u24 24) u88 88),(R u65 Z449 65)⟩,⟨Z1394,Z4834,Z1394,Z1394⟩,⟨Z2151,(R (R Z5571 u90 90) u126 126),Z2151,Z2151⟩,⟨Z2896,(R (R Z6362 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨Z688,Z3831,Z7727,Z688⟩,⟨(R (R Z1552 u90 90) u126 126),(R Z5103 u90 90),(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨Z2329,(R Z5707 u126 126),Z2329,Z2329⟩,⟨Z3073,(R Z6635 u108 108),Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u63 Z3272 63),(R (R Z7085 u24 24) u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z938 u20 20),(R Z4400 u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1836,Z5363,Z1836,Z1836⟩,⟨(R u49 Z2549 49),(R (R (R Z5806 u38 38) u102 102) u126 126),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3540,(R (R (R Z7496 u24 24) u88 88) u108 108),(R Z297 u102 102)⟩,⟨Z1236,Z4696,Z1236,Z1236⟩,⟨Z2073,Z5506,Z2073,Z2073⟩,⟨(R u113 Z2745 113),(R Z6019 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u76 Z500 76),Z3719,(R (R Z7565 u24 24) u88 88),(R u76 Z500 76)⟩,⟨Z1452,Z4855,Z1452,Z1452⟩,⟨Z2181,Z5613,Z2181,Z2181⟩,⟨(R u113 Z2946 113),(R (R Z6389 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z709,Z3868,Z7767,Z709⟩,⟨(R Z1653 u88 88),Z5128,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2360,(R (R (R Z5724 u38 38) u102 102) u126 126),Z2360,Z2360⟩,⟨Z3110,(R (R (R Z6717 u24 24) u68 68) u88 88),Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3325,Z7131,(R u1 Z91 1)⟩,⟨Z1025,Z4484,Z1025,Z1025⟩,⟨(R Z1896 u38 38),(R (R Z5386 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2610 49),Z5823,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3591,(R (R Z7513 u24 24) u88 88),(R u79 Z343 79)⟩,⟨(R Z1287 u81 81),Z4765,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2108,(R Z5532 u90 90),Z2108,Z2108⟩,⟨(R (R Z2805 u102 102) u126 126),Z6090,(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z556 79),Z3756,Z7641,(R u79 Z556 79)⟩,⟨Z1496,(R (R Z4874 u38 38) u102 102),Z1496,Z1496⟩,⟨Z2231,Z5650,Z2231,Z2231⟩,⟨Z2981,(R Z6475 u108 108),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z730 15),Z3980,(R Z7847 u108 108),(R u15 Z730 15)⟩,⟨(R Z1734 u38 38),Z5152,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2400 u102 102) u126 126),(R (R Z5753 u38 38) u102 102),(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨(R u127 Z3163 127),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z194,Z3392,(R (R Z7313 u24 24) u88 88),Z194⟩,⟨(R Z1070 u81 81),(R Z4588 u126 126),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2003,(R Z5417 u126 126),Z2003,Z2003⟩,⟨(R Z2671 u20 20),Z5848,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R Z401 u68 68),Z3639,(R (R Z7529 u24 24) u88 88),(R Z401 u68 68)⟩,⟨Z1343,(R Z4813 u90 90),Z1343,Z1343⟩,⟨Z2135,(R (R (R Z5552 u38 38) u90 90) u102 102),Z2135,Z2135⟩,⟨(R u127 Z2852 127),Z6163,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z631 15),Z3795,Z7694,(R u15 Z631 15)⟩,⟨Z1513,(R Z4900 u126 126),Z1513,Z1513⟩,⟨Z2259,(R (R Z5674 u38 38) u102 102),Z2259,Z2259⟩,⟨(R u63 Z3019 63),Z6559,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4155 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1791,(R Z5177 u126 126),Z1791,Z1791⟩,⟨Z2494,Z5771,Z2494,Z2494⟩,⟨Z3202,(R (R Z6875 u68 68) u108 108),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3259 127),Z6988,(R u1 Z12 1)⟩,⟨(R u79 Z792 79),Z4356,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1823,(R (R Z5339 u90 90) u126 126),Z1823,Z1823⟩,⟨(R u113 Z2531 113),(R (R Z5794 u38 38) u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3498,(R (R Z7408 u24 24) u88 88),(R Z270 u38 38)⟩,⟨Z1122,Z4640,Z1122,Z1122⟩,⟨Z2047,Z5465,Z2047,Z2047⟩,⟨(R u49 Z2707 49),(R Z5959 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z459,Z3690,(R (R Z7553 u24 24) u88 88),Z459⟩,⟨Z1407,Z4838,Z1407,Z1407⟩,⟨Z2155,(R (R Z5583 u90 90) u126 126),Z2155,Z2155⟩,⟨Z2906,(R (R Z6370 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨Z692,Z3847,Z7740,Z692⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5107 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2342,Z5712,Z2342,Z2342⟩,⟨Z3085,Z6647,Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3296 127),(R (R Z7089 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R u84 Z949 84),(R (R Z4420 u90 90) u126 126),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1847,Z5369,Z1847,Z1847⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R (R Z5810 u38 38) u102 102) u126 126),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3555,(R (R Z7501 u24 24) u88 88),(R u15 Z302 15)⟩,⟨Z1248,Z4712,Z1248,Z1248⟩,⟨(R Z2077 u102 102),(R Z5513 u90 90),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2757,Z6043,Z2757,Z2757⟩⟩,⟨⟨(R u15 Z524 15),Z3726,Z7581,(R u15 Z524 15)⟩,⟨Z1464,(R (R Z4859 u38 38) u102 102),Z1464,Z1464⟩,⟨(R Z2185 u108 108),(R (R Z5618 u38 38) u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2955 113),(R (R Z6393 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z714,Z3876,(R Z7788 u108 108),Z714⟩,⟨(R Z1657 u88 88),(R Z5137 u126 126),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2369 u38 38),Z5733,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R Z3120 u108 108),(R (R (R Z6793 u24 24) u68 68) u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3335,(R Z7158 u108 108),(R u65 Z127 65)⟩,⟨Z1044,Z4500,Z1044,Z1044⟩,⟨Z1913,Z5393,Z1913,Z1913⟩,⟨(R u113 Z2624 113),Z5830,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z353,Z3613,(R (R (R Z7517 u24 24) u88 88) u108 108),Z353⟩,⟨Z1294,Z4786,Z1294,Z1294⟩,⟨Z2113,(R Z5538 u90 90),Z2113,Z2113⟩,⟨(R u63 Z2814 63),Z6111,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z3761,(R Z7647 u108 108),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1501,Z4883,Z1501,Z1501⟩,⟨(R Z2238 u108 108),(R (R Z5654 u38 38) u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2989,(R Z6515 u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z735 15),Z4012,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1753,(R Z5156 u126 126),Z1753,Z1753⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5757 u38 38) u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3175 u126 126),(R (R Z6824 u68 68) u108 108),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3399,(R (R Z7317 u24 24) u88 88),(R u1 Z213 1)⟩,⟨(R Z1075 u81 81),(R (R Z4593 u38 38) u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2009,(R (R (R Z5422 u38 38) u90 90) u102 102),Z2009,Z2009⟩,⟨Z2679,Z5855,Z2679,Z2679⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3645,(R (R Z7533 u24 24) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨Z1363,(R (R (R Z4817 u38 38) u90 90) u102 102),Z1363,Z1363⟩,⟨Z2139,(R (R (R Z5556 u38 38) u90 90) u102 102),Z2139,Z2139⟩,⟨Z2862,(R (R Z6294 u24 24) u88 88),Z2862,Z2862⟩⟩,⟨⟨(R u79 Z647 79),Z3810,(R Z7713 u108 108),(R u79 Z647 79)⟩,⟨Z1517,(R Z5074 u90 90),Z1517,Z1517⟩,⟨(R Z2266 u12 12),(R (R (R Z5679 u38 38) u102 102) u126 126),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u63 Z3037 63),Z6571,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4168,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1799,(R Z5189 u126 126),Z1799,Z1799⟩,⟨(R Z2503 u108 108),Z5775,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3235 63),(R (R Z6918 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3264,Z7006,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4384 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1828,Z5352,Z1828,Z1828⟩,⟨(R u113 Z2537 113),(R (R Z5798 u38 38) u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z281,Z3506,Z7445,Z281⟩,⟨(R Z1153 u24 24),Z4656,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2051 u38 38),(R (R Z5477 u38 38) u102 102),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u113 Z2727 113),(R Z5987 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3697,(R (R (R Z7557 u24 24) u88 88) u108 108),(R Z481 u12 12)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z4845,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2167,(R (R Z5599 u38 38) u102 102),Z2167,Z2167⟩,⟨(R Z2910 u88 88),(R (R Z6375 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z696,Z3858,Z7755,Z696⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5112 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2347,(R Z5716 u126 126),Z2347,Z2347⟩,⟨Z3091,Z6667,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3300 127),(R (R Z7093 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R u84 Z953 84),Z4444,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R (R Z1866 u68 68) u108 108),Z5376,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2575 113),(R (R Z5814 u38 38) u102 102),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3572,(R (R Z7505 u24 24) u88 88),(R u15 Z314 15)⟩,⟨Z1273,(R Z4728 u126 126),Z1273,Z1273⟩,⟨Z2081,(R (R Z5520 u90 90) u126 126),Z2081,Z2081⟩,⟨(R Z2778 u38 38),Z6062,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u15 Z531 15),Z3733,Z7633,(R u15 Z531 15)⟩,⟨Z1470,Z4866,Z1470,Z1470⟩,⟨Z2191,Z5628,Z2191,Z2191⟩,⟨Z2965,(R (R Z6399 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z718,Z3880,(R Z7824 u108 108),Z718⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5143,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2375,Z5739,Z2375,Z2375⟩,⟨Z3124,(R (R (R Z6797 u24 24) u68 68) u88 88),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3353,Z7169,(R Z139 u68 68)⟩,⟨Z1051,(R (R Z4520 u38 38) u102 102),Z1051,Z1051⟩,⟨(R Z1920 u102 102),(R Z5402 u126 126),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2635 113),Z5835,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z364,Z3617,(R (R Z7521 u24 24) u88 88),Z364⟩,⟨Z1301,Z4792,Z1301,Z1301⟩,⟨Z2121,(R Z5543 u90 90),Z2121,Z2121⟩,⟨(R u127 Z2834 127),Z6131,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z3765,(R Z7673 u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1505,(R Z4888 u126 126),Z1505,Z1505⟩,⟨Z2244,(R Z5662 u126 126),Z2244,Z2244⟩,⟨Z3005,Z6526,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z742 79),Z4036,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1762,(R (R Z5160 u38 38) u102 102),Z1762,Z1762⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5761,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3194,(R (R Z6834 u68 68) u108 108),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3418,Z7349,(R u65 Z227 65)⟩,⟨Z1086,(R (R Z4604 u38 38) u102 102),Z1086,Z1086⟩,⟨Z2024,(R (R Z5434 u38 38) u102 102),Z2024,Z2024⟩,⟨Z2684,(R Z5859 u126 126),Z2684,Z2684⟩⟩,⟨⟨(R u1 Z415 1),Z3661,(R (R Z7538 u24 24) u88 88),(R u1 Z415 1)⟩,⟨Z1376,(R Z4823 u90 90),Z1376,Z1376⟩,⟨Z2143,(R Z5560 u90 90),Z2143,Z2143⟩,⟨(R Z2881 u24 24),Z6311,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z658 79),Z3816,(R Z7718 u108 108),(R u79 Z658 79)⟩,⟨Z1528,(R Z5087 u126 126),Z1528,Z1528⟩,⟨Z2300,Z5693,Z2300,Z2300⟩,⟨(R u127 Z3051 127),Z6591,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4184,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1809,Z5323,Z1809,Z1809⟩,⟨(R u49 Z2510 49),Z5780,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3241 63),(R (R Z6948 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3268 63),(R (R Z7068 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R Z4389 u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨Z1832,Z5357,Z1832,Z1832⟩,⟨(R u49 Z2543 49),(R (R Z5802 u38 38) u102 102),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z290,Z3524,(R (R Z7490 u24 24) u88 88),Z290⟩,⟨(R Z1179 u88 88),Z4676,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2063,Z5486,Z2063,Z2063⟩,⟨(R u113 Z2738 113),(R Z6003 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u76 Z489 76),Z3708,(R (R Z7561 u24 24) u88 88),(R u76 Z489 76)⟩,⟨(R u84 Z1438 84),Z4849,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2171,Z5605,Z2171,Z2171⟩,⟨(R u49 Z2921 49),(R (R (R Z6383 u24 24) u88 88) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z704,Z3862,(R Z7760 u108 108),Z704⟩,⟨Z1629,Z5123,Z1629,Z1629⟩,⟨Z2352,(R (R Z5720 u38 38) u102 102),Z2352,Z2352⟩,⟨Z3096,Z6691,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3319,Z7118,(R u65 Z70 65)⟩,⟨(R u84 Z1005 84),Z4464,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1871,(R (R Z5382 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u49 Z2595 49),Z5818,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3581,(R (R Z7509 u24 24) u88 88),(R u79 Z334 79)⟩,⟨(R (R Z1282 u81 81) u90 90),Z4758,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2099,(R Z5525 u90 90),Z2099,Z2099⟩,⟨(R Z2801 u126 126),Z6075,(R Z2801 u126 126),(R Z2801 u126 126)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3743,Z7637,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1481,(R (R Z4870 u38 38) u102 102),Z1481,Z1481⟩,⟨Z2214,Z5640,Z2214,Z2214⟩,⟨Z2976,Z6443,Z2976,Z2976⟩⟩,⟨⟨Z722,Z3884,Z7839,Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5148 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2395 u102 102) u126 126),Z5748,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u63 Z3128 63),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3373,(R (R Z7309 u24 24) u88 88),(R Z164 u20 20)⟩,⟨Z1058,Z4564,Z1058,Z1058⟩,⟨Z1978,(R Z5411 u126 126),Z1978,Z1978⟩,⟨Z2652,(R Z5842 u126 126),Z2652,Z2652⟩⟩,⟨⟨(R Z379 u24 24),Z3632,(R (R Z7525 u24 24) u88 88),(R Z379 u24 24)⟩,⟨(R Z1310 u18 18),(R Z4798 u126 126),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2130,(R Z5547 u90 90),Z2130,Z2130⟩,⟨(R u127 Z2846 127),Z6147,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z620 15),Z3773,Z7688,(R u15 Z620 15)⟩,⟨Z1509,Z4894,Z1509,Z1509⟩,⟨Z2250,Z5669,Z2250,Z2250⟩,⟨(R Z3015 u90 90),Z6543,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4136 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1786,(R (R (R Z5164 u38 38) u102 102) u126 126),Z1786,Z1786⟩,⟨Z2475,Z5766,Z2475,Z2475⟩,⟨Z3198,(R (R Z6843 u68 68) u108 108),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3454,(R (R Z7400 u24 24) u88 88),(R u65 Z238 65)⟩,⟨(R u82 Z1108 82),(R (R Z4611 u38 38) u102 102),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2029,(R (R Z5445 u38 38) u102 102),Z2029,Z2029⟩,⟨(R u84 Z2688 84),Z5866,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u65 Z440 65),Z3668,(R (R Z7545 u24 24) u88 88),(R u65 Z440 65)⟩,⟨Z1389,Z4828,Z1389,Z1389⟩,⟨Z2147,(R (R Z5565 u90 90) u126 126),Z2147,Z2147⟩,⟨(R Z2885 u24 24),(R (R Z6350 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z671,Z3827,(R Z7723 u108 108),Z671⟩,⟨(R Z1547 u90 90),Z5092,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2321,Z5702,Z2321,Z2321⟩,⟨(R u127 Z3062 127),Z6615,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4268,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1814,(R Z5329 u90 90),Z1814,Z1814⟩,⟨(R u49 Z2518 49),(R Z5785 u126 126),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3248 127),(R (R Z6953 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38629 ok38629)
