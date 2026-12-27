import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s21590 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 113259361976336) (lf 90117) (lf 90117)) (node (lf 6509830161) (lf 1099000914021089292) (lf 6509830161) (lf 6509830161)) (lf 1728595) (lf 113643749955258445950943320)) (node (node (lf 13624500363) (lf 138548666662936) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260750) (lf 1564780) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 68725718605853) (lf 2056431)) (node (node (lf 14161207443) (lf 117659958689846) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393259) (lf 114360215797796) (lf 138001394393259) (lf 138001394393259)) (lf 1892455) (lf 3522847)) (node (node (lf 14698111123) (lf 138552290541646) (lf 14698111123) (lf 14698111123)) (node (lf 15570960520) (lf 990895279363031100) (lf 15570960520) (lf 15570960520)) (lf 62129856946257) (lf 3277145))) (node (node (node (lf 2483134469) (lf 117657408552976) (lf 2483134469) (lf 2483134469)) (node (lf 160535408844804) (lf 12819185706) (lf 160535408844804) (lf 160535408844804)) (lf 14832787605) (lf 2056315)) (node (node (lf 10537279629) (lf 105563585773596) (lf 10537279629) (lf 10537279629)) (node (lf 133053390700723) (lf 828737101985349640) (lf 133053390700723) (lf 133053390700723)) (lf 15101304989) (lf 8658034785)) (node (node (lf 10537312389) (lf 117661569302606) (lf 10537312389) (lf 10537312389)) (node (lf 139101174472891) (lf 11945787440) (lf 139101174472891) (lf 139101174472891)) (lf 1908841) (lf 3326251)) (node (node (lf 103914386186389) (lf 8043744292016778559552) (lf 103914386186389) (lf 103914386186389)) (node (lf 129206509461643) (lf 884824) (lf 129206509461643) (lf 129206509461643)) (lf 1153054011731804368) (lf 3342691))) (node (node (node (lf 11208302727) (lf 8043744265628499492880) (lf 11208302727) (lf 11208302727)) (node (lf 126456052375686) (lf 14966734898) (lf 126456052375686) (lf 126456052375686)) (lf 1108007568553853078) (lf 68727732084845)) (node (node (lf 13892722831) (lf 7084369465202851627036) (lf 13892722831) (lf 13892722831)) (node (lf 7010591510958326464662) (lf 846753699786522636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 106390194929471084095537184) (lf 3187075)) (node (node (lf 7896026202252887867526) (lf 105564793733166) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35738222010417) (lf 14764703792) (lf 35738222010417) (lf 35738222010417)) (lf 7315742763) (lf 3350935)) (node (node (lf 8117414157133615890572) (lf 8855419053356566134862) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 114912858300615) (lf 2007157) (lf 3539313))) (node (node (node (lf 10268778631) (lf 131951596797976) (lf 10268778631) (lf 10268778631)) (node (lf 12684976269) (lf 13556768842) (lf 12684976269) (lf 12684976269)) (lf 138003542139091) (lf 1153060609606975676)) (node (node (lf 88520417976457) (lf 113261375242286) (lf 88520417976457) (lf 88520417976457)) (node (lf 105565532897432) (lf 828743699055116308) (lf 105565532897432) (lf 105565532897432)) (lf 1990885) (lf 3293453)) (node (node (lf 6789122479188201341064) (lf 105565330604086) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1468220762757849094) (lf 108863999754296) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 7584211023) (lf 3408207)) (node (node (lf 1826971) (lf 9150666047623862812768) (lf 1826971) (lf 1826971)) (lf 1513271052884099088) (lf 16712130791) (lf 3359103)))) (node (node (node (node (lf 1106053) (lf 136349106503696) (lf 1106053) (lf 1106053)) (node (lf 12953329821) (lf 9932890132) (lf 12953329821) (lf 12953329821)) (lf 12470512453668972421138) (lf 136905775554793)) (node (node (lf 15944059559941) (lf 9298023787849274884120) (lf 15944059559941) (lf 15944059559941)) (node (lf 62125695688721) (lf 16375513183) (lf 62125695688721) (lf 62125695688721)) (lf 15101305051) (lf 2023647)) (node (node (lf 7748434236364146507923) (lf 105565599039546) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029098) (lf 11140792358) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7986798663) (lf 3260709)) (node (node (lf 8043618171440365453450) (lf 138552827412566) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1486246157188972619) (lf 13288276038) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 70926084186161) (lf 3490139))) (node (node (node (lf 11074084997) (lf 138548129792016) (lf 11074084997) (lf 11074084997)) (node (lf 30239724199943) (lf 1564720) (lf 30239724199943) (lf 30239724199943)) (lf 14765670548) (lf 8255135803)) (node (node (lf 1155205) (lf 123155772080156) (lf 1155205) (lf 1155205)) (node (lf 1499191) (lf 101164197019656) (lf 1499191) (lf 1499191)) (lf 16980353181) (lf 8657838145)) (node (node (lf 3691192343) (lf 123159664394326) (lf 3691192343) (lf 3691192343)) (node (lf 16980123837) (lf 1098979471933243440) (lf 16980123837) (lf 16980123837)) (lf 1621357445551800420) (lf 3162419)) (node (node (lf 88521223348365) (lf 9298122889031309770816) (lf 88521223348365) (lf 88521223348365)) (node (lf 14832722061) (lf 120953527566424) (lf 14832722061) (lf 14832722061)) (lf 7852679219) (lf 3309929))) (node (node (node (lf 11208417415) (lf 9150666003643397701648) (lf 11208417415) (lf 11208417415)) (node (lf 1342130966965346314) (lf 122607895248952) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 66526426882073) (lf 68727329235005)) (node (node (lf 13892706439) (lf 8855301932278463594524) (lf 13892706439) (lf 13892706439)) (node (lf 9076653868811560468630) (lf 76973062094860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1013431976714698912) (lf 3293443)) (node (node (lf 48929945329673) (lf 131953073193006) (lf 48929945329673) (lf 48929945329673)) (node (lf 96718788228421268019740704) (lf 127550328864816) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16846250187) (lf 3473729)) (node (node (lf 778273) (lf 9150593980134220103758) (lf 778273) (lf 778273)) (lf 131405532717199) (lf 16712114419) (lf 3309941))) (node (node (node (lf 684626317392527492) (lf 7895990173451506008088) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12617859212) (lf 14966980688) (lf 12617859212) (lf 12617859212)) (lf 138003407855819) (lf 1153060609204125884)) (node (node (lf 936828446616682632) (lf 1490998) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1116998273120780440) (lf 990873288056373268) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 133056612319460) (lf 3522833)) (node (node (lf 828750302635278472) (lf 138550679928886) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 15503843527) (lf 12348915768) (lf 15503843527) (lf 15503843527)) (lf 16175194347) (lf 3178833)) (node (node (lf 1564815) (lf 12818907144) (lf 1564815) (lf 1564815)) (lf 14027448465) (lf 16577880247) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 7895990169053459496976) (lf 1204359) (lf 1204359)) (node (lf 15100813465) (lf 122605479493652) (lf 15100813465) (lf 15100813465)) (lf 16309248211) (lf 141303956283577)) (node (node (lf 1206980094170578948) (lf 9150512885654113337368) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 63225878437907) (lf 1099000919389798492) (lf 63225878437907) (lf 63225878437907)) (lf 14832853149) (lf 1827007)) (node (node (lf 1243006692703223812) (lf 136351925076026) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1548349) (lf 11408900138) (lf 1548349) (lf 1548349)) (lf 15638257863) (lf 3211559)) (node (node (lf 51129237020685) (lf 131956428636256) (lf 51129237020685) (lf 51129237020685)) (node (lf 14698537163) (lf 13959364688) (lf 14698537163) (lf 14698537163)) (lf 111225898279995991998988336) (lf 3408225))) (node (node (node (lf 1105927) (lf 8265006115321614434320) (lf 1105927) (lf 1105927)) (node (lf 1324114368627269638) (lf 122609505796144) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 1761367) (lf 16980598971)) (node (node (lf 3154255887) (lf 7600842270470639566876) (lf 3154255887) (lf 3154255887)) (node (lf 65424767508503) (lf 114358336749576) (lf 65424767508503) (lf 65424767508503)) (lf 778327) (lf 17249050817)) (node (node (lf 10268893319) (lf 123159932829786) (lf 10268893319) (lf 10268893319)) (node (lf 516155) (lf 1044938474622779440) (lf 516155) (lf 516155)) (lf 16712016103) (lf 3424567)) (node (node (lf 103914386137229) (lf 9150666030031676768320) (lf 103914386137229) (lf 103914386137229)) (lf 120960239353996) (lf 16443662547) (lf 3260781))) (node (node (node (lf 1122313) (lf 8855139800492854706200) (lf 1122313) (lf 1122313)) (node (lf 12550758539) (lf 14966816828) (lf 12550758539) (lf 12550758539)) (lf 1549304248486510616) (lf 114852675792889672121417788)) (node (node (lf 26939175837705) (lf 8265069172313467502620) (lf 26939175837705) (lf 26939175837705)) (node (lf 66524279136281) (lf 846753701665669132) (lf 66524279136281) (lf 66524279136281)) (lf 843877) (lf 3227913)) (node (node (lf 84628054252200188107210760) (lf 9150449847353957941294) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1153027620231151800) (lf 1099005860212703280) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 68727060930667) (lf 3162439)) (node (node (lf 1319067) (lf 8265123247394833252438) (lf 1319067) (lf 1319067)) (lf 8781650092566125265038) (lf 16712114405) (lf 3449251))) (node (node (node (lf 9597722763) (lf 102264782405656) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349415) (lf 778328) (lf 26941189349415) (lf 26941189349415)) (lf 9224371956933029675210) (lf 909407)) (node (node (lf 3422724115) (lf 1753174) (lf 3422724115) (lf 3422724115)) (node (lf 33539064422427) (lf 9932832788) (lf 33539064422427) (lf 33539064422427)) (lf 7047258149) (lf 3293461)) (node (node (lf 6107144219) (lf 113262583201856) (lf 6107144219) (lf 6107144219)) (node (lf 1035945575865442438) (lf 108864268189756) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16040943823) (lf 3162451)) (node (node (lf 2214830105) (lf 1099000913752653832) (lf 2214830105) (lf 2214830105)) (lf 123709085573265) (lf 9150697582724241866934) (lf 83572547584016)))) (node (node (node (node (lf 872488965) (lf 100065222246416) (lf 872488965) (lf 872488965)) (node (lf 8265006124671490523280) (lf 1099000915631702052) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 133605092909203) (lf 1153058410315284664)) (node (node (lf 10537246859) (lf 9150666008041444212760) (lf 10537246859) (lf 10537246859)) (node (lf 133603213631667) (lf 6936606350433440595976) (lf 133603213631667) (lf 133603213631667)) (lf 1843421) (lf 8658067569)) (node (node (lf 10537312403) (lf 123158187999296) (lf 10537312403) (lf 10537312403)) (node (lf 68723839311901) (lf 11409227818) (lf 68723839311901) (lf 68723839311901)) (lf 16577781959) (lf 3162411)) (node (node (lf 85837127663781805736280076) (lf 7896134310629814681664) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14698504331) (lf 134154378182736) (lf 14698504331) (lf 14698504331)) (lf 1153054011731804368) (lf 3514795))) (node (node (node (lf 2617434119) (lf 8043708236831480463376) (lf 2617434119) (lf 2617434119)) (node (lf 127005875298439) (lf 7248535600) (lf 127005875298439) (lf 127005875298439)) (lf 103367511432038939215052822) (lf 16846250171)) (node (node (lf 5301985295) (lf 117658213859356) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669491) (lf 666609713886167052) (lf 135802102669491) (lf 135802102669491)) (lf 1827031) (lf 17248952545)) (node (node (lf 14429642899) (lf 136355548954736) (lf 14429642899) (lf 14429642899)) (node (lf 1564859) (lf 13556596784) (lf 1564859) (lf 1564859)) (lf 1117024664621465828) (lf 3359035)) (node (node (lf 8117288054694580748428) (lf 8855401038958056620110) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 44535523139655) (lf 16846315731) (lf 3375473))) (node (node (node (lf 1188959098322862084) (lf 113259898847256) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 129205167022219) (lf 13289119814) (lf 129205167022219) (lf 129205167022219)) (lf 104575551798932480008470554) (lf 141304224719037)) (node (node (lf 82209907429036952849072140) (lf 9298239962830412316700) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 106115288719513) (lf 9396125708) (lf 106115288719513) (lf 106115288719513)) (lf 942183) (lf 3178765)) (node (node (lf 88520954912905) (lf 9150548926545760272430) (lf 88520954912905) (lf 88520954912905)) (node (lf 1630279) (lf 11946262578) (lf 1630279) (lf 1630279)) (lf 1639378441399517284) (lf 3162443)) (node (node (lf 1826977) (lf 8855446079352376918102) (lf 1826977) (lf 1826977)) (lf 62127843434513) (lf 8121147447) (lf 3219847))) (node (node (node (lf 11476787339) (lf 119856968712216) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 14967079004) (lf 96218744414351) (lf 96218744414351)) (lf 9224371956382669815962) (lf 2105583)) (node (node (lf 10403094675) (lf 2031736) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648939) (lf 11006246948) (lf 103916399648939) (lf 103916399648939)) (lf 16443580645) (lf 3490077)) (node (node (lf 10537361547) (lf 117661569302606) (lf 10537361547) (lf 10537361547)) (node (lf 15638077577) (lf 12617187388) (lf 15638077577) (lf 15638077577)) (lf 16040714415) (lf 3359063)) (node (node (lf 2214797329) (lf 9396019212) (lf 2214797329) (lf 2214797329)) (lf 1712273) (lf 66528306077785) (lf 7084252365015470014480))))) (node (node (node (node (node (lf 90119) (lf 117657408552976) (lf 90119) (lf 90119)) (node (lf 6510092321) (lf 122605479002132) (lf 6510092321) (lf 6510092321)) (lf 1522266157846519826) (lf 113643749955258445950943288)) (node (node (lf 7453250302387237781643) (lf 7896071238244798824472) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 884831) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 68725987057693) (lf 2056415)) (node (node (lf 12013756563) (lf 123157516910646) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393243) (lf 11006574628) (lf 138001394393243) (lf 138001394393243)) (lf 7047274567) (lf 3178789)) (node (node (lf 12550627467) (lf 119861129461846) (lf 12550627467) (lf 12550627467)) (node (lf 1663051) (lf 1044938474891575356) (lf 1663051) (lf 1663051)) (lf 70926084186217) (lf 3293529))) (node (node (node (lf 2483200005) (lf 119856431841296) (lf 2483200005) (lf 2483200005)) (node (lf 15369281669) (lf 14966669354) (lf 15369281669) (lf 15369281669)) (lf 16443400341) (lf 8389615707)) (node (node (lf 1187981) (lf 113260167282716) (lf 1187981) (lf 1187981)) (node (lf 133053122240658) (lf 846751500763267080) (lf 133053122240658) (lf 133053122240658)) (lf 2072797) (lf 8658034753)) (node (node (lf 702645114753925252) (lf 123159127523406) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12685107357) (lf 12348489776) (lf 12685107357) (lf 12685107357)) (lf 66528037642343) (lf 3359023)) (node (node (lf 121506572230805) (lf 8265105220901695832128) (lf 121506572230805) (lf 121506572230805)) (node (lf 1053962173398212746) (lf 15570141288) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 140753663492304) (lf 3178857))) (node (node (node (lf 13355786375) (lf 8855401004873196158992) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981531652230) (lf 12819300408) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 9076798001593970114710) (lf 68727732019293)) (node (node (lf 11745222795) (lf 7600923335263932383260) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925158) (lf 9395634188) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 106390194929471084095471648) (lf 3219847)) (node (node (lf 1253401) (lf 113261375242286) (lf 1253401) (lf 1253401)) (node (lf 96718788228421268288241712) (lf 15570108464) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 7181262891) (lf 3375425)) (node (node (lf 270363) (lf 9150566958536455831630) (lf 270363) (lf 270363)) (lf 131405666967755) (lf 1675405039932162148) (lf 3178869))) (node (node (node (lf 9731907717) (lf 136349643374616) (lf 9731907717) (lf 9731907717)) (node (lf 12684927117) (lf 14966931530) (lf 12684927117) (lf 12684927117)) (lf 121510733439131) (lf 9445872513900345000124)) (node (node (lf 114908697043081) (lf 123156980039726) (lf 114908697043081) (lf 114908697043081)) (node (lf 136352328261814) (lf 846758097833033748) (lf 136352328261814) (lf 136352328261814)) (lf 1925351) (lf 3326221)) (node (node (lf 720660063086346376) (lf 117659958689846) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1468229558850871302) (lf 114361557975096) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 7584210991) (lf 3457359)) (node (node (lf 1237135) (lf 9298240000213807661152) (lf 1237135) (lf 1237135)) (lf 1712335) (lf 16712130775) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 138548129792016) (lf 1138821) (lf 1138821)) (node (lf 15100813469) (lf 14966489108) (lf 15100813469) (lf 15100813469)) (lf 14698602707) (lf 136905775554745)) (node (node (lf 9887580933094851559428) (lf 7896134288639582126104) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 62126769446929) (lf 16376389748) (lf 62126769446929) (lf 62126769446929)) (lf 139103322218715) (lf 2023615)) (node (node (lf 1220629) (lf 117660227125306) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029082) (lf 11140956198) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 6912794663) (lf 3309861)) (node (node (lf 1286173) (lf 123159932829786) (lf 1286173) (lf 1286173)) (node (lf 1486237360290619402) (lf 114362765934666) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 62129722499121) (lf 3277149))) (node (node (node (lf 10000375941) (lf 7600923328666862616592) (lf 10000375941) (lf 10000375941)) (node (lf 56628540203047) (lf 778288) (lf 56628540203047) (lf 56628540203047)) (lf 16376283284) (lf 16980599027)) (node (node (lf 1286285) (lf 136349911810076) (lf 1286285) (lf 1286285)) (node (lf 31339772796967) (lf 103363220307976) (lf 31339772796967) (lf 31339772796967)) (lf 1826911) (lf 17249050873)) (node (node (lf 5838675991) (lf 131955757547606) (lf 5838675991) (lf 5838675991)) (node (lf 16980091037) (lf 12616958000) (lf 16980091037) (lf 16980091037)) (lf 1621361843598311524) (lf 3195187)) (node (node (lf 103914654638229) (lf 8855446067257749012544) (lf 103914654638229) (lf 103914654638229)) (node (lf 14832771213) (lf 127550597431384) (lf 14832771213) (lf 14832771213)) (lf 7718199347) (lf 3178861))) (node (node (node (lf 13355901063) (lf 9298239956233342550032) (lf 13355901063) (lf 13355901063)) (node (lf 12550791339) (lf 1099000916973879352) (lf 12550791339) (lf 12550791339)) (lf 66526963769369) (lf 68726792364093)) (node (node (lf 13892968591) (lf 9150449837458353291292) (lf 13892968591) (lf 13892968591)) (node (lf 1515577) (lf 101164465455116) (lf 1515577) (lf 1515577)) (lf 1153045214564941984) (lf 3350935)) (node (node (lf 48932092846101) (lf 138550143057966) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115557171361) (lf 134148203937840) (lf 106115557171361) (lf 106115557171361)) (lf 16846250155) (lf 3506497)) (node (node (lf 778267) (lf 9298167932724164952142) (lf 778267) (lf 778267)) (lf 8781650092566125297862) (lf 16980549875) (lf 3252619))) (node (node (node (lf 2885787659) (lf 8264925054926368129048) (lf 2885787659) (lf 2885787659)) (node (lf 103365502861452) (lf 14094426194) (lf 103365502861452) (lf 103365502861452)) (lf 120410684874907) (lf 1056863)) (node (node (lf 936836693155233932) (lf 1523770) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 136352328261784) (lf 101165002326036) (lf 136352328261784) (lf 136352328261784)) (lf 1876069) (lf 3178773)) (node (node (lf 828750302635262088) (lf 123157785346106) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 13893165191) (lf 134152767569976) (lf 13893165191) (lf 13893165191)) (lf 16175194343) (lf 3211601)) (node (node (lf 1826959) (lf 9127583752) (lf 1826959) (lf 1826959)) (lf 15101206735) (lf 16577781975) (lf 3539327)))) (node (node (node (node (lf 1204363) (lf 8043564121643404345360) (lf 1204363) (lf 1204363)) (node (lf 12953329809) (lf 12819136548) (lf 12953329809) (lf 12953329809)) (lf 14698569875) (lf 136905641238713)) (node (node (lf 1206980094371930116) (lf 8043744270026546003992) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1378164161762451474) (lf 127550597431391) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 16980353243) (lf 9445859000902036996286)) (node (node (lf 1243008891726479364) (lf 138550948364346) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 35738222026781) (lf 93464394334250) (lf 35738222026781) (lf 35738222026781)) (lf 15638257831) (lf 3260711)) (node (node (lf 51131384569877) (lf 138553498501216) (lf 51131384569877) (lf 51131384569877)) (node (lf 15772278987) (lf 120960238452816) (lf 15772278987) (lf 15772278987)) (lf 111225898279995991730552880) (lf 3440993))) (node (node (node (lf 1543577607) (lf 9150449830861283524624) (lf 1543577607) (lf 1543577607)) (node (lf 1324114369164140550) (lf 122609640030256) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 48934106587207) (lf 16846315739)) (node (node (lf 5301739535) (lf 102265050841116) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 9127526408) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 778319) (lf 17249018097)) (node (node (lf 12282175639) (lf 131956428636256) (lf 12282175639) (lf 12282175639)) (node (lf 516151) (lf 103361341259824) (lf 516151) (lf 516151)) (lf 16175145189) (lf 3506487)) (node (node (lf 121508719730837) (lf 9298239982621621616704) (lf 121508719730837) (lf 121508719730837)) (lf 14765605004) (lf 16443662515) (lf 3309933))) (node (node (node (lf 13745036271621) (lf 95667712540696) (lf 13745036271621) (lf 13745036271621)) (node (lf 15772115115) (lf 1004423675799896124) (lf 15772115115) (lf 15772115115)) (lf 1549304248956297240) (lf 139105067245789)) (node (node (lf 44531361882121) (lf 8043744272225569259548) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524816023577) (lf 846753703007846412) (lf 66524816023577) (lf 66524816023577)) (lf 876645) (lf 3260681)) (node (node (lf 84122774184073) (lf 8265069182209072152622) (lf 84122774184073) (lf 84122774184073)) (node (lf 9445602264933595545760) (lf 134148204101680) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 68727060930661) (lf 3211591)) (node (node (lf 1319063) (lf 8855419057754612645974) (lf 1319063) (lf 1319063)) (lf 1712209) (lf 16980549861) (lf 3506553))) (node (node (node (lf 10403029131) (lf 105563317338136) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169894) (lf 1826904) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8191345281055680184474) (lf 115457138689183988937637950)) (node (node (lf 5570207763) (lf 1785946) (lf 5570207763) (lf 5570207763)) (node (lf 67624059232299) (lf 9932996628) (lf 67624059232299) (lf 67624059232299)) (lf 7852630117) (lf 3424537)) (node (node (lf 3959644179) (lf 123158187999296) (lf 3959644179) (lf 3959644179)) (node (lf 15638077639) (lf 111063291478076) (lf 15638077639) (lf 15638077639)) (lf 16040943791) (lf 3277139)) (node (node (lf 2214830097) (lf 1004384090159480844) (lf 2214830097) (lf 2214830097)) (lf 132505178595473) (lf 2039929) (lf 85771570872336)))) (node (node (node (node (lf 1409359877) (lf 102264245534736) (lf 1409359877) (lf 1409359877)) (node (lf 19596091396) (lf 12819152934) (lf 19596091396) (lf 19596091396)) (lf 133605361344659) (lf 1121531563521933496)) (node (node (lf 10537246859) (lf 95667980976156) (lf 10537246859) (lf 10537246859)) (node (lf 133602945163411) (lf 76974940848136) (lf 133602945163411) (lf 133602945163411)) (lf 16980386013) (lf 8658067553)) (node (node (lf 86321931657349) (lf 131954281152576) (lf 86321931657349) (lf 86321931657349)) (node (lf 1423205656064114716) (lf 11409391658) (lf 1423205656064114716) (lf 1423205656064114716)) (lf 16577781927) (lf 3244331)) (node (node (lf 85837127663780156267462668) (lf 8043708263219759530048) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15772246155) (lf 14093582418) (lf 15772246155) (lf 15772246155)) (lf 140753663541480) (lf 3539297))) (node (node (node (lf 4765048839) (lf 8265069165716397735952) (lf 4765048839) (lf 4765048839)) (node (lf 100067236438150) (lf 14966161456) (lf 100067236438150) (lf 100067236438150)) (lf 1108007568553951430) (lf 16846119099)) (node (node (lf 9731956875) (lf 123155772080156) (lf 9731956875) (lf 9731956875)) (node (lf 101717107859607) (lf 666609716570521612) (lf 101717107859607) (lf 101717107859607)) (lf 1827023) (lf 17248952513)) (node (node (lf 12282159239) (lf 138554572243056) (lf 12282159239) (lf 12282159239)) (node (lf 1564855) (lf 13959299120) (lf 1564855) (lf 1564855)) (lf 1925227) (lf 3506491)) (node (node (lf 8117414157133615939732) (lf 9150548944137946316878) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 100949364644900102929465358) (lf 16846315699) (lf 3457393))) (node (node (node (lf 1188963496369373188) (lf 117657945423896) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1053944579064422538) (lf 13288333382) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 104576584825608357357961242) (lf 141304224522429)) (node (node (lf 82209907429036952849072136) (lf 1425454) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 136902151184567) (lf 990868890010189836) (lf 136902151184567) (lf 136902151184567)) (lf 1594336947366314084) (lf 3195149)) (node (node (lf 101715631349909) (lf 9150593962542034059310) (lf 101715631349909) (lf 101715631349909)) (node (lf 56630687948871) (lf 103366441533496) (lf 56630687948871) (lf 56630687948871)) (lf 1639378441600868452) (lf 3195211)) (node (node (lf 1269911) (lf 9150666042126304673878) (lf 1269911) (lf 1269911)) (lf 62128917192721) (lf 7986798647) (lf 3391869))) (node (node (node (lf 13624270987) (lf 123155503644696) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971431) (lf 15570821224) (lf 131403384971431) (lf 131403384971431)) (lf 1810525) (lf 2105567)) (node (node (lf 12013707411) (lf 2064508) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648923) (lf 90165859450916) (lf 103916399648923) (lf 103916399648923)) (lf 15638241445) (lf 3522845)) (node (node (lf 12550643867) (lf 119860592590926) (lf 12550643867) (lf 12550643867)) (node (lf 15570960582) (lf 127555966140476) (lf 15570960582) (lf 15570960582)) (lf 8855513644349823500462) (lf 3424599)) (node (node (lf 4362346521) (lf 14966423564) (lf 4362346521) (lf 4362346521)) (lf 16174948497) (lf 66528306077753) (lf 1179664))))) (node (node (node (node (node (lf 155659) (lf 123154966773776) (lf 155659) (lf 155659)) (node (lf 10805813401) (lf 1004406080929234964) (lf 10805813401) (lf 10805813401)) (lf 1522279351986053138) (lf 113643749955258445950812216)) (node (node (lf 1155085) (lf 8265006119719660945432) (lf 1155085) (lf 1155085)) (node (lf 35737416622097) (lf 1826924) (lf 35737416622097) (lf 35737416622097)) (lf 1567320846287716380) (lf 2056383)) (node (node (lf 14161240211) (lf 131953610063926) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 11140464678) (lf 102816351084699) (lf 102816351084699)) (lf 7047274535) (lf 3195173)) (node (node (lf 14698111115) (lf 123159664394326) (lf 14698111115) (lf 14698111115)) (node (lf 58829979639883) (lf 1098981670956924988) (lf 58829979639883) (lf 58829979639883)) (lf 62129722695761) (lf 3359067))) (node (node (node (lf 9463472261) (lf 123154966773776) (lf 9463472261) (lf 9463472261)) (node (lf 15302172804) (lf 122607492284464) (lf 15302172804) (lf 15302172804)) (lf 16443482261) (lf 8389615675)) (node (node (lf 10537246853) (lf 117658213859356) (lf 10537246853) (lf 10537246853)) (node (lf 133053390676114) (lf 9127198728) (lf 133053390676114) (lf 133053390676114)) (lf 1810589) (lf 8657969249)) (node (node (lf 1677910035) (lf 131955220676686) (lf 1677910035) (lf 1677910035)) (node (lf 16980091067) (lf 101160975794224) (lf 16980091067) (lf 16980091067)) (lf 66528037642341) (lf 3506479)) (node (node (lf 121506572230797) (lf 8855401031261475225664) (lf 121506572230797) (lf 121506572230797)) (node (lf 14832771275) (lf 134155988795496) (lf 14832771275) (lf 14832771275)) (lf 1990771) (lf 3211625))) (node (node (node (lf 11208351879) (lf 9150593946049359642640) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 14966784056) (lf 1400875) (lf 1400875)) (lf 66526963769431) (lf 68727329366109)) (node (node (lf 13892706443) (lf 7896071240443822080028) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651925142) (lf 76971719917580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 106390194929471083827036192) (lf 3260675)) (node (node (lf 31337759301641) (lf 119858445107246) (lf 31337759301641) (lf 31337759301641)) (node (lf 96718788228421268288241696) (lf 884784) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16040943819) (lf 3408193)) (node (node (lf 270359) (lf 9298140911126400680014) (lf 270359) (lf 270359)) (lf 114912858267791) (lf 1675407238955417700) (lf 3195253))) (node (node (node (lf 10268778629) (lf 138548666662936) (lf 10268778629) (lf 10268778629)) (node (lf 12617859236) (lf 13960208464) (lf 12617859236) (lf 12617859236)) (lf 121510733373595) (lf 1153060609606779068)) (node (node (lf 114909770817673) (lf 136351119769646) (lf 114909770817673) (lf 114909770817673)) (node (lf 1116998273120780440) (lf 9932505108) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 1990887) (lf 3457297)) (node (node (lf 828750302635278484) (lf 131953610063926) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1468229559387742214) (lf 12348751928) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 7449927727) (lf 3490127)) (node (node (lf 1564823) (lf 1826879) (lf 1564823) (lf 1564823)) (lf 15101206735) (lf 16712130743) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 95667175669776) (lf 1204357) (lf 1204357)) (node (lf 10805780625) (lf 122605479329812) (lf 10805780625) (lf 10805780625)) (lf 16309215443) (lf 136905775456441)) (node (node (lf 1206973497100812292) (lf 8043708241229526974488) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1466419) (lf 134155384815704) (lf 1466419) (lf 1466419)) (lf 123709890977949) (lf 1958111)) (node (node (lf 15944596496403) (lf 119859250413626) (lf 15944596496403) (lf 15944596496403)) (node (lf 9224227824150619963546) (lf 91266713583654) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16040927463) (lf 3326245)) (node (node (lf 51129237069837) (lf 131956025983066) (lf 51129237069837) (lf 51129237069837)) (node (lf 1486246156383641610) (lf 13556711498) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 62129454063665) (lf 3318163))) (node (node (node (lf 11074117765) (lf 7896071233846752313360) (lf 11074117765) (lf 11074117765)) (node (lf 1324087980348203014) (lf 1826864) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 134155184259220) (lf 16980599019)) (node (node (lf 1171471) (lf 138548935098396) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 7674692286165279014920) (lf 31339772698647) (lf 31339772698647)) (lf 794719) (lf 17249050865)) (node (node (lf 5838921751) (lf 136353804124246) (lf 5838921751) (lf 5838921751)) (node (lf 1135012671898730652) (lf 936852081955274800) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 136905372803303) (lf 3277107)) (node (node (lf 121506840682637) (lf 9150593972437638709312) (lf 121506840682637) (lf 121506840682637)) (node (lf 14765654218) (lf 134148204101720) (lf 14765654218) (lf 14765654218)) (lf 16577896691) (lf 3195245))) (node (node (node (lf 13356032135) (lf 85772107743256) (lf 13356032135) (lf 13356032135)) (node (lf 11745452171) (lf 12616982588) (lf 11745452171) (lf 11745452171)) (lf 1549304248956297302) (lf 114852675792889672658419772)) (node (node (lf 7600842263877932630150) (lf 7896134290838605381660) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737953558553) (lf 103363488743436) (lf 35737953558553) (lf 35737953558553)) (lf 9445746397716005126304) (lf 3178761)) (node (node (lf 48932092846089) (lf 7896071250339426730030) (lf 48932092846089) (lf 48932092846089)) (node (lf 141300197728441) (lf 120953527566384) (lf 141300197728441) (lf 141300197728441)) (lf 15772246187) (lf 3522881)) (node (node (lf 778255) (lf 9150666037728258162766) (lf 778255) (lf 778255)) (lf 8191291231262545068174) (lf 139104933028069) (lf 3375481))) (node (node (node (lf 5033271307) (lf 9150368770466037219352) (lf 5033271307) (lf 5033271307)) (node (lf 12617810060) (lf 14093639762) (lf 12617810060) (lf 12617810060)) (lf 138003407855771) (lf 1007711)) (node (node (lf 936836693155217544) (lf 1572928) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1531963) (lf 846758099712180244) (lf 1531963) (lf 1531963)) (lf 7315726437) (lf 3195157)) (node (node (lf 1946378259) (lf 131953878499386) (lf 1946378259) (lf 1946378259)) (node (lf 15503909063) (lf 1044936275868319800) (lf 15503909063) (lf 15503909063)) (lf 16175194319) (lf 3293521)) (node (node (lf 8191210140627507527822) (lf 14966390792) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 16174948559) (lf 16577781943) (lf 5756068777307456864272)))) (node (node (node (node (lf 80273610948740) (lf 9150368766067990708240) (lf 80273610948740) (lf 80273610948740)) (node (lf 15100813457) (lf 11006631972) (lf 15100813457) (lf 15100813457)) (lf 16309182611) (lf 141303956185273)) (node (node (lf 86321394720907) (lf 8855401009271242670104) (lf 86321394720907) (lf 86321394720907)) (node (lf 1378164162030886930) (lf 134155384815724) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 14832853149) (lf 2105473)) (node (node (lf 86321931657363) (lf 113262583201856) (lf 86321931657363) (lf 86321931657363)) (node (lf 68723839311931) (lf 111062083518506) (lf 68723839311931) (lf 68723839311931)) (lf 16040911047) (lf 3309863)) (node (node (lf 51131384569869) (lf 138554572243056) (lf 51131384569869) (lf 51131384569869)) (node (lf 13893197963) (lf 127557308317776) (lf 13893197963) (lf 13893197963)) (lf 132507192074449) (lf 3473761))) (node (node (node (lf 2617319431) (lf 9298023783451228373008) (lf 2617319431) (lf 2617319431)) (node (lf 100617059360903) (lf 120952655151152) (lf 100617059360903) (lf 100617059360903)) (lf 48934106587159) (lf 16846315707)) (node (node (lf 3154239499) (lf 105563585773596) (lf 3154239499) (lf 3154239499)) (node (lf 93696104730989123407757334) (lf 9127690248) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1843423) (lf 17249018081)) (node (node (lf 14429659287) (lf 136354475212896) (lf 14429659287) (lf 14429659287)) (node (lf 516143) (lf 1098981670956531760) (lf 516143) (lf 516143)) (lf 16712016101) (lf 3178809)) (node (node (lf 121508719730829) (lf 8043744299713359953998) (lf 121508719730829) (lf 121508719730829)) (lf 14765654156) (lf 16577880275) (lf 3342701))) (node (node (node (lf 9739988966106397196292) (lf 1245208) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15771984011) (lf 122608163848252) (lf 15771984011) (lf 15771984011)) (lf 1794139) (lf 139105067245757)) (node (node (lf 44533509398541) (lf 8855401011470265925660) (lf 44533509398541) (lf 44533509398541)) (node (lf 1405189058262908952) (lf 114358605185036) (lf 1405189058262908952) (lf 1405189058262908952)) (lf 942181) (lf 3293449)) (node (node (lf 101715094462613) (lf 8265105211006091182126) (lf 101715094462613) (lf 101715094462613)) (node (lf 1153027620231151776) (lf 103366038880306) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 1639371844329750628) (lf 3260743)) (node (node (lf 1319055) (lf 9150566962934502342742) (lf 1319055) (lf 1319055)) (lf 62128917192783) (lf 1135043461982863588) (lf 3539321))) (node (node (node (lf 11476770955) (lf 113259898847256) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 14765514844) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 9224371956933029675162) (lf 2105595)) (node (node (lf 5570453523) (lf 1835104) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550665754) (lf 990873288056700948) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7315693605) (lf 3490073)) (node (node (lf 6107389979) (lf 131954281152576) (lf 6107389979) (lf 6107389979)) (node (lf 14027382921) (lf 114361826410556) (lf 14027382921) (lf 14027382921)) (lf 16040911055) (lf 3293523)) (node (node (lf 4362346525) (lf 122604942131212) (lf 4362346525) (lf 4362346525)) (lf 1843409) (lf 66528440295513) (lf 6420169578360718196752)))) (node (node (node (node (lf 2483101701) (lf 105562780467216) (lf 2483101701) (lf 2483101701)) (node (lf 19596607525) (lf 14966636582) (lf 19596607525) (lf 19596607525)) (lf 1089990970954113170) (lf 1153058410315186360)) (node (node (lf 1155211) (lf 1277980) (lf 1155211) (lf 1155211)) (node (lf 133603213598867) (lf 630578721870413832) (lf 133603213598867) (lf 133603213598867)) (lf 15101304989) (lf 8658067521)) (node (node (lf 10537345173) (lf 136352327729216) (lf 10537345173) (lf 10537345173)) (node (lf 12953559227) (lf 93465736839210) (lf 12953559227) (lf 12953559227)) (lf 15503777959) (lf 3260715)) (node (node (lf 85837127663781805736230924) (lf 8265069192104676802624) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 129207314800843) (lf 14764703832) (lf 129207314800843) (lf 129207314800843)) (lf 132507124957392) (lf 3162467))) (node (node (node (lf 9597689991) (lf 9150512881256066826256) (lf 9597689991) (lf 9597689991)) (node (lf 126456052433063) (lf 12819251250) (lf 126456052433063) (lf 126456052433063)) (lf 999917328870719638) (lf 9298289549712696230074)) (node (node (lf 9731956871) (lf 131951865233436) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669479) (lf 747674511205515276) (lf 135802102669479) (lf 135802102669479)) (lf 70925010280529) (lf 17248821441)) (node (node (lf 14429642887) (lf 138555109113976) (lf 14429642887) (lf 14429642887)) (node (lf 1564847) (lf 14093533232) (lf 1564847) (lf 1564847)) (lf 8255283307) (lf 3522875)) (node (node (lf 8117414157133615939724) (lf 9298122896727891165262) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 100949364644900102929432590) (lf 16309182643) (lf 3482023))) (node (node (node (lf 1188963496839159812) (lf 119856968712216) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 12684976293) (lf 14966898758) (lf 12684976293) (lf 12684976293)) (lf 104576584825608357357895706) (lf 139104664395965)) (node (node (lf 79724190736521) (lf 100067235512366) (lf 79724190736521) (lf 79724190736521)) (node (lf 136901614297241) (lf 990868891083964428) (lf 136901614297241) (lf 136901614297241)) (lf 1892581) (lf 3244301)) (node (node (lf 101715094446217) (lf 9150666020136072118318) (lf 101715094446217) (lf 101715094446217)) (node (lf 56630151012359) (lf 8560136028093227171896) (lf 56630151012359) (lf 56630151012359)) (lf 1957999) (lf 3260747)) (node (node (lf 1269903) (lf 9150593986731289870426) (lf 1269903) (lf 1269903)) (lf 1513271053890756686) (lf 7986667575) (lf 3416479))) (node (node (node (lf 11476885643) (lf 131951596797976) (lf 11476885643) (lf 11476885643)) (node (lf 855780147877691534) (lf 15570108511) (lf 855780147877691534) (lf 855780147877691534)) (lf 68725987057755) (lf 2105535)) (node (node (lf 14161191059) (lf 102266795671606) (lf 14161191059) (lf 14161191059)) (node (lf 138001394393267) (lf 101166076067876) (lf 138001394393267) (lf 138001394393267)) (lf 16443547813) (lf 3359007)) (node (node (lf 14698127515) (lf 123159127523406) (lf 14698127515) (lf 14698127515)) (node (lf 13960265864) (lf 12617351228) (lf 13960265864) (lf 13960265864)) (lf 1974385) (lf 3490135)) (node (node (lf 6509830169) (lf 1004423672578670604) (lf 6509830169) (lf 6509830169)) (lf 16175079633) (lf 66528305946681) (lf 100065222246416))))) (node (node (node (node (node (lf 1161938600137375748) (lf 131951059927056) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10805813393) (lf 12819005460) (lf 10805813393) (lf 10805813393)) (lf 1522279352254488594) (lf 113643749955258445145505848)) (node (node (lf 15944059559947) (lf 9150449835259330035736) (lf 15944059559947) (lf 15944059559947)) (node (lf 62126769446959) (lf 16376127604) (lf 62126769446959) (lf 62126769446959)) (lf 15101305051) (lf 2023663)) (node (node (lf 14161436819) (lf 138550679928886) (lf 14161436819) (lf 14161436819)) (node (lf 7010609527555859234970) (lf 114360350015526) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7449927751) (lf 3227941)) (node (node (lf 14698373275) (lf 131955757547606) (lf 14698373275) (lf 14698373275)) (node (lf 50033081278475) (lf 114362497499206) (lf 50033081278475) (lf 50033081278475)) (lf 62129722695729) (lf 3391835))) (node (node (node (lf 10000343173) (lf 131951059927056) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 122608163455024) (lf 1368103) (lf 1368103)) (lf 16376365266) (lf 8255332411)) (node (node (lf 10537246853) (lf 119857237147676) (lf 10537246853) (lf 10537246853)) (node (lf 1089973376620322962) (lf 74772696662024) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 16980353181) (lf 8657969217)) (node (node (lf 1677910023) (lf 136353267253326) (lf 1677910023) (lf 1677910023)) (node (lf 12953559197) (lf 1044936275599491120) (lf 12953559197) (lf 12953559197)) (lf 13282196226605860044900) (lf 3522863)) (node (node (lf 121508719730843) (lf 9150548936441364922432) (lf 121508719730843) (lf 121508719730843)) (node (lf 14027415693) (lf 16375513196) (lf 14027415693) (lf 14027415693)) (lf 7852679251) (lf 3228009))) (node (node (node (lf 13355835527) (lf 9298167898639304491024) (lf 13355835527) (lf 13355835527)) (node (lf 1342130966160039946) (lf 105015709204536) (lf 1342130966160039946) (lf 1342130966160039946)) (lf 53332287348761) (lf 68727329366077)) (node (node (lf 11745222791) (lf 8265006121918684200988) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651826838) (lf 990868890009862156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1153045214564942032) (lf 3285391)) (node (node (lf 31337759285257) (lf 123156980039726) (lf 31337759285257) (lf 31337759285257)) (node (lf 96718788228421268288176160) (lf 16375513136) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 16040943787) (lf 3440961)) (node (node (lf 516129) (lf 8855446074954330406990) (lf 516129) (lf 516129)) (lf 113813078204559) (lf 139104933028083) (lf 3277173))) (node (node (node (lf 10268844169) (lf 95667712540696) (lf 10268844169) (lf 10268844169)) (node (lf 11409850508) (lf 13959422032) (lf 11409850508) (lf 11409850508)) (lf 138003542139035) (lf 1139548161054572732)) (node (node (lf 720655664502898824) (lf 138550143057966) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 136351858475160) (lf 81369766428692) (lf 136351858475160) (lf 136351858475160)) (lf 1990891) (lf 3490065)) (node (node (lf 828746454143238280) (lf 136351656640566) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 14430101703) (lf 127555697705016) (lf 14430101703) (lf 14430101703)) (lf 7449731119) (lf 3539279)) (node (node (lf 1826967) (lf 122604673695752) (lf 1826967) (lf 1826967)) (lf 16174948559) (lf 16577880279) (lf 3441023)))) (node (node (node (node (lf 1138823) (lf 7084333429808762830864) (lf 1138823) (lf 1138823)) (node (lf 12953329817) (lf 1004423673115541524) (lf 12953329817) (lf 12953329817)) (lf 14430134419) (lf 141303956283625)) (node (node (lf 1206980094371930122) (lf 8265069170114444247064) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 63225878470707) (lf 122610311331932) (lf 63225878470707) (lf 63225878470707)) (lf 1810651) (lf 1958079)) (node (node (lf 10182728842672787832836) (lf 123157785346106) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227823600260169882) (lf 828755793683021866) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16577798375) (lf 3162407)) (node (node (lf 33537050976269) (lf 138553095848026) (lf 33537050976269) (lf 33537050976269)) (node (lf 1486246157188947978) (lf 115462680232016) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 111225898279995991999184944) (lf 3375457))) (node (node (node (lf 11074183301) (lf 8043645186436697161744) (lf 11074183301) (lf 11074183301)) (node (lf 1324114369164197927) (lf 122609103093808) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 16376365204) (lf 16980599003)) (node (node (lf 1140973575) (lf 95667980976156) (lf 1140973575) (lf 1140973575)) (node (lf 65424767508519) (lf 846751503984590856) (lf 65424767508519) (lf 65424767508519)) (lf 778331) (lf 17249050849)) (node (node (lf 10268893331) (lf 138552827412566) (lf 10268893331) (lf 10268893331)) (node (lf 532543) (lf 990895278289027120) (lf 532543) (lf 532543)) (lf 16175145191) (lf 3309875)) (node (node (lf 121508719763613) (lf 9298167925027583557696) (lf 121508719763613) (lf 121508719763613)) (node (lf 13960298636) (lf 1099005860212736104) (lf 13960298636) (lf 13960298636)) (lf 16846332147) (lf 3244397))) (node (node (node (lf 7305658333200028598407) (lf 85772107743256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772016811) (lf 12819333180) (lf 15772016811) (lf 15772016811)) (lf 1549291054346977304) (lf 114852675792889672658288700)) (node (node (lf 1187857) (lf 8043708243428550230044) (lf 1187857) (lf 1187857)) (node (lf 66524816023607) (lf 7674692288364302270476) (lf 66524816023607) (lf 66524816023607)) (lf 1153045214564843680) (lf 3211529)) (node (node (lf 84628054252200188107210772) (lf 8265006131814288850990) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 869299194305118368) (lf 1098999263142838320) (lf 869299194305118368) (lf 869299194305118368)) (lf 1126030764498567338) (lf 3547567)) (node (node (lf 86441664369572614215221262) (lf 9298239990318203011150) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 8781650092566125297806) (lf 16980582645) (lf 3424633))) (node (node (node (lf 5033517067) (lf 100065759117336) (lf 5033517067) (lf 5033517067)) (node (lf 1433647) (lf 14966997074) (lf 1433647) (lf 1433647)) (lf 138003407790235) (lf 974943)) (node (node (lf 1204243) (lf 1687630) (lf 1204243) (lf 1204243)) (node (lf 33539064487979) (lf 114359142055956) (lf 33539064487979) (lf 33539064487979)) (lf 7852597349) (lf 3277077)) (node (node (lf 3959660571) (lf 138550948364346) (lf 3959660571) (lf 3959660571)) (node (lf 14430036103) (lf 1098979471933669432) (lf 14430036103) (lf 14430036103)) (lf 16175194287) (lf 3342673)) (node (node (lf 1318945) (lf 122604674023432) (lf 1318945) (lf 1318945)) (lf 14027448465) (lf 16577650871) (lf 83572547584016)))) (node (node (node (node (lf 1089541) (lf 9297942718657935556624) (lf 1089541) (lf 1089541)) (node (lf 15101075617) (lf 14966620196) (lf 15101075617) (lf 15101075617)) (lf 120410953375891) (lf 1153058410315284712)) (node (node (lf 9731940491) (lf 8855446045267516456984) (lf 9731940491) (lf 9731940491)) (node (lf 102816619585683) (lf 6789032397843495747592) (lf 102816619585683) (lf 102816619585683)) (lf 139103053766813) (lf 8658067577)) (node (node (lf 10268876947) (lf 117660629778496) (lf 10268876947) (lf 10268876947)) (node (lf 68723570860061) (lf 114360618450986) (lf 68723570860061) (lf 68723570860061)) (lf 16040911015) (lf 3326247)) (node (node (lf 85837127663781805736280084) (lf 7600923351756606799930) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15772377291) (lf 13959528528) (lf 15772377291) (lf 15772377291)) (lf 141303419314385) (lf 3490145))) (node (node (node (lf 4764803079) (lf 7896134284241535614992) (lf 4764803079) (lf 4764803079)) (node (lf 127005875364007) (lf 122610311200816) (lf 127005875364007) (lf 127005875364007)) (lf 103367511432038939215151126) (lf 16846250203)) (node (node (lf 3154239495) (lf 113260167282716) (lf 3154239495) (lf 3154239495)) (node (lf 101717107957927) (lf 990866692060708872) (lf 101717107957927) (lf 101717107957927)) (lf 1827035) (lf 17249018049)) (node (node (lf 12282159251) (lf 138553498501216) (lf 12282159251) (lf 12282159251)) (node (lf 1581247) (lf 13288128560) (lf 1581247) (lf 1581247)) (lf 16712081641) (lf 3277113)) (node (node (lf 6936696433977169445004) (lf 8265105228598277226574) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1695823) (lf 16577880243) (lf 3285391))) (node (node (node (lf 9739988966106397196292) (lf 105563317338136) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102816082649227) (lf 1099000917242314812) (lf 102816082649227) (lf 102816082649227)) (lf 51133398278219) (lf 141304224719069)) (node (node (lf 44533509398537) (lf 8855446047466539712540) (lf 44533509398537) (lf 44533509398537)) (node (lf 11511308769138242404376) (lf 9395961868) (lf 11511308769138242404376) (lf 11511308769138242404376)) (lf 876647) (lf 3326217)) (node (node (lf 101715094462601) (lf 8855401021365870575662) (lf 101715094462601) (lf 101715094462601)) (node (lf 1153027620231119008) (lf 114361155321906) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1639378441600868458) (lf 3342663)) (node (node (lf 1564833) (lf 9298140915524447191126) (lf 1564833) (lf 1564833)) (lf 53331750412305) (lf 8121147479) (lf 3187075))) (node (node (node (lf 13624254603) (lf 117657945423896) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122137102) (lf 14764728412) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 9224371956933029609626) (lf 2105591)) (node (node (lf 10134659219) (lf 1966192) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 828752495148138532) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7852564517) (lf 3391773)) (node (node (lf 10537361555) (lf 136352327729216) (lf 10537361555) (lf 10537361555)) (node (lf 15637995657) (lf 115461338054716) (lf 15637995657) (lf 15637995657)) (lf 16040911023) (lf 3342675)) (node (node (lf 6509830173) (lf 12818939916) (lf 6509830173) (lf 6509830173)) (lf 1974481) (lf 66528440295481) (lf 85771570872336)))) (node (node (node (node (lf 1409392645) (lf 113259361976336) (lf 1409392645) (lf 1409392645)) (node (lf 160535408844804) (lf 122606955397162) (lf 160535408844804) (lf 160535408844804)) (lf 16443482323) (lf 1153058410180968632)) (node (node (lf 9731940485) (lf 100066027552796) (lf 9731940485) (lf 9731940485)) (node (lf 102266796662930) (lf 666607514862911496) (lf 102266796662930) (lf 102266796662930)) (lf 16980386013) (lf 8658034801)) (node (node (lf 10268876933) (lf 138551351017536) (lf 10268876933) (lf 10268876933)) (node (lf 106115557187741) (lf 846774590507466800) (lf 106115557187741) (lf 106115557187741)) (lf 9076870068535266164902) (lf 3309867)) (node (node (lf 86322065875085) (lf 9298086860234290741312) (lf 86322065875085) (lf 86322065875085)) (node (lf 120410416439435) (lf 15570108504) (lf 120410416439435) (lf 120410416439435)) (lf 140753663541456) (lf 3195235))) (node (node (node (lf 10134560903) (lf 9298086833846011674640) (lf 10134560903) (lf 10134560903)) (node (lf 126455515504774) (lf 11946156082) (lf 126455515504774) (lf 126455515504774)) (lf 1108007568553951382) (lf 2072701)) (node (node (lf 11745239183) (lf 138548935098396) (lf 11745239183) (lf 11745239183)) (node (lf 100617327796375) (lf 828739301008605196) (lf 100617327796375) (lf 100617327796375)) (lf 106389051217826615441096736) (lf 3162371)) (node (node (lf 14429905047) (lf 100067235512366) (lf 14429905047) (lf 14429905047)) (node (lf 1581121) (lf 720944) (lf 1581121) (lf 1581121)) (lf 7315742795) (lf 3326269)) (node (node (lf 8117414155484147122316) (lf 8265123242996786741326) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 100949364644899552838074382) (lf 9224480056519836713138) (lf 3506545))) (node (node (node (lf 9731907719) (lf 123155503644696) (lf 9731907719) (lf 9731907719)) (node (lf 11476967565) (lf 13557555274) (lf 11476967565) (lf 11476967565)) (lf 121510733439179) (lf 1153060609606975708)) (node (node (lf 114908697059465) (lf 105564793733166) (lf 114908697059465) (lf 114908697059465)) (node (lf 136902151184537) (lf 1098955282677858316) (lf 136902151184537) (lf 136902151184537)) (lf 1925349) (lf 3260685)) (node (node (lf 101715631349897) (lf 9298239972726016966702) (lf 101715631349897) (lf 101715631349897)) (node (lf 1468229559387799623) (lf 846777892263657528) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 7584211047) (lf 3359055)) (node (node (lf 1564827) (lf 9298239996915272777818) (lf 1564827) (lf 1564827)) (lf 1513262256791076880) (lf 16712130803) (lf 3539325))) (node (node (node (lf 13624369291) (lf 136349643374616) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176664260774) (lf 15571083368) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 53332555816989) (lf 2056439)) (node (node (lf 12013723795) (lf 113261912113206) (lf 12013723795) (lf 12013723795)) (node (lf 103916399583387) (lf 9002839860469435924516) (lf 103916399583387) (lf 103916399583387)) (lf 134155989721252) (lf 3490079)) (node (node (lf 12550627475) (lf 131955220676686) (lf 12550627475) (lf 12550627475)) (node (lf 15570878600) (lf 990895278289256508) (lf 15570878600) (lf 15570878600)) (lf 62129856946281) (lf 3211609)) (node (node (lf 4362346513) (lf 122604942622732) (lf 4362346513) (lf 4362346513)) (lf 15101206673) (lf 66527500640313) (lf 105562780467216))))))
set_option maxRecDepth 524288 in
private def p21590 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1afe3eb86be8ee31f5c3b846738fd619ca3f0c7e50ce51e863f486728f3f1f9c339479d8fc219ca26dc79f09b51c063ce84da8dff1e8426d41cf8dfe073a37ec701039d1b2637e81ce800f1b2400346c58d8a001a35fc6bf000d0bd619882f485ef0cc417b445b895e116a21bc4b1086d10e62588438877f12cc1df43bd89660ef2260c4ad098112fe25684be95d3080c5744bd7896e2f5a267c4b5099d0d5e10b835698c312e46304c73867231ca617c51d185d31161008c44982b1aa460a4c5b8a86316a665c213189530ce2de8c32844313d41104c1d896e30725ecc33d17b12efe24b8bbe84ff0cf413f4471896e11c21e6c4bb07990f2e25d83ca87a312ec1e842c386760b0a163c33b058d0b2619d82c8861f0ce4187430786720c1a221c4b90885110625c8440887f12e421f42c186760b02162c33b058910ee25c843a887b12e421e4351866e0d421a9c33706a50d3e19b834e899712d42654479896e11e223ac4b708e911ce25b847288ef12dc23b44c9896a1322263c4b5098d133625a84cc999313f461b4be789722f9a5f5c33b17d5331e27c85d4998b15bc2d04cc38142312a660c045047d32fe0a78cbd8f261bce3e886f2997704740b14cb987f203a265bc27d018e02fc0344cb587ee3012659c4f9196314e4657c4e50ba91df63cc877c8e631f4439846698cd20a4a656c24b060d2a760c78a9c995708ec11e800909ba0892654c20906a9329e1718ca5841e0d52651c6f10f9132860228c9d047d30060208c00993f013428e8370993b031c061801495d312b435484c08937126c2654ac795d22cbc0c78ac6993704d46434c9982de065a37dc74f0df5320e1018c82898b12b42624c978ad615a42744c95867604cc1604c938f261f3e3e887ce9923144c29c4c8f808232360138068991705e404c81b699131ab43304c87897217ac1b68440990b08440b24c83895a1aa42608c19068d32062a684e886170ce41854c7f83a2076c0b047218a8201ac26d82470f421d043904c7d98ee31e263dc01100d131e6020824098ef146c28b86928613092c1844c75840a05824a8c28912a131ce318830a98231ab46084c718f521b563c686d498df144c11e4c6d816209da186c339061931ae19c8631061931a60bd81bc85070cf41414ae1866e08241a74abf84fe2a862bb857309d12a5e219845092ef03443f7496780d60922267c3fd0d72133a1abc6bd06ad0f0e1d183c3076925864b08aa101a62afa4b0c0d501ae2a5a43fcae115420524592487390e621fc4b082d312cd21fe16682d112ed21ce43f886f059e21ca633c02f0245319633f86750c39318e34c864e98c304d421f4c5f867216bc2d9830e98bb07440ed816298b701bc1244c598b6210a262bc1d103b605a262ac4fd0ba9314e5f181108de31e343784bbb8a3a2eea628c6b10cc9313e35e821706a931362b18335051202c413a4c4b817e03aa624c6b106a9311e34e8344988b12b435283db0985310e10983549883098c5954b1589e62c5261fc5a901e2044414980ed0dd530f661386ab0d2530ee25d84b906e130d635e8c349873183430a86928e5301bc12340ed8fae1ca2074c0ed03aa03a261bc02f044930d625a8217099d05ae5cb84f31731059e0b381d302d530ce083841c85670ccc1594c15865e3052618c04701960dc2617c2b7177530b600a8bc305360b12615c7430e471f8c3914c298f221bde3ee86f68eb3164c3ac875e984f18b431584e8984b0cdc35b82db06ad308e19b8356984313e43098538983f084c07643cf8976032c1e74c1d8c66104423a4c1b895a080c60a84c318331d2c3cbc7990f2d305e1948660982b080c1a44c13867218e4608c5690d25303e25b83390c761a4a606c5310c2d07062de8107054506fe0df81d103812fd626d8bf50ab1302e285803b06c9302610f8059180f1c14367c7d90d9d30162b7859e98070ffc5ea4c01809a0dfa30fc3ab0701186e30f86770c352ffe356865e97fb1ebc3834bfb8032034c0464bf98e16087a5fbc4db17eb1eac3eb879c97e7161c2aa4221804208825f8c20502c92fbe2c385288f5f1f2c3d74bed8c8e17125f5c5ef027e0b120a9c15902a607b25f4c0f302252f9e2f7813f087d2f960898be38e121bbe3db86ee97c31824307869297bf1bd43cc87d297bb0f9c5edc56d0b3d2f662b7828297af18bc23a4bd5896a133a2adc5130576155e024824089a7156c269855697a7168c0ad81228b472f3c0f68155024516762ce86790b452f4629f8558979f03e407b81ec8cd31ca43eb87c2879f15e41e74281867a0a02333c6670cea19a238bc4bb079d1b2e36587168eb31f8c3dc47518fae1d62360c6c10ea12f3628282308e331f5c38c4bcb8e561d6a5e4c001178f15041234b158c8e15623d2c13503d91dce2a0853f16291b1e36387728ea7140c1b146c38d861e92396c6c70e591cae36187528e231c443ec872a84fb0cf413e470f8fae1c3a39ac70f0fae1cd238dc7cb0e352f163ca86e58f7a1b9209ec139027a00525e1c13b026e00525e0c131025e00521aac33706a92efe317817d08e92ef6058828501b52eee0268240868f0cbc1a34bb981f60a8a5dbc3e306e12ed607d85b305452ece0e981db03792e0e0ea81dd03792cc65c1858b0b0a2cc25c1cb330b1a2e0a40ac287051620525d8c2030689) (ReplayFast.packedGroup 6 0x300e10a8c02957f1ad455f4baf84020f5c6c544378256175c21b46ff8e1a1bfa5b7c2d11bcd0ad616881290bb20ad25b6cb6f16da17f45d74b6f8bf217fc5b74abb8326065455d41c58bae37ac3e987970efa13140e28436997b07f465e415183fa05426f5c5d70c09379e0948de68203041408081ec9bd3102c21d4de78d4207f42258cbc997719e4611417b867205ec0f649cd82f60c324e4c39708ed21161028c1b197520f641e89e110920f5c4e6483d907a0f6c1ec89c8907b21141ea883c9bcb15e406583d09a0f080c68341758c5205d26f1c1ff189a1a9c3918743069137862518ddf87220eb26eecbc501b1376e06382350505376608b811f0029375e205843e9bab00d41194dd3882610a26dec5791b7937460f182c89b9f0a242c84dab9b56065a6e6c13705810eee1dd87638ec61e526e5c3f50991372605581b69b8f03ec14f4dc5827e11026e1c13508813706141823505cd36fe64e828288e711cc205867f08e936f606582829b77129408e83271b7302ac0df4c1b894a076c098812f1a2e029c60d4473881611cc21f8399027936de19383549b670fd46d94db58022048a6d9c499099136b61c88dac825b04b42ee8cc29b6306040f64daf8df2065a266c6bd099936b633a867908ee077438b445d88ba06626d5c6f90e7536a624784769b4f0e0c04283ae9b4b09341404da3826a30326d0c7410e75136e36184da82e705cc17a4d87863a361a6cfc31d06a933960658ce49b3b092401a8d9b800e1c7a634c0ab18d1333e0138ccf002936660ae80271b2f333c0344cdd99ba13026cac6b9098d364e1c884c9098e074433a8476886b1d040b88623039e10d422d4cff840633fa6c8c2050379363e3c387909b1b0d1c0cc86f90e95362e05980d89b131ab46024d879ab2092c1aa81d103aa355a6c2c6810fbd1de63bc878f0989360e11a829700291b16093812505261cb43624d5582de35526c0c17702f200526aac3171aa935fe0be81bc8ec31e1c3b04d7d840a047462e81b69af705dc08c81ba9af319dc33f86649aef1b8c3da4d758bce1a4a6b9c567077516de2db86929ae308246b7c6bb06a935b62b382749ad714ac6b4c6c30e09359e3a58d658f2e13126b1c40b08ea19fc21f4d6186321a741a34d5f83e635742b2c3170ac93576241869b0985356e3588ca49ab3092c33a8679061a07743ef4d578fbe1a041864d558c4a0bda3d2c4b90f49354e3e387449aa3046c08a80149a9f1af426546db812214ac36186da9a9b12846a5c20b099133be67785909a93102c63043cf87c60f3a65ec4c5197a0542053c0a7024206e26a3c3830775127e357849f098d35161a28ced02a1350e5e182c6877b02e41de4d418d5e127c1fa84c6995b32b406c45db813e025c00a45658c4a05bc19884830d3607dc256878f0f221ce437b87c705ee0bd40cb81990ca2193c3f4806b0a8216a407885550f561c640768701048e0a4c2ed85650f3934fe10680e69a7b0f6c1458cfe9a7704cc1624cf98ac233e269cc3f5186934de14280b11a6b0d1c68580d89a6718d40bf829d061d34c605f87df84960a0237dc499098d117637d87de82eb05d422e4d2f84b6099a696c1d503c6058a695c133058d34a6020823e9a4f08fc1644d258a2608fa691c56d193d344635c8d109a4315841dd4d1f82e2120468ec62308b9346e27a82211a332ff42ac4d17840a04740dc43cf87220f3a68ac1870c7611da689c36707a21a1c2204d11842e2afa687c1f51a1b1a9c1a34d0b8dce1d2a684c0bf0501341e35483469a0b00a41124d03810a0e0c1d94d018ba6197a67fc6a919f60d1a67ec16702660b8a67dcc19098533e605983ba99ef1eec2c94cf581460ed2679c62f08ed1f063a687c099e300a46694cef99d21312676c6f50e9533ae2618ce98f2e1efa673c56f050133962bc828099c732b42c94ce18c46116a66fc1e302d133763e3879099b7311466ccbc501b5335e1fb859c86af0cdc1ab4cd5805e334e27d822499a31e743c74ccf807a00fc0f64ccd841e308a661c1cf0f4132b637487c098db15b41e84c47801e01a2616c2051975306e04d8014982315b42cc4c0d86ce1102604c69b177b120c2604bb18ade09fa55fc3f517a91cf639e879a8fd7041c2de82a48fd3193c27986508fcf0cec61647e5867a2afa3f1c01d18111f761978c1a8fb7082466147d9867232b224dc4b509351f5e3168c108fa30cd46364309867a0c223e5c32f188d1ca62a187288f7b1aec2cf47998bc230323c6c4f1043d0d26197834884eb0cd413a478983fe2ef2261c4ad09850ad619982b484ef0cd413b4273866a09ca3a7c32f17610d16197834486870cbc1a14459895e116222ec4af08b90eee25983ba8dfb1d3c37e474d8e9e1d3239ec74f0e791c9e3a787268dd31d3c37441cf8f32073a37cc7990df11d963cc87648e831e643c446e78f321b9a37ac7990de91cfe3a0873e8e1b1d0438646e38e821b8a36bc7410dad001e3c680068f071e343c1476d8f1a1db2370c78d0dc11dd63c687748f771ef43dd47638f7a1d8a3bdc7d10ef51f1e3ee87da8f0f1f743c3479d8fc61e72364c7e30d911e163f187848ef31f8c3bc475f8fc61d7a39cc7e30e711ede3db87c68f171edc3c547818f6e1e0239bc7b70e6d1b763e586dc8eff1f643bf476b8fb21daa380c7d70e01)) (q (ReplayFast.packedGroup 6 0xa8c187438f89b629fc346867b0b360e3c4ca858715090e3e25a84b713ea28ec51b826304be13b45138a1f071e28bc1d380ab11b228c21c7c54117a201bc3d587190ea2316c1c782ef08ae289473d8a3291b316144ef88d88e43283c50884db13e629fc346868303d619ec0ec826304be028c502866514060a042cd83550c96161c4d9895f050a212a26dca0b17e6285c5428bf71d02288c3908a7f09da136c26c85a51ce23a6c53744db8e42136c53f4e9b9d361e8c29544db8a8213b474b84da8e4329fc39085f914e51c867408a8b144613f453f85f309da15043908e710baa18fc2ac87ab14de3a5c74d472183d63a043468281096e12ec27285a509ce0e8c007823f09da3a5c5168a1d04e21c8274ec0350fc53a6e2a087190e0222d42d585a705da290473e8a8a93bf277c23f89e297e728b45fb8e8114fe3a3438387af09e22a14511854117e53a6607d81229d1b00843c64bf797ee2a121b1c3b906c52fde5058e8d17ee10945454bf797ee14fc5314bf79d1a282c53f842109da29bc74b8a2d0b4e2fdc5f94a8d877210cc4454a4b949617ec2fc8a4894972a342ff8a4a9d2f12e425d85050a06287464f8a5c9d2b341450b4e93993e0dfa748c37f06f605741fc8c8e9ce312e425b8e709d1f03ec1524e8d810a0eca5f6c5b317d91e7e30087cf0f3d3a2e25c84bb12f10d8e01d850b06c53a2622589ba9d0f324c3034e85825607f4223869b197e1302741c4e708392fe63708bf89d0312dc25d8e7f810215341d14e7d81f6354e2d982a48c9b354c3264e7b897212dc6194ca38222328c2e24e19896a12dc70c4e7981f60c8c1524d6d817235b273bcce9098539d6346867b0b3539ce67b83489bdf1a941ed8c4519d333a42c94cf799ee1d2202ecdef00b908c613882309ce303f420e498588922612737c0fb18cd18ee31d8187061939b610782df184539ae1f683d09cbb1acc30e4e25807608c23bac51314e91cbe3ba872e8b331acc30b86870b313756317847097cb2f9410f45278bf2149a046c06d0119314e282803504612fb617c82a497d32fb40c787c90de22fa253ac2b704811c462828dd489ab0adc15142a198a60882117c37100860e0210dca13054227dc51e8243140e086c1558a431c0228f450380f100461c2c3788111028638ba10dc0f100461344543822f149e086c07887030e1603b43788293022616ac0c98a6b083e29d2117c02301e2090c72e822e89a313dc2d4821f052603b4381422f9c4a1c0c10f84d509a20a4c388822e9c4b1c3c0768e249cbb098472e4d8d83ea3632203c0f50b56101a734c14900b5399e002829497eb15042ac49698d4618141a487d58e9a1f52115c2430d0a19f419d833d0b82191c330894b17ea08ac4b44e658f6e1ec2730c6a30691389611784d905250a867128a131cca0ce419d829f0542139c19e801304b62a0471082430d0a19f44fb8a2104c619845278a2904e2191c4a54e438e1e08c2712c28d1c4a13dc72141b5836a0cb272dc0351be1388619c833b1c41389673189f7140e008c514821f0e0e1ebc7128a2104c239845278a810a7629962ac864b14ea0eac72d858b14c92fb62d38bec9c4b090c51480231c4a29ac10f87090f6e1c2c37887030ee21c6407982710e52297c73285a717d217142038481075229d2732c28d1c85398e19c833b1b8d398619c833d1c81397e01a805a9cbb28841388a289cb7087472ccbfd0aa9395e2ff852a8a5316342944e5582960442729c4f51ca3007410f4e3d93d200644fb4bcb9c7a1eb21c6cbcb0719286e38f86e112cd090e50d824314360cec19e8c6e9c9f016c36986ef022138ee035806d144238ec52f4e4d8dae016a121cdcf04860dfa707ce0f11d1392e01b805a9c93008c0a38df080b3034402c4e4789ce1752172c14305c9382e19d83371c15391601b814700b5390e19c833b150e388451e4e4180ea096a71fc06b011938f636185289c770ce419e8e398a9a020412d4e37803a1e3226dc4db0a5538d62a1838c8e6735943994e2789de389a719c6c70ea938c62788d6b0f1938be19d833705c12f8e0788be29c4f16a47134e2d8eea1c2a121c33b067a147402682429c5714dc30b4e29829a016a1afc50306bd389e2fc85c29c4b0ce419d82a7820e16f4153494992ea0a144a44e2389da2fca710c5b3054125be189896e92cf01ac04848b58a82259a459c8b511660c5445f4e1f8bf223e25f1c11117c61e32172c5f305c938760118e129c3717f447c44058b5603d42024e1990f6385e43c847d1101385600682249c17382c1714e1382221bbc384821e9c23087c38487b70b85383e42a82cd11d938260f281d706760cdc7044e0d859e23b2705c67d0d16185a704c16305c1381e0148e0589fa08926e7c33b067a010411d4c6d8ac6373a1f9c3f318d910de22484369c070cc4312879c9b9307540ee8dc89a6b1a9c0ff828b1a6916ee20c84428b6f16ec2db46518c4a19426d2c015193a3692700c023043537fe2e585d3154137f60ea87169ae702e46b94dfb826a058a6fcc6770d0e166a6fbc07b00e20eba1ddc20101660eec2624df5841e0d3a6f9c01d09ee37c602d8def980e087a6f6c1870c7611d26c5c0bb017a005224ec49d0d6a362a685cd0b06910bd60b7862505e931ae1928c6a899b085c2664de78bda0b226c5c20b0995) (q (ReplayFast.packedGroup 6 0x276c436486992b22554435844511060a1c4344955889611244aa495992b621b422389589cf314541b849e187f23cf24bac9e112e939263518ed6963b1a04130830b110d2c3673c8e6e934f13d47244899961a09c458e48878a8e096a442c1d31d8502f605e813b009d21b644c8887050e21b2435c897110a0a1c43549a38b663cb24acc959050e269a4aac9a312a93cf605180e89e7709a4185825a9dcf07dc77349638bae258a4f0c8bd062625b24d6c30f0659256e4f089ad050e256a4a3c991050e251a4d1c9d9050e268a79cc5b318a93cde347868d00e301cc03881ec9e6b002400580cc9e67040c17d829e9e630a941644f2f81fa048a796cf0d08553cae09f8f0d05913ca624784709e3b074c78e4629895a18a472a493f85a224fa3bec77d0e95050601f81409e4f123c60e4ea389223a8a792c6790d0e38aa791c4e509ce15ea790c2c5058604ec11f4f1f8b961a0433c8ebe9e3b078c075443783a20d52050c20701410fa620084368143030405083e901d53c6e0f18dd69e3300ac0914f17894a06fa78ac50d0a713c4e1b38f009c8b15d47224ea388223a8a788c40d087d3c3e2e484e89e1b16f42744f0b881a10aa784c37100960b22783c5bd08553c1609e84409e0710346304f01881a10ea77fc40d17cd3bf610884ce9df705f40dc4ef9819a07b225fc1fd025212fa77bc4a50769337666e86509acf0b4c6b34cbf82561a6c65e44bf997e12fa77ac13f05913bce0ae83809de304a4480c12b120107e60fe81f9100924b635089388deb111c496408f82521a7c5b781510b1a1bd43e9808e9ddf12242634eed83a211d2574c48306322ba267dc3f50df51d3e0948cbc856704a415947338d5233ec3a742b58d420ad221cc5d708710ad60fe82b508961cca775cbcf0281181e2ec82d10c0d017600e805c9dd30f545b746418c821e72721ce430e053b562a0855517931eac3da87190e1a2f2410f4e258a16389271fc1d308812fe60818ed48f9707d418c87ca8e8b1e1c3a241c3894a345a0cec02117f238fa0cdc19b03860672773c4831aba30a40ce4ee5993e30c413e4ee393c222644edc44713b525fe4bf88271d830f5c4c84c4b98963b02770c081075d259647c896505a221f2403c80710023b7e1ea88049237218448d82cd12093b0676080ea9a8b07ec6a24edd8fd60b2276dc40f0029124e249865e9db3013411f4ed7868a1f543034ed585f60a92769c48f0816109a768c587172d3b3e2ad81ec9d9b010401f82c89d971a840fe844b0989359e0fd8d669d9312942174ec7997e13126b3c44b1acd3b165e781229d87078c0734ec1818215ea574cae918321d3a6b3c6a91ace1d3a668c21318452eb62fd8bac8c5318a46684ebf8946197a75ec10108393a1e74384c481271b84046408f8bb2181a000c0930002023a649cc9309893aee05f827c9d7307440ee80e681ff03fc1514eb7840e06da75ac113000b00140484bf781e22fda502c2b7140a29d2756c17702110a8601082a0838b11140e24dc1818e37021e1c5450785373e2f38eac97d313cc5f44bef89da2fba5f1c02317c50eee1eb83ba9837074c60d4d3783fe34da63ecdcf18f939560fb8e549c4f08047134779888a1de2759c023043d378e1458de2814f12940534d018946340269ec2011a793ac635d8c229cd715b473545bb8bce16ea17ac31705e935860fa8d609abb07dc6ae449b8d5e126a3a7c6a90e9d364e1f28d92871f042c1c743f381820fca5dfc4b7177d3abe0e881dd01d52f1e0358bc69d5b04f400a836f08813aae1ca80c5079937162f78dc49d53143428786929b6f08246db42b38bb20aca753c3231d4b092c31d4ea382fa11d2750c6870d0216fc64b4e9f83b6074c0dc4e9b8a8a0e8a1dfc04703d902e605c8567077d382e6648c3709f6382a736c5b70549396e25d80c103d9053e0fd814e9cab11fc2604c5b888a316a722c57109d11f6e1fd87da9b2712246c94e27851202c41ed8ddd18891f7635487dc9a9f085c6a74e138d56185a6d8c4b71b6135a635b8e6c98d708241a94c5b8d4237aa5fbc5a905251de635081fd0ef210da5f9c43308092f9634181e1061609841874a9185b20592519c5b10839038e50f83590a420dfc51984b9096e2a44537841f0b6210740718a959c0e285a071c0ef001a29e427880231c2613c450e8041143e0d64290814300d20dec07189fb0322294a548ca73143e12e4547c43311e128ce5398a1f06b21a3433d84b9096e148426d8a0b13f6108c5428a6f0866109453c8a3314c6115c516859b0b0e274a52bc5b30ba9294e0118be4947709741404a3788ae224a519c3a706f519a607885a90cd2389a518c24b18d5289e2708224944b006c7224a1f94ba12ec25c8c9f143928460798e548a5313c42948d69043d283e20e842a940b00441514a0380460442500c143003a392a4ffc02b0156048a4fec01d1cb527d625a84b913e727cc4c2c98510f527ce222844b10ed14a6278852892bf12dc25d807707451c86505838f871e1c844af83ab097212ec11784dd186d257e1d5837a8e43136c4fd438f8d0619ec390838f1992197a1c7c72109b6257c1c749df952a2a443258a5692bf33244af49b38cf61a2430e495f92be280454a8a910c96098c52b495f92be191432489ff04c629524afc9fd151e191c1318a5291b3) (ReplayFast.packedGroup 6 0x375c0e984c8873f19e433b8f5483970e743d684b30962072c1cf86b51b2626ea1cfc3d3073a3bbc3d641cb87a60e7461a87ad07ba2a2433884b30396072433584b1073e2664243849f1ed2131c6a584c9137a222c35c88cd042a0b4c4dc8319106e0d14145874b0b1e1be43228197021610ba1cfc39d1b261eb21cec39d146a1eb21cecdaf0f5a0f7c25583d3073a0df420984111c8a0f2c1e8839f08d6117c0ea81e9199e10ba1cecdaf0f5a0f7c1e983690c66104472284e9073a1c5c0ee8da89b470d9c6d1868707953df60c080149e5312b425984b11da626da6d7c4b3095a12c44db8ed30f5928d6247842693af0e5c794447983ba0f1c23c48d3887a10ec0f1868707a11eb625784b107a61eb46d788d3093e275a469c3d30f5a30d425884af1b5e26841ee8a890ce2072467d86b913a635344698319146a11ec32284c90b1e08541458840946b12c46d784af0f5a0f4c67d86b913a630d44d0849909920854420828b146936be1e987ad1efa0d9c25984af1b5e127c4e24daf89660f4c54483dd0f5a3df41b384af1b6608444468215107235344678c35133619c40e581c90632126467d86b50d7210bc4e189c102160b4c145886d0b1e1d2c3228dae9efb36cc0e984410cee33ea66ec4b3095e12c40e981d5190e26d41b4857507a11eb625684af096626fc25889d107be0f4c3b48cdd07a2078c7b28c0d0d0e179c1e587a9872613a2221c1e3088518ce319863709d11db606083d08ed7143c2f384e887bb2a24541858509de12cc25683dd0ed61db43d687a917de135c2aa4bef97de28aa675c4b3096212b44dd89b714731ad426347818efe1f123b4c4b3095e12c425689d106ce26fa386c58d14710f7e67584b3095a2a0c1ef870d0ed21e041ee470d8ea20e241d48a6087bf2a0c4fc83df14fa12cc2568a830b0a0f743b687a90ed61eb45158e2309ae2fba1efc4fb142a3df425984ad07be1dbc386822099d72a245418a770c8a28ac25984ad0b1633ac1ee438b896612bc1c54f7f80860dea7bec0d514553dee03b80148f03162c5154389896612bc29f838886bf12cc258835e889f1e04227438b80da0e2a7bcc0fd00293dde01b8360852716ac1494f4189523d027bac6b106a13dce24183191a793dc635284c29edf341426e8d289edb0f6c1ec897c8e67080c3994f6b867617943494dfd9bfa13227b4c21109913d9e33c83d09ecb17ac2204da1881e32726aacda11aa93d8e27b8e109b5705bc6d58d549d9f3b3c5ec4f618b7216d43494f5f8a2609027aec5af0b5a1a4a4a8c1ff0d4625441a44a498d663012523ca49148e07b27adc5e10bbe13a2685c1ff1a153d662f186169eaf178c7aac367181a078c1e84e5d8a6e3972685cd0b01b5316e1458c5a887304ac224843899a31adc6684ced99da316a7a9c5311ea5131635284c49ea714d46134f518d56197a262c20107b6131260ac2d318293d3e2e38e129e9b178c2204f4b8a321a4a7a4cc5d0371354635a84ca82f3046c08a833d193a07b40bc8d509e8f005464e804105053d1648e8809051624e23e0c1ff0f8128ce2178a3308510d1e0ff83469e87342c06c416182660582250c4a10416372a69ac3d91a693d0619586669e7f1a0433a859a9e5b14bc2998c269e57128c3334edd827e37145f38ed91db93c4e2e78e129e231a0433a859e9cef04cc1754d6d9ada35cc3b2872481c7038c53f499f8d4a07dc73b49978322065457148c39186265c18b899e9213228448f831712112fa600f8be89e07179c78842b385a20aca780c5e71e010ef62b383bc98071ad46014ea38c663a8a771c5e71e053b6628e8ed88b7704e42dd422b89e608aa21ac4af086937861f18de08d8b04a43624b518bf617f42ff8b509daf118c0c44ec39e562f9a743c15703d926164c289349c7f0d9c6e24e3583b611d2675c76b0f5a134a486c17102de243242dc6a519d6164237ac6f510c6111442d46f588961bd26f5c4fb1e29343e44281628f831f046864b4b9232240c16789348f831f045a54cf780de38d228bc517047d33be27b8b4699271a9473b4b49978205a2589c46b07592bee2a3857a958b1a9c67b8d0e833b2b145a48afb162613c40ce4c5b8d4e0d225a5c6a70b2117ee5928b490bf62d2a60bc6a519dd2ef610186a9098a3064683458f8d4e163c3e08d0c9363041c215473d9aba1cf46aa49ab9e0613a24d2c6a1088a324c62d495d807608ca4abc69708962ef24a9c0b30162254a4a8c7d51bd520ce10184c4904f20cc413494f8652128c628494d8d42175c2228e86929323e440e82d30fe1251e40e88f9059e20624a0ce3f17a921261948c50908720a418c87f6904f209c406483392920a2c1448940905b1a0433c8c16902320cc4168810904f209c143881c906720cc1448285134920ce4a6828b12ad20b6416828710852056419881513620a144ae4815902a2542419c833109120c64a389ab10620a244a74a0f891e283a419c815106533763438f131c892d7e132835500ea074458e4b5d81fa109a4edc7eb1cfa10a24ecc36b009d256e61181d3058d25661fd83ae92ab120c66e489784a2020a1f8c21501820fc4075489596be161c5ae48839aa61fac215486d8d460d12314c3310c5121ae771886b1106225a435c44b08922762434c86910da25544358883888a2252436c86912b6)))) (q (q (ReplayFast.packedGroup 6 0x215c1458860950f0cb413645cd8d0e19e430e43a1818a0e822e3c5c70b9a13a24cac32715c1235e46b858d1da1235e5ca858b174523565d68baa854f1adc15348c98272103c4e44179840a05e40b2485191ae214446488d50256111c6a2496d932a36ac4b64a8186ea0ddc2ce88f694f7103c21549858dea2612535c44511e9299647282891011297e28c85e306e129661388541179a000c1234a4f83623c62521c3291ab528f664e824d04f91d863b080b8946b0dc427183a29453128c21749bb89ce26ea510c1e30505286e1b68eff09d1284e0ea8282941f08445ea441986da04e421f841909d1281e507842e93ef12641da49e984da01d413242ef85de399c12443a187421c5a4eac56d1cf1274e09a89c98bc610fa22dc62302e2116a4e2c1f708fe130a4e1c5ef1de9270650d88b482c3083c0b049bd84a618e418749bb849e1f924dcc5051cad26860a68e4a933700d4714421d843a327a232c465031126666b58e8c932f078c0ea8065023e058a469c16f062e06621a9c6b706a5116e0fb847f1ee2363c22d48cf801600940148d2e919b202c145891e918331642ea489389ea09c42c58ed4911b0ca41aa43b18e961d941ec85610166351c05983d90e961b9c06c8085076121b625c8d748ce308243384839804e3de241bc33302521bf23eac69d02e212046c64707816634d236cc6bb06a11abe1948f748cdb0aa4173464d8d021a3433c8ea918410a9e16d85e50c390a4e35284c507b633a2115c0f5052508a677581ec8443138c26f8538843b2f9c5dd41df8bca0b12049cc970b3502360468a290c9a0cf446d408d95020ce419e8e3914be14fc10e89f7011a024c509825d149e08ac51e822903bd024e514821d13ee024c06889e9011a0cf419c8e3914be2a0429f824304420a9c38185870e1e29ec712866c812708744fb833d067238e452f8a810d5e293c12e80928d5f023410e89f71502090c19d833d062209b41158a3d03be237470586ae83bf0c444fb81d703be0cf43ea408d867a0ce471c8a5f150208744fb8e3b0a7e28a40468289050a0a9c509825d149e08ac51e86d90f661b843838229140d1c1e00f818f01211b66540821d13ee0cf419c8e3914be14fc1538a1304ba293c0eb81df066e2c542698a870c7e33240db8908854f13d472c8220811b08744fb833d067238e452f8a81011a024e50982210042024c385408d950208744fb825d149e08ac0468a3c84570ce419d82a71c42398c5358a8717d2281a046c70704ba293c19e83391c72297c540853f011a08a66648a870b5208aa046ca4f067a0ce471c8a5f150208744fb8e3b0a7e28a412181d703be0cec19b8a07036e007c078818f011a1b6437186bf0f6a08a42aa828711811c1e54084f309da2a1c53d8e21147a33c419e83391c72297c10e89f71c76090c4f48e3d006a023436c86bf01ea03c45358423140d0876514825f142609845278a8109ea087438387af067a0ce471c8a5f0a7e29923eaca07036e063c457470d8026002c09146af8556290a336c37714b119361218271144116be4cb8ab903262b02246c5c31cca1552245ce43043d11b623684670851082e10584ce8887074c61144138bc610ea1eec5d11e1d085619e85770d25072e3ea8443093212cc20984af07a61f5461a899b0396170433681c90cd613247b48d4b098e085444688cf0d6a1ae43578839138627044e2828b05a60c641ee834888870f4c3ea81cb091613e424685af03a2074c108864d098e21b433b867508ee110c20b8441076a0e041b7870c8c9b12243ea45af87a620dc3ea448d87a61f5441b83d30faa074444984b107a61f5424684130966233420b84890396122c27c83d30faa0dec1c08043098e19d423b870d0769122e1e987d5091a104c25984b10b5e20dc0e982110916321c466448b990e110e1e987d5091630d420981cb0b8219b425981c90cd612c44cc89bd11160c6424384c719d61ae4169844313710f761ee864c8b5f0f4c3ea81cb11a616bc2d884871dda1322246c48d1a95234e1e987d5106e074431984e9090e2722245c6af0916131a449c48710db11d433a84c6906f121c26447d5882612b4259897c830b06147be470d804a3dea338c3271add19be09a858f840a058a22ec45d0c9d104e209867107a6123c6d6444387ba193443644138ce20f4c386841308861af41cf83d30b1e11e624c8f6888870f4c33884af095a12c422144138ce212bc25884ad07a6104c221c39f13a1104e38684b10ce21ae4257847913a61af44d083dd0396110c27c8412888719c4221867907a636cc24c8cdd0f5237f21eec1cb0b8219bc0e4866b0b0a162c1ee470d8ce211e425784b1095a274435a89d488f319c41e9839e888711e422184b1095e260a221c671039616c433c867707a60d9c2214479839616c433886790cea0f4c1c883cb08f21c5a221c44307a119c63ea867103960f4c38647d58ce20d9c3388f010ce21f543d683d31c8a0f440f183931eca13a23eac1cb07a613e41bd47ad87a60eb2338c7ad0ce212b425884af13a20f4c6ef47ad8ce212c425684af091e2742338c4990ce11c3620f839c8ce30f4c263458f895e12c44d082d31125104e3868a9286a70b7c107835287bf178c60643dd86921f54301439d86ce234a0e5c3d30f5a0e7477781cb073a1eb41e98677090e) (q (ReplayFast.packedGroup 6 0x9843b94be394fe050c23d8a0b085239ec50b8be3148128d673d82c892bf29a423d83d3075a0f4c1b2847b097212dc25d83b507020dec03b804314690d9634481e708f60d942148e7b059214fc30984f90d0623044a782e286cb0d944af4c0b8866302a1b2c53f084628745378a730076142c21983650eae1d5436586c7080a29045da82a912b9257e70a8a5d0a220ddc1b98c3b006229a44f68f8112bd388e00889fe92ff12d425c898492bf285c54289ed09ea1f8a010ca8b13f600847b14957896a12ec4bf453f8a7e255c23d8a5d06e6257c50c453f9796388c545847b1ce2169429f850b143914fe27b8a850b8a1f0c380853f0a823bd65318e811445388e542864515152f2e70a8a16943311ec50c495f876a39c4273895e94330dcc1d64957945a385453f8a8b14323a5c542858717963bd23b9c3a7143a29fc5118271150a1dcc4ab8e229c2b38547c2ccd509f611ec25c84b7044a00345194e15871e11ec25c84b7085e28cc27e8e14941b291c4f7814714193e0e0118e309f03035c5164a5580c200523c5c6450c922952242c78b09093b060958ec09efb0de45344e71885e39c42134a1989de13c450c45a78b4e16a47bdca6f1cf629027bcc6ad0b3d3da65508dbe9d0f002c007807d00d2057c7434e89804a365a471c28511c5224676c8dc4911739dc4488445111539de2238e8885df16a427986470a8217143e1871901da0bba064c0c501923762283c507027210f23e5c4f90c26295a3dcc8bb0902262a295c7490f761a642b183db1ee631b429585928f3b39dc16442e59c6e0074381870b0e0a1c3c36a86c30e220aa41724767893210ba3afc0851a6d070e05581c28dd30f8c59d40d98402036236dc4810f95190e1088db28beb080405882890d4a12b42b187670ebe1c9c37487b9189a09dc06d80d918da164c01a80190a8213b42ac87ab0f661c6438786d50dc222d4388805b12ce05bc41b452b8aa60a242b1820101621a9425683350e961d0c3cb86e70e46131426180db01b2313413b8643003201ac282879d0bea1b6a172c52b05ca016a7aacbc102c50efe02583be9e9f14d429884e89dbf36040dc4c7f840a31fc0db4ed58a6e3b5268ec22718ee144c0714cdb81920052660c30f03da09e466047cb82e233843a287ca8fc30f6c1008cda8f0f0f6476f4507887637142f382a286c3188c1b283610a0e0ee43f087871a393d2e311847d0f3a1e3c2604f35890e132c0e98dd69e1f0cac0df4f018a263be277dc54b09d139a600d8e688a2b14547a54e21882a16cc0844dcb8422372a354c12b0d523882230c5b908c2107277ccbe10a960f7277ac64509a5345e01185a91ec530463598c10963b0c8c09149a39a2e0eba2d0c6810b4125560fb8954916713844d1408f85a2023a143c563050d1f5619f88b28d1f0c643ea464d8d1e1932249c62f092501d603a8b1c8df71ad437d4ed182fe3b42419c6a91065316e35d8c0482c30b640b04bc983fe316a2b8c5df1e9d0e862b883a094cf072c53349558d3625524d1c4e51345023e225808e96a30b2c5a8495789ea2f220e2c6a103891f9e2f487e683e307c44ab49d981922762772cce51dc9345e1da84950745341e08e8db89857341c6158276892305f42488d169bbb37742614d7f8d7233ea671c2091afd2ebe352856119c62eba685c0b31a153bbe2418cfe9dd712241d14c118a6e3042221c2c3058219dc22146a38d46342a76ace2b0c3617941704ed1852e0c3a401c809100611144024c798a2631e2763c5cf0cfe3d4c7094e738a0a13c42954ac78d0e19e430b45e18bc2147a2d7c5af158d33b641c8164954f051c0a58aa68d4f1a9c739414f83f633b40a747d98fbe07743ec4e2b8d6638aa67bc75119ed3b0e2f282c689831a6c2604c6b863e31aa760c1fd1d8d39563508e5499b3080466c4c99862e32621c3c3870d7d2236358888c9d1b08140db81db02c9399e1368267063a096a143c6a7050e164a732c6b706a929261fb8a48886b0cbc21a874b1ac139662f286189caf1794161496f8c3623e2204c4b1095e102237fc4f50a7e1bfc10f48b3916625ba725c50b0915391e35b83509c8710ac32e842892bb142c4ae4e3d89320f4c7b44e3b8a6e0dfa4b6c20f05b204cc4b682c49c5304ac710c4471979382e35b8db6886f1ac4190843718e537f635f86cd00b536be25183ac9b5b128c1d94dab826a10f2328c3170ca1126e108849a9b5302ac1d94c258ada0f2a296c2db0bca0b140e98c2481271374272852d0125363e5dd8dbc9b1b08140bd48b3863222ca4b7c96f116535d610786bb05b2308a6b5c2051df5352e006800b034e06226a3c8e3050a246246fc15112650f161e28f34912f060c44b43bd91be0ef448a4d4580fe0e8a180c54b0602096a1dec76307792336466893a9a6b23b447b828711b511ce247847282a3201414488e28253112c09482d102a134be0388ef899d723b43fd828511b533a614488da99bb214c14487ee9427284c1aa4c8d86da17bc761497591ee23b414587fa92db19dc611485192ea25b44284c87853616fa103c6750b7d02566c0820703da03ac04a8bc2981b09ec1334be9808632325e6c54d08be0e8a5d6c4df1c8d2496760892495030dd41bb88d71501212631888489757270c0838be69573075433c82809527093c1324a898fde) (ReplayFast.packedGroup 6 0x29e420f8a6f013612e425d837706f229745468a688d0701b44fd84db14c6008453c841f14de026c33d84b90d1212ec4fa88f90c3a0ddc52e843312f20ee47be406d804229e420f8a6f013612e42128a73141601b435f80e306ee184c52e8a4508661a0a35fc06d12fe29ca341c14b10ed197e4f98f8280db008453c841f14de109450580f3003e01b404d81e703b2050c0b281111c0e1bac3778a170ee21c2435f81470a531e3453f4147806229cc0108a79083e29bc04d837714ba2fcc01d86ca81c729fc74b809b0be63e0c54a406d80da01ac77a409b93da29cc071809b029a2a2c0a384f71be627f401b8a1e813729cc0108a79083e038c0a3801d013629bc2948a0b0da61bbc50845299336268450f44db80420ea453c40e394e6038c4f6438f888a23c2071c4b911e2291407184b514d623e20f5c37d0a2214e20f0c4e10a71038e2f980e30c26051c00e8a8b09ee169c7084147828e285a071c1470cf61a2430b865f0292038c50b41bb888a23e2071ca7f01c61a0c71b4147828e1a241c7867b03761c820a3c38f028e12e425a852903c207ac0f381d913e6291a0a3c6ed0a5206ec1c7814709f61dcc3ba8c3709b51dd629488548ee70e3c0dd85290d1219ec30c897e8e43186447c41478d1219ec30c8a7f0e42292c0a388628ddb1a241c7867b037618644f88e1b13dd14a61c781e703b205a20ddc9ed071e29140108a79083e29bc0108a79084a06ec1c781d903ce05940108a79084a282c539814714221bb4367877f1336287c4fa8a96871f079c0ec838f02c614a43908a7313da17760a488548acf3244164452989f60894004802d071e008453c868d03d61ddc14187730ace177432e8f390a5117762b381e703b21a240b1842b146a0b9a2b3c1d903d6039c3098567064e1dd22b3c1e703b2058c0f5868d0506039c25a84b909561a2425b84bb085639ec16482e106521e2c411881f1042209440c87f7101a20a43f88447066617740fb85670d363d2a3c5ca2d13da03444fd47738eee0e3c0f3867b0972076434484b706aa058c17582e10c261dcc164477783b207ac27d8225005a039c004838f0d1a19ec692828104ba0d540f381d902c60bac3baca2d0a6e25d23b9cc3308551b2e520877514391a0e60386828d2301043ba4683803a397a32fc02114f21094505452983ce07640b1802114f2079c344865d0c26175417384e51a4d0d960048db4813700842128a78804314a404d8a7f004229cc2ff88f88043026c01089b285571ee424188a684b333c450b41bb9416006c4f6409b8042079c25c8689097614a404d81bb04b2327c1bb8123058e00c432f83650846332450b82ab14e627b40a6801d00b50aae36680ed143e290453782ab04550d9612c812308f6109c1b28a188cbf11ec25c84b70cbd096604d8a5c8377026c23d84b9096e28cc0088a5d024712e425d85a4813714a4010847b03ce12e40ec8689096e026c73d82c502460594519801114e6282c520814b10de0aac7af8a1c824729cc04d8689004219ec21186190a52386c545409b94e629bc0dd847b0852109c29486830042332450e851303ce1a2434882c50b6613a473e80fb06b2076421986cb02d20df41fb83f901363a041d38266813711ec04d802b0765026e0f380210d120b1407d867b097212dc0918c6b0136360c40889e7145e053451b409b83d6078412c809b01051b2e289868d03d601040138015047e095c140469188f610a421385290d06332450e8bb518f2285c5378a4113da2fcc0a68037003a39343bb46838d0629cc6058a6e8d0711ec213842900421a240f38227058e2ed452087570d960aac4ae465f98662ed421345a58a220dc2294c021148910162198c0b1c66101226dc1eb03ce07640f08a0c837713e43b94021897212ec0dd8c9f044e1a44341867b0042347407184f90c2632441fb837d1a52136c62d82ea89b706ec34186910cf6008468e822701c612e425d8c9f09f2184c64883f706fa34a423d815d1b1223020d8c027024500860dd847b085e109c07e8e71097212ec64f8e9109c21a242948c910b4a06c426d85f300410b7e16f82db0246002412041b1897211ec21786830cf612d432f811d0362198c70c878b132626242238a728cbf06ec25c84bb193e11ec2178e911ce2138421380fd1cf61a0c33d84b5096e3c640ae837d07ee32445f2865f05be0cb43c58993131e11fc45f477388f6138473844db89b61dca3c5c47b0f16277a26dc4db142d1dce23d8a17085e0e3e66a838e8a5338ac27285290a7f0fdc1be45279d2e149a294c15d004e323c69482eb0fb6048a26dc1bb044e3e140714365897212dc25d800f00220b9674183a2838b028c03441bb86ca29fc50e81bb0be607145e58e730f461c6438782e509b627ec5428a2d14b2098451142e59d2e3e0a0e2c1bb0be60d9450e8e15142e29fc2788e730f4e1ebc5288a850c962f445fa8ef483770d9450e8a7f0a7e3854165868d03d61dcc1418a170376282c73a8a730cf607641aa84b5097228b4434815d05c906ee53f84f11d2e170423d84b5097207640f0810b004606ec5288a2d032623e429488bb1172294c07981c4914f11f445342e59d2e285c4f684f1006a0b923b9c36512be1dcc53f83f7096a12e4539886b150a161c516477392be0d9470a8be30216136c50b8a2d13f6))) (q (ReplayFast.packedGroup 6 0x27c62b589f0945f14cc27447758eea13a20fec1fd134928b617e84ea8b3314dc2cc4a238c5e0962233c6810cc9114e33f8466827f0cec09f42438486114a448c891138524be19d8bc3002a07b408182c8922f217c48c82cd120517ae48b89188b7724bc4328447126d04e609c85ba8a3f13a42f5851e8a8723fc16789148097012c09a8370871b0a84080842a830b01fc0c283a286c70dbc00a406f8a8601bc1dc838d06c5287e47c88ed11ea359c42a446188c210aa2f8c50f0be119a659a866915c528764ee8d3a9437078c0ea81648ab7078c2ad8282943337445ec4a17891239fa508c9dd059128361048eb09417153c27445bb881e10f220ccdcf083216ea48bc857088e245a31cc6390c6a3d3a501c4b7184127ee27c84bb0ba927d625d84bd085506ee0dd82588c331a1c33c861893e720e410d8100935314447b24361867209641b089a888cf153c3b543038606119c6a549f18ad20f7479249ef872a1c5a2d0c6750b411de63bc88f8808b0114120488b801e222a4f6c6ab0971279e2418e84826304c402749e584f20b224d7c2bd04b1141e0e08506911322244d749a98c6a13a2445c009111521b643685eb09d1222644484471351147e1b6851e8a2b0cf428a8c3091ab2db446a44938d56124a4efc45f1cfd27762f685e909d108a60d0822893af15dc2b983dd158d26ce2a482589343174c2744991875610ba4bfc60b0c2209623bcc87d130e1de44c8497d80f203324afceb91d6d255e1d783b5127f123c73f4923959e03540688aac8cc31aac33048a7848236045e181ec911700447a34877923a111448b486f8d7632923d2c2050f490a7614e84e8870f3d6c1c3486b8d62284a433ca1b193d218e0af815703d903ae10980ea908303ec00a481f8c8a192c59a445d82e2188c22e480d8c661dc23edcbc117e11f5e47c893f10cd1ee63dc870a8f93061423a41e983ae07a407547c58c6611c23e1c6770d0e167a3dcc01f0de21b8475a47b1831207b23d3c9bb09d10bfe13382ff04d91e2e09e843c8f0315ec25a477f87ba051a3bbc07f00f6054a3bacc1d07451dce25a82a28ee315241d141bb8c6606ea390c7eb1a2a30ca376c10100291bae0c1817f00291b4e09b81088d970cec09981ec8d873b2c60c8c148d7f1dac782469399020eba346c40b13ad095e12b81831aad198e13c81ec8c630be43f54049809201140f64527804e149a190c6310642198a065c0cb1cd51a2622586a10c0e2f7c094468380fa07b233dc1ed1b02149a32fc3fb19e916de2f1861c8a5b0cdc29684b9096a3bea09fc5ef027e3b745d580151b16060c0f645b591d2383447c4001800233021dfc001077d169e0008d968b470004744455580023c0228ac0010a2914a60008e868a4f00047624509800234ba27bc0011b1905e60008178812b000404a4229800208a210ac001042913ae0008e6c89b700047674071800201c225ec0011ec112ee0008f5c897300047b541538002054a25bc0011d5112d600085b682f700040bd410180020402255c001199d125e0008d98891b00043eb4453800231da226c00118f9100e0008c38870f000461e438580022f821b0c00118250d760008bd286b700042d142a180022f3a12cc0010d2507b600081ec83cf0cac0be84971b2107661028e9f02c906ee0008f611d79051e7ad8618824700040cf8ec481c700042a38ef8813713942da8d29059101b60208d2480430f6c491400194e601b454585a701360004010814300c2038c52e812314fe13bc2fc85c30f02114a071c0e3013600840a1800100da2a2c2d3814708a61dfc3e285c309d613dc74a4147828601b4545809b0bfa17e45228a7f02ba0de42158a0b14d210041dc8f7b14c603c426d8a8513f60a8412c40e3800212d425d897c8043000425a84bb12fa00040368a8b0b4e026c0108a790cf612d434484b7028e29a41bc837514fe185c52e84ef0bf2038c4ee8385074a298a0a3c06d1516169c04d814714ba010c0918a7f09de17e42e187c50d86149c2c28a84828f00041dc8a631d02288c54284b9096a01b454585a709e615044f980e38b861f0c3e487010f060d6c226400180da2a2c2d3809b0cf61a2407185f30c2e38ac1bb837914ba29a425e8001028e0f541dc8a631d02288c54284f30a8212320a3c4b9097603ce43a844712f1000604d84b50976019c00089571eda207a071c09b01c60ddc1bc8a5d14d212f40798067000206ec745400180da2a2c2d389e5004212e425584b707aa0f5c1dc8a631d02136c5118a8513f613cc2a085550f561ecc3d887190d821c0437087b7116a14241ae835b000217140b78361108103ce534868d0cf612d425c80f307aa167c43540f3897212ec44540e380da2a2c70f8a7e80db008453c81e703b2038c036842502c901b60718143004229e420f8a6f0136381c0ae8a17141603cc0118a030dde1c24294809b14e6038c0ae8a0b1c0e285c0a1802114f2107c53780f314061bac3b8802300da27ec26d8a63097212ec1bb8a5d0866100c4bc8147070d038e03689fb09b6298c0108a79083e29bc04d84b5097212ec53980e30cbe0ddc1bc86bf14ba29a421983b91cee26da32fc4b9096a026c5398e07142e008453c8425141629fc74b865e81c7008453c8683084a282c30980e28d071a0c53946bf80da27ec26d8a630042) (q (ReplayFast.packedGroup 6 0x5405f880d072e3d3c20d8c8694ff009c4dd8bc30136109a532c8ff14b913fe75181b0817f1dc474d84b8812b0b841758f1d00c60dec2f283af10ca2b1c27f809505923bdc74c409580860bac17085e5067614746178ed9017e0a0404a8c8114ca16fa53cca65084d29be1c983dc8d5323c447a88550d5223b2535c8f511de0f5447b491b90aa23b416988f8922f092c196474f92361d3c1ea891694cb03f40d849b181f626c24a6c8f719d21fea403c6b70bca2532047c08f100d298e52382c894a328dc1524a4b8052334c44f497f8a96151c4bf49df946e354a4ddc9ad094a06c249ece2f12fd24ee2948020907b054441e493996ce17e45b5485d8d0e17ea047c021011e2172495cd8f1bc9249656d818f15e9244612789ba920b07b413c8ec28d27138c26f869292032a0453748ff9e0e281a451c3770ed9227e7bf806890cb19fc33a861690c339fc1d9485d920a24cc5b7886090b30ebc4ef83b483c313940f047fd844229623a7c85911fe0b3448a45fb8a1626b47a3882687f732f43a78900833b0fec0ce415196a217ec59385f91651023e66e8151011e1ff414488dc909b22ac49a893d0e7a244222dc44b109a217422d8864900f299449c4021900e0084492484d9146227c774884c8f0f24ac49d8933197e2182010c8070f0e0082513ce4507a128665508282803f2b0c00f8ae4937b376c6d2459b96862be42788ac315ca2d040c8859a80df2cdc59c8b05167601bc58849bb846e13a2334c669163d26b60068c7a93473b6428e8ee48a530fdc0654497960a2be42948ae481f303e40d0849692b337e46a1494d85b6256a0dbc1d3036d24be2238ec0919f04cc798452b851614aa461c3d5175d026e2de809a916713d45fa45f587b617d244cc4df1375224e27388b28faf00bc513468d83ee302231bc6370d19095e061825686431ac4190424387b233e2113c227048504b6258812c886b120421a44db867a136a3eac3f318951f0614587c08f7332346e246ff840a3d222cdcaf915861ee410f45298a0a3e0a0d2c1ad034a168a07cc1b101f2125a285c00b188d03366fb80cc88830f5c4a6429d802a05fe0bf829c81971674065853307973de478f8c968197167467880ca877329642738a06819716741bb844100ca0184065806d077202141e5815d02be055c10d8071002a1f0c6e18efd0b3a14cc29b852908562eb42ea8e2102fe39042854529820e10541648c970f7a0b8a285c59d0a6614bc29b8f110b36175452b88c10b620ea42858529071f23e41c788f48b3710bc21583a9082a166a294c8931741142e5728b05168a2be459b8b21167a2ce4011850b0b561bfa1e5c44108661674065806d0f861104695853707e616d46758b2287731674065806d0882018403283770a6e1f0c1f9826704da0ee40af815707960b8c19b87bd063a054c44343cb86760b240a982f9110e24bc71c83cb01990ee622083b908671aec66643b98882167403083b9023a099c4d682511bb10ee62ce844104ce018403285330a5e0ee477087da8773099c4d68a4b146e26f412884e91782005420a810882a701e4294410180f201f40a940cb8b3a1f0c220806100ca14cc29785370ade316c6d287d7019626ec27482e305362862065c4410b3a1f0c62d87d702be15bc03080651b4a04bc00983770196370c2978c79113202ac62d8f111186316c19e859d049e092c13c826109b604046d88d450faa24245b98b7516e22ddc1dc843312f11f565c48b9116f21f545c648c392b209923eac7d50772230a44cc33d04ce092c13c88a713591f5e2b7806100ca369409785330a5e05e43eb8c7917b2045c50d47d7802629443f3829709d20cb454944418b3a14dc53182e714d61ef42b486bb0b3a30d453189a300da0ddc29b87c307e61b64611831d03a6233c2208069001e096c539898516ca1f5c44c889396062c245c88893163129ce4c28b3e94d735fc2ce837714c614dc174887316ca0fcc53580250f8629be034800f1e0a2612535ca6304ce29ac35c8d9517b6167c2b483af01023baa535c59d0a6e0ba44398b65130a16741bb87c307e6110421d81db03a6078c0f285a71cd6002c1d78bcd0769298e2ce89a300da14cc3e183f30676298c35d87bd0ad2325c4ad8a6b04ca099c1a580250b4601a40ee812311663b32535c56906760fcc5228d6f04da074403a82991c81291618e834b119e29142d34a638b3a268c29b82eb14c529a671c83ae94c7167419d806d0a6614bc3e183f305860b1c0ed81d30b46169c1338a37119e1a4e2738692934716741bb83f30ade316c065888b00d2009413682670496093c00589a3065929765a38b2115f2345c5724a59875e0e8c529c48f0769283e35c8a0e8e5f3b34497422b880e1cbc1154a5197860b12525c26d05fe0cb2523c267146e096a513ca271d1d28de13382f904d926b66788a8692b33b44196493f864a1fac721465f897a10fa186c25d13590a7614e830c87f72614782843f06de3b6a1f9c0a307f628dc1bb83f30cbe256467888d9927e099a0c1c01303062362505ca8106f5171e2e98c96853b094c14e830a827b04f421f459b992e282a049c6ad0126166c2b485c7158d291603e825a948310a40808a3288c3118421743fb87f63cf251bc3fb0b3924263ea8908946b14dc2ce486d90da09624aac31712a9) (ReplayFast.packedGroup 6 0x142a114c2e705c20cdc35b83550a4e08a420984231eb1068e329862f0ee20eca075c3f900c502865fc82a5060a09a204ac06307f226b404a83370142009c64781b100d2082401f803d095605ec0d081a315c20d5433b86b705ce0b246a980cf8fd6109a050c09500c60de405080eb0d6e2cfc69c80cf0b6e084e47a88f1088e2152067c063012a033c7038379014203ac2e785c90d6e007c19b860b04ce09b418e859b12fe291424783dd0c7a08520f4c4131bd2107c1d9841b074503ae1738b3f164623e42ff8b42819f018c050837506f226b421581c101d600a4682806909c200fc5038f4d019d03ae06785f314b9033e17380c182a223e205fc33706960c743d840a180c60dd46e2809506f20a9c69c8a72812b018c1ba8379135a0f4c04a80a1004e323c03483e313760ecc05f82e10b9a186c0f485e10ba217246408266817f0ecc01e803f006217947618ecd0596030430884231aa637b405f40c19e260ecc1c18f4d036212740c5802700a22b1c43284270c2e3d1c2de841d0fd61a5422a817b035627341228b2b018235b459f8b41168a192c4448d0b102d03065a18b3716822d143a9864b090a1d52050c09500c60dd41bc80a10c3607a41fa83e3167e099c13683110182104c205841f10c1030600f83d301820e942cd40c1876611ec2f580bb99fe23d2050c06306ea0b841fa8dc50596018c1e980510d51025617586b480c7025403180eb0176332c1d780a10181025629483af00c6025428580c119e2084c54080cf0726296426f84e70a9a1f921c9cc7914b20e5c11086b7017d06762a2854908060882067c3930cd10286678821280c7018c0148cd30181018e1d7885100c6067448d853101420ed416583af11b20f743fe40a1876a02541d7852901422362031c19d012a018c540891b0be62c045ca8b8715aa13c4067419d80c62d8c175819d1e3a0ebc170833b0182183430a841b012a14a41cd8a811bca0e5427f419d818214a404a83b9075d033e28189988183282c04acb3b00c7033c67880c11502018c1d7809507be37942858212827f14c43bf40cf94160306031809507be292c06083771bca142c10983ae8183025403183af06f60f1c075850b14960304153819c81830dec03180cf012b025403180eb01760ebc665813f042502560318c351275018e35e8f1d00c603041f88095075e14a468987d5150237943b6837b0cf215142ba880d0a6a1dfa406c91b10d22d923eac6bd00c602541d787d50ffa0e4c3c08a628ffb186c30c88a28e9f1d3c1d74063875e018c540837b19e21d3e46c83b483d300a43fe40638d7a3c740f48095075e14a43ea8c0316460ed43a7853100c6183c304841b07b9018e1d780950d7a1f5403187fd101a21462a68266901b1af478e87d50a52025460180630ffa2c8c1da874f06ee3d344068a591dee004c0d8480d901a29623a7c37b0c36107c10e874e8ffb334c68284fd0c351d3e761874e8fab025435a46bd812a292c29486bd01421f54591891b0a6226b41d78393076a26ec1ee85f30c323d5c53247d58a521af40508095075e0dec1b483670faa1bec35a47d58faa29bc30d47d59236261459247818a620f7235ec52913ee008235ac91b1645084e133854d1ccd03e63588a2281432a046f28826812b0ebc04a80f901421adc10980eb01760cdc78e8eaf1cb6017c35a86130c1a14c420d87d50746100c2478469084d1ad61bd8a5f14b2106e2a289b281f30254050850b05b60ebc52580f9033b24ac1c98e6681430254050819d066e3c7475782131cb603ac05d85290ffa282a0cec0a115020254294850b033a33c4110841b0cd337947334217864e338a0ceca0b014103e604a83af1276133462786bd042e285c0ce82668143025419b852901420ddc11080f91d5e3c7410980eb1cb602ec52c4519891e374a07cc529012a0b9c6e281e1075e26b420d80f9072211965198a070946331a20dc50b0a521ff21efc0c101d50a5e3fd88f7045f0f6c47a40f9935a0cdc01381b100d2082401e80f907a219e4654419d935a142c19b80290b4e36dc18e8464827f341426f8a5881430b9c04a80a106f6033e61a836714e5028661a85290042332c10980eb01760dec031805f1e3a033c1d78ed9027e08bc26e85191bce341400a82971c72067204ac2eb05c217941d78529012a0ddc29a80a11e3a017c031841a814302541bb82e11b8a0bac3098cf10be60ebc294850b01421ad46f283931e9e26b42858a7f14c90256505809481432a0428588271bca1ad204ac2eb150a0ebc1c98a63150a1e041758ac70eda0da417085e50c2e1a5470988651e3a018c02f83af05960e5400a833b1d5e396c0f783df0142300c15485f30a5201444d882c91db23b941228669021629e404a847b061a34c44848b3110a119a652e830d1a622d0c59f89090cd12a1629482eb0f02300c5354781875e0bac17085290a161ad41c9878114c70dec1b483dc8f03292c2f98ac71eae0dec4d6804300d2009c53246b580421ad42638489017d13fe0368a6288372a141cdc06300be3c7429886130c2a33c42f2841b073602047a7878100da303468443b985c20ddc6e282eb0c26185428589ad104e379405f83971e9e13fc1dc4a858eda37947558e4500da005414d82c88f030cec75d87810591203600985f314c9106e29885350bca))))) (q (q (q (ReplayFast.packedGroup 6 0x4476b83be834f2eec1bf4049801e062402441a593ba0b0a0a5c14d02962a7a0cfcf2118dd061e27c853882833d3c2a3854b0709048e76c837c81d723e447a844b10a9038e5f38bbb087610f428d855681c31acc25c40df8ac6305a06ec42b08be10ba065c1410196211c1ec89ca81970f541ed883e812f185c25e8f4e812b158c2b088b0811f2f9c037c5791cf1018e0b8845880bf0da43d4404383b606da01fc1af034e07b201ec063014600f403180251c4601a201ec03d007e018c042802519a6086a01fc063007e010c07080dd0542017a021c03f00c6009406f8068807f018c051803f00c600f41bc80cb004a01a4020806f0086183c309808f06a2098465b894c811f00f41bc80ea80df018c0128069008200f401f837906ee010c29886090c1e0f74071841b00dd010e0318025135a00f401f84f9012e0de406583770442078435f80430baa127c055821908ca18bc4a74043807a018c1bc80cb03c200944d684f90b4e17542518465162610a201fc063004a00fc0708069012a018c01e802519a6018c012803f01c201a402089ad007a0ddc04785310a6a0de4065805103a63d340ea842f0856118423d81ad08021bec50388ff091e0ea4251821909ce177c1e686b7100e1dfc12c82cb069615ec1328309048a008410983df0f0e1a941fd839a807f018c0518063008600942d38123007a0ddc0478063004a01a401f8f4d0082169c4d680430a6214d42f9809706f2032c217842b034a118c20e8c3303120ea427385df079a334c52e8187104e15ec35b81ba830f018c012824b196d023e0318025030e0384034808f012b06a41b2408f80c600940c380e1135a075401e83790196078404b837700a2025421783a9079a281c3b38dc51e0a1a1c7a3808e830f018c04b80250086061c15081230955061e0318043007a0de406581e1012e0ddc0128095071a10bc215805f034a169c2318a0703123c1433b86871b3e17ea04bc0970a1502560318025012a038403480df00c603840ea803d06f2032c1bb842f07520f3424c817b80422cea04ac063004a010c1c6805f0b4e048c031803d00860e341bc80cb03c20ddc04a405f80be176a04aca071b8a0b9c0728b228087077406e85a2807b00f40518062807b018c0128069012a05ec35b8db706ca018c012806900860dec1d5822900c6009403480950a52071401e81870be617442e48a19129a125c5a14187833e018a0bdc063004a01a404a817b03d2061c06fc0df06c9061e04a817b0b9a018c01285290bf602ac0348043007e07a47a6803d135a0dec1fa83ab043207b430d8a330b9e061c484832d165505ee031802500d202ac1b2806302f60e9c1d580ab07ea02540e281fd0453381c21741fd8432018c0128069008600fc7a6803d135a142c042821b03da0b842f282c90e4207f413283051aa60624432847083fb0bec5fc85710659071603180250082071204ac063014602520d8c4dd195d039647c88e905a2215204ac0e5012a05ec1e982e706ae01440fe40e580c6009404a82e712360394075852907ea17ec343890116c903ae065897481cb246c04a82e71645025603180a301ca2a04031802500d2025411480ab06ca06c41d583a71b8a03ac390842881d7018c012806906ca26b4766867706aa0744075422981ca018c0128069007a0104130827d0a5225320d8ca0b01c90256175809481cb018c05180e4833f26440bdc063004a227a0a0c84b13c60f5c4e740eb80863714519842908ee1c8433f8ecc81cb018c012806900863dfc1fa8dc514e5037e012819f0352169a04ac063004a01a4020803f0a160b1c4ac885c80c7018c1bc817b00c603ac0a0809515021adc15381b101be039402f822919a106c60758141135a36dc0d8417b80c60fe40758141004e142c4d68c8f00d206c401f803d041226546db832702f60b9c33b872f0fae09b20f4c68b0cfa1872075c0eb03d10f7e4c58993117625ac0b88d5519c10e6e440884f0e7a21c20fec1fd11f1085619381be8283018c1fc814083fb0e6c47a41418282018c1bc80950a5207f463285cd03d20a9c35b8c23089a0754141894c83fb05040318379012a14a40fe8e07042a0d5c1ef89850d5e265413688fb063a2e7c47a88f7113a23ac2c3895487bf0d5c7038063012a2a041e980511b8a1abc4ca826d04ce0c7412288f5109a0e6e42a8b6f11d108560a08063012a14a4544891b1e8a2d9422583f511e907f60a0806306f20254540852900a207a41ab81fd085610041e9839a83fb0d5c215840107a6371420586af132a0f8c47c81fd12ca23542c388f508b62e7a0fec93916c907a604a852912e905064d683df00c607f41bc8529012a2a0470383f1054e38bc28581e90282173c2e486110c16099c136897f06960c741ee8e67042a275c31e85e108da198a1f8c82705c2275c49e83f107ba152c13343f1846e17820f4c6110c16018c717850b012a2a041f181e887bf018c0fe8379158e38bc4d683df0d6e3d644fa8a0687bf07f4217806306f2219456380950a52209c2fd82e1005227b425283b984ce245c13641fd80c6025417382eb07722a046e28d390b820b2c1e981fc878f0ca413641fd91f223d447881fd10a90ee6031809515020b9c6e282eb06f20f4c294842b080234e41cdc779130a0e4e5cf858717410256031809507f2) (q (ReplayFast.packedGroup 6 0x376205dc06307ee18442cc8c5b01361aec437803d0b3e0b9c09d837c817302ec47640819e5a3cfa031c3f70b32018c356842b0b3a167c602852f0a6615a404d8f0d0eaa13fa031c08103520b8c6e2836f06b238fc3a98c9b0856102c53d81331dfa1004217847b07ee0b2c2ce8f110eda14cc1bb86950cf2129c6fd866f03de048c1d7871707060c440d680b900c61b6c59d4063836a018c1a140b982a603540da834500c71d2c3a0876500c602e440040638fea018c40941b5906a1fe4417880f10561d8468f41538616054c39988e282a725cc1de84c282470a9c285409b80da048a040c1a90ea60b8c099842b085e0fdc2ce87c31e2214bc299876d0cf2020404d8153035a01940af89bd13620414236868b000206d413341ad9a5a30b43ef832c82a733c412e8ee506f9026e1fb87c30b3a06a43a98133067610ac3b8815300c20194036815f01360ddc1648bf913621fac51b80c50a11054e3e1813302a60df2040c3f7085606a43a982e302661db42ce85330f8602046ac87eb08da06b4136826512221054054821a835b0fdc0d4842b0ea60b8c099876d010235642ce8efd05960a846788d7d12120fec40186a081030fdc2ce87c302660cec215877104ca02040a9ced9035902062ce85330a5e3c441be806100ca057c0a9808118491dc60998cd3001234940d6c1ad05911db62ce85330a5e1f0c171859f180a15a464b8f0d0136048c23647539daa0baa0d4c3f70d760cdc215842f0ce21ef42ce859917b615a42b5853309d23c342068411082a1dac437820f063a06a41be806100ca055c00a8f370ea51dae173803d06fa327c09d45a19e5a16823aac82d0f791d4e38b83af14b20d2c6a28df703d906a60d483708e5f00b411245658a6e37e471541f18aca07c2390cb1b00d62b6238bc95704d11bb6009840f0279141e6e285068cc7198c1b8457b8af61dca28ac515050504ee34389c3059204ec4ea46db954a034c56146d39196231c22288c48d7f057401e46bd968e386c59146b9895a12c425989b68d6b01847aa46b38c2632ca0bfc01302fe096a1fec3fd1b29184677986108d532f9c784468b937a1a2c48846a18fee209440e8ae910511a2e20a86d28d070d944ea461d968e2c8c70d8b3e820304046ec413f9eb604fc30e431591d623ec18a88ec894f116c4d5421581560852238c4a708e119ee33a867a81f30cdc07c452d8ace278220cc4e108310ce635b852c80030ce4000467d895e3d2a229c68708a51176240845c825b0ccc096467b8d0228b2331c3e30cc5147e206851e8cd30efc1be46638aea0d3e1b580c482430d4455c834e8233048408c80148cbf2a84140464580ca295222dc67708b518461bd8be90701181664881e10fc907ae0f583808c030dfc1c083eb06e117ee41381508bd7290c173438d83f20e322f0c27b1a49173645488ab088a22922dece450e2d16de20086da89ff13fc17145a3801a135626a84e514e9054e0a9897d0dd9166e7188af8818b03141e8457b86720a7a2bac015018a27ba2b8c1d517a9159e033803c8aaf17644b1441d884e152420e454f8fca34cc29440d78ed6370a06ac0d701aa2a6a10ac4a504290fee20983fa853b0efc2d240819c72020414e454996ba10ba2a2c00919a5013e02780148a8722ec3fb83db117914a664e827c8a4f1a84302451d98620a0a28dc42f084e03f4633450b81520052114c121045113fe4ee846c89e314741bf44b993ae12ae64e8280893f362c69f449d90ce2eea24bc4a51a0d12162de842688ef158c3d040c5818a336a238c11d1e1d08e60df8bb3170604846f382390cf511b63ce82e288cb158c2b088e088c72f0c16444398efa10e2230c9dd0acd117e4e98be705c5116e33f86870d1621b222ccc7917760dea226c8f910ea0b4c4b8444791d6227418988ec887710ec4764099813231fa21dcbbd11e910d62a18926883f1a8430044139246035406b8a9887f72b0459680d31545013e5e0804e87f300dc4d34099814a02645e08c7480f301e434143f181f613aa1efcc970b3d0f5659a8b330c8a2cba1e6cab301a22b5a1e5c8430ffd012e0258cd6873702ac77b438d840207dc3f64369850a0b3c46e430f8b962682185c7ff0e6620120f4ce571c1d075e1b487ee809735fc02540eb935213a43b5865e809703ac0b38117023e012c0eb81e9043715bc4de41e99db214fa0ebc04b177614fa025c537009603ac21981d716c9012e02580eb0866075e0f485b4809714cc02583f70795012e1fb852f0a6603ac0e28bd90866315c1f987c306fa2d8c0eb85690ada325c4d588031e4e012a0ebc7c31e2210cc2cf81d7071d012e025821b1a8d075e69581d7038a315c3d2839f18c207041cd830b071a0c3a1cdc909065a2d6a1c6c26110b10e1647a88fb113a1cf447540eb8a6e03aa1b4c857050a214a075c3f701d62d9448d86bb0f86316c091891b12b60392163c91d050a2392153c07704aa153a150c02d19a508a608c8da48097059c08e804b043605a40f78919125222a449b8953086a24c210dc3d7124e06ee222892080930044024414b90fe052c0dd42198d720ff46624213841e2d220f2c3e3075d075e0eb81e502d107f62d2837c83d334ac0edc3f70f8507160ea8cde83772c945538ae6836f12dc27441af93ba0b1a0d6c42b085e123c61941a9801e) (ReplayFast.packedGroup 6 0x91c67882a10aca1514146818b09f609a41fe8f5f0bc2349464889110fb2093c25d81b70d7624245be4565953a2aba1fec3fd031e2df21fec14901e22af401a8e4e860b091c1468cd519e238246698009054209741fe8adf1592184c07183290cb219541758a0300ce34b46738d2508da0c143e143fd848e0a345d08191174e097466a8cf11c12184c07183290cba196432a82e305d62d3450180671a5a339c4488ab701a20ff440140e38c26097427d8cd519e238242ea86b3175a16c42ab837d01c611ac27f89fb008e04ec17340e381c6268a2abc5970b2a27ea26bcd53064a1f2a15ccb85031e2b7a138c2b90b661f2c32b865304b2325c5014247854233541068b7d16b22e846788ab519a6002400684d504ba005c150823195b208c458d806b00a908c60688b4480ab052458d8b45161600d413880550d9a1c64387824709ae08c22a2c5450326063c56e454595a606445c04467876a0ecc1f38e7e81a7119c1da40698ace01a202bc0d300321b5c371805700062fea28dc1eb09f60e0213bc56304ed0cee19d85ef0919142e61386648a13191c466444181e216a4651441989ce106215cc687057104be1f68c10822b04bc08a443d8d0a19ea11dc24109ca137432f823a817f0c9c05f4103802627ca050c10301410cf619e890488671a6c33e434f80120d3a10bc4950156085a19bc5cf1ea1011e66b8d7510de10cc6b4843d063a19c402388f90a420b2c35d833707e6170466389fb1dc615742b68efd0d72155c28488bf132620a44c0898903e61102284c6970c061f3470188ea89ef1f0c6e1443d886621bc6b486bb1aea083c19b80470caa12dc284859506e613dc25d82590846055421e85f08a13167c2b4830e89ef16541bc84bb04b237ec2f8404787e6011c21944ef8e1a210225cc5d10a6a186a231c9b918e2266a22fc0370fc50bbe0a682ee87ab0edc67b404583c60b1402242358d3624ba10dc3d5046a086a222cae11c160b9a0d4c0ab0352332466a803d0c3e146a20ec43f08be19dc65241a988c6335412f82630056045c20e8445195612e40d484aa888b30dc270841d1772098c664802b022e111412f8529129a01f603e8b2a883b098c664808d08c6056c0158155023a3cac0388dd9022e30dc27086bf19aa111412f82d909de14a44138b2b121218ec779837f07560dbc20e44ef88c602340ad815500e2376466a8c0088c700ac6698cc90c36098c6fa844512ea3324060444599ae00ac669429190d2019c4188811088a20520b9c627052205ca04fc4630592027c442415799d60fcc69a403f840a01940308157007e3b7a191c205023a0c8c0b2cc1b02c90c8e08e884502ae13dc1918dc8841b083457944db81f62c746e342b98cee0ae42bd44cb8d6e0b6c72c43099b0a0c22261c809100a200c2258dc30fdd12a60ae8d3a893f1514692409180d61c6c36e87af116a024418b8bf488d719dc35d846c88cf0ecc1f18e7e881b3d0419580ab04d212a47878423177e103473f841587c60ed2206c0ab1b590d8e78286ed06c5045608a8eac836f195c32984bb036d101e7888c888803259c6bb8bf487e3138426e8a04873f0fc41cf43fb87e6011a1f5c1fb0892175c169896887a3042c2e08766873f0fac1b3839f0ae20f421f8c3eb06ce19e43438940877f019c01e80e8877b0ef4352892c877b24cc34f893483fb07f41c043a19db234941bf438d8056009c65c4361858616cc274435d9ea619821a2c541049107a60f4891a8687186478a431f8cf2119a185c32910d50c161fb882685f7121c2058f35099619fc77642ef803a37c2096c62502590a9e6de8579135d081e33b820685470c9c136429d853a2aec492429d95da2b440c88b7e846b192440f8b5284372d343238b4e841b063c56c41f98a0a08ca0dac53115f6100a0d6c04d0029048e0918ba509e62e8a091c4ed024506a633c8ca6824713bc5d340fd8b9e3caa033c0a300cd039e716840681ab123c1cc83b280cf019c06a8117023e127a06ac20d1a1d01fe082807f08d60b92067c5db1109033609981628177176c07340818afe190203ecb4716222c841778b4480c70e340fc885e808f011c35680811d7d011e03180bb008e26c4731807d019e04740ad811f02ba0cb417d835d019232741fb86690199033e3a9807d80c6011c73189b101761aec1a5856500fa033c0aa815d05b20a8c799857b1e0615b41fb859d053a0df2067c6bb1cc619ec527870d18ce0b9c15c82590ad215bc523407d83660c7c067404780c6159402383f70b3a1d4c297853302ba01f406a837c808f159405d80630d760fdc2ce859f17b614bc2998ea1192e03f420684110ed604740aa815d06fa0dc40078047017d02ee05d83f700c6184466a85330a5e048c21387eb1e1a054e1298264824702ec4d8806307ee166430881230ea6047c0ae837d02b604747318cd50a5e108422f848f02a627543314153801e0efc0c4830504c9048e4378c5b01361aec73185330a5e0b9c15c81530ad21ee401e812306f9054e1b083f082471aec65486830b3d02ee03183f70c22166405d87530246109c03ec15d06fa045c08f815b02aa0b8c29787c30eda11b433c8ed9046a32842558dd900fa136a091c3f700c602ec3a9815d06fa166430885330a5e108406ac2e30f863c4423685bf1db2087411a84e90742))) (q (ReplayFast.packedGroup 6 0x4dc06741158b5e0a4414e4109930a127428f4103854a198a002c6e10de2064400240798c5e119a01dc079095500062b7803d1116000424a40138076392a000c03d008e03ec52485330a5e0004348829b0f4d00061bc8f110ade3de4602800d007a03ec0af852f0026040c6788047111605742ad8a4908d604240828001065a072405582668213003408481150dd60cb2081c03d008e03ec0af856f111605742ad8a4907e605e41bb8da506f214cc29784cf002630147bc87c31a0a3c1434a8d5904ca09b4127808509d20a6c08185c11c4216c40ee817703022f6402482a9121223ec5bc85cd10062d545bb864904550a6e14d82e28207341410384ff04f2040a0bcc025005209b207dc2f7196a165c07d8179038a15d45ec417985ee15bc4458c7905062ec40808a1a81f70bdc65a86770ade376c69d8d2b0a2603ec0bc8a1b19ce093412780650ade376c3f38a2e82f3009c25640fb8ade376c17b8179196a19dc69d86ad0d7607140b387df0fae03ec2a789bc8aeb2eec63c837c8187030c6ec8a1a85ef00f4025424182de073c39d82f68093012412045679ad200f228ac3191ddd117e18081b486a3308c1a881d508bd140e66b85370596283448d44b387da15b43de44a7894e144406b44b19a8e2012257c20f02662a421efccc709f21ab41ef44ad81f6369224ac0651b49117e12e827c88b72f5c0d843e787ce15d2227ca370659105e2ca83b4881312d452843e597ce18c45f543cd967e2c0c5598ba1079a117c5c443c181a6099a1ccc3251cfa24fa1c5caa515f22d1400e863a844f089c11f4305978a131201bc0370609020601b8080871300dc6614375806e20da1b7c0370f3d073e01b81ce86db00dc364435f806e1bf217dc0370ce5073632c865504b1072e64f8514839309e42e841bf8c6e116a02cc4f9097613a201bca7100b200dc52d40f5841e37ea01bca6706ea27ac0e48037029212c4256844f0eb900de504866f084600dc5338a6d03921d7436380f5037e28fa01bc0370756299a02cca67039201643ad41c9806e0e9c1c48a8280b31cac533835f00b229f206dc2fb0cee036a0dfc66f1cfa2ed425984af096212b42118ded17ce27441f289b481b719d42bf403794ce0f8c1b789f9006e299c1b68a09039612cc25781c9039a19ac25689bf02fa0e6441d849507ee06fc6b581b9138e0c444478209133a0a2c1a3874b0dce0e2c06d4399806e12b41b784b31412019c2b3888f13d60e2e0a48a7086df0fd4533436d94120fd425984ad07c623440c884b3095a29dc257848f137d00de53389f9006e0e2c204866f06ea27ac3388e37142a00bc27e83b307820fd41d287690d720e641b6836f0c66105a1c5c7030ea20e2c53083c10ce212cc25683f507ee271c33d8a82806f296c53380370a0501663328058806f00dc02cc37913d500de00c80370cca1d5c36b80591455140e53e835f0d821e8c2818bef15051026212866e81eb16ac07a840887130e24530466f8cde299a33dc587145519c61b98a7c8cdf12cc25784ad07ea0f8c79489be8cd3116c6f44665896612c47bb46639c1e077c48d45718d6619642b8466186e6195e5918acb1552034457e8b6916c2117e27a845e8b1f33f42c7400f8012003c35a4653840a322c7aa464d83fe3d0a324c1f308b9190630f8838882f005420b87c88c7713d468c821e8c6b08dc6f3427189ea13cc57f408d811a09c2123c08d048d155e04685568c4f0234431403f811a00fa30fc08d0eed01e60468078836f02340db42a7811a0a9a0dac08d0369040604681008473023411c40eb811a03aa024c08d00910676046819c8837023420d4097811a025a308c08d1481180e04689f48bb702344fd4387811a0e1a2e8c08d114d169e04685a689d702342754071811a01c225dc08d097512de04684b6896b023425a448d811a1232201c08d08050d6e046835a84b3023412c41ed811a07b22dec28b07b62ef22ccc08d0d5a18bc25b457f9bae102c71a4555811a2ffc246830e84f7023413d8554828302340a0457b890607dc6ae8c2911a512f60468f23097915c60468a030caa1aca2b2c00b002628f20bcc13302f1153e0158a868a8b178c6eb44d785de242202fc05f0b7913560338ceb008e25321f8c2e3008e0b9a1b4c3f1044905fe274825b0c6a05fa163c2c706d221da23bc8810632213a1fec24b0a9d0c261458d60860f00ac1da4305866a11da177c24b060e0774184428d851202c406c4231840a0824170420d89ea0bba0d4c87300ce251a0cfc513033d043e702800d1aa5038e39782688117028c0d4405599e2334c1508009001a005c1468ab515b20c1412e8b450e4203440458b5909aa01545d0408b81162e9c1508cf1156a0c14669801704ba0a3400482311741022e1508ad919e22ad41828b4501a2334c00b820d04ba1c8404586df0dde0234146800d0c26135c0718b5901e2043c35985570769043e309832905d6050c087430585422b646788ab5041a33541828b4481c7334c00684d70cba038a182c0d1113a257c3fd42b98a5a1fea002c005021d0a3666a8af2848f13ec30983fc841b33545798cd3002e00241508cd519e22e84123828d041a2df412e8ab50463052461f82a91ebe08c2146c2a1060a0a3415c43fd9966193411081b6851b334c004861319aa005c6788e091742) (q (ReplayFast.packedGroup 6 0x160c04040c189f206da05fc2cb03d1027e1fb86ad080e167c2e585c6811f0fd459d407f86ca005c277406f9542145a017c2eb05c608440664017823600ac017826d004e047c00b826701820df41c0807f011e01bc04f8a6880df002c127806f06ce2962037c511001a002c004806f1862156c175848f017d023e03f8027002e03041c0837d005600bc1338421084a09b4006800b001218540738f4f01c212d451b8103011e0a7a073c5470a96100a070c60d0c2a14d4288800d00163d3c2df86810c5618e4180832d0ab60b7c075851c80ff009c00b80c1070200ac01782670842109413680e109461a4c03f40e1802e024c212861c8183005c212809301ce03a407083730181038607480e7002e109404986bd01c103a607383f507c6005c25183d3005600bc1338421084a11ec1368093004e003400480e906e614c403f84e7049e04fc5288c6f02f1039e1fa83e307ee005c25183d3005600bc1338421084a11ec1368093004e0034005800901ce03a41b9853108be092c1dc84cb05be371c0bc40e984da0c441bf8865158e297c12c86b70171039e00b8093167e0fd4210811f05ce2f9c4c2409f863a0baa03fc5351e9e051c35b844f040d005e08f802b005e009c0058017013e099c1bf80e101ce14c429a842701a60ecc20a8ed30a9a01fc3ba40e786fa099c06983f51da6261204fc017004e108c08f802b005e024c133809f01a50386017802700560f3205dc5c90281027e133837f09f20df404f854d0cd20fd43c08a72813f13e43e28dd50a6206c200bc02b076a00ac04f8423005e00344ef82670126005c1b980d308aa2d0c57c8b21167a039c3c6409f805600bc133809f023e024c00b8009060e0ecc20a8bb707ea0dcc2a68e7909ba14042138b3f02122d0c2f9859a813f00ac017842708160f02049c00b001204640d0802b005e099c13680bb012605a42f282db004e002c1dc844f06020384448882701d20fbc04f81b51d2506860b481899d8e128c19b4169817605a408f82ea82d302ec015802f01260b640b4802703121a1c15e85ef0bda14741be837f07ea06aa0c4c0bb005e00ac136834b054605a4133824b0126003400581a10d0210f40ed81af0606062423783b283b7078c4f241af85060aec0f641a1817600ac017826d01260d340b48267049e002c1538a5907ea0f4c015802f05460f1c0b48267049606820d5c3731b8a26141e641a184ce09141c2416982d20e344a64169817600bc015800d00160024136826702060c040b481db04ce09642a3856b1cce08fc236416980160034015802f0176040c235802700120e82081ca5109ce291a05dc093005e009c015800b001209b41338103017603a41da8693058205a41ab8c5b023e10941f284cb130a0a5c5c84169805600bc13380090016009c049810301761a4c160826d076a06cc1dc80e91b1225d2081c02b005e024c013800d09ca17b452882c30a2613c205dc3d3005600bc133824504da05a417c8103023e02ec0b480090056009c01780930342099c136891b07ca18044c28b64834300ac017800d04ce09b45f6861a82d300bc05d802b04ce024c0b485e51e42093c1ee861a82d3047c01780bb02d20f4c015826d0622055c50f821907fe25d20b4c3d3005600bc133824504da26543578357063a0e1205dc3d3005600bc13382450126009c006800b001204fc160824b0176040e4ca86af06ae0e1205dc009001600ac013802f0126003409f82c101f606bc13382790206074c09980ba82070024005802b004e00bc049800d027e0b0407d81af034209b41b982c503be19dc33f8187020606ac75f83b88207024c07d81a1058a17a4015802f04ce092c013800d02d2040c32b41a1801200ac01782670bc2092c1368093001a3a3c15f840903c21aac35b83b9034206ac19e41af81f600ac01782670496024c013800d0cc20b846a98e8f09c206bc1a18a2085c3325422181e8858308fc7338a4700960b044428826827f099c273824f14a208fc0258e570441046e00580090231024e01780270056024c08d899506ae1abc1368267063a091408f82e10d6e04fc1c242ff9206241c39e88fc827f0f4c25c8693027d0b863578357132a03941c283d312c2307c3fd411b805e00ac136809305460b8408d8267069a0c741e3802700120e041bf83d305fe3d643cc8bb685ff09142128d4f070908d645488a5046a22b2170c11f05cd046e049802f005609b418e82670016046c7338301110e138c26f840307e214e208dc0091ebe024c017802b04da0c74133824506960f1c151838d1b7a047c1738a49157e008601083848127024c0158027197225d2049c02700960fcc015802f04da009c17082e3023605540ad8a491c7614dc2ce8093078a0cb417f81ec89d308ec13e44cf86e60f32256c52f145d03864f880e0893b2eec4de8ed8817b02f47614495800201b201dc11f1bb2045c01d4467894635e2202c67916bd0efe27284e1047e284217ec1d51ecd0b7616e803c85db059c74680250fb508f611e8c5b05c50a7617687ea853713f4397422b87321f2a0f3c61f1bb103fe09980fe8393018403286ea8147028c1df40bb92ea00f405d419189f209ec2e4865e83030e446d1417996422cfc5828b3d080a2cda06dc48701b505de05581e682bf0a141a340cf84b20bf427540bd817a) (ReplayFast.packedGroup 6 0x14c402c8ab316ca017c5d08b8907f22bc202fc42307560e9c5ce8b8d0f8a2e6c22b88f280b30a84581402f800a2d9401784f9192200142ab86af123500be27c800506e60de407282a917422acc5c48b0912ba1c5438786d50e0628947298af1160600bc52b840d1cdd00be2218dcd005e1034633404f839e1c9413b402f94ae2eb40d2400f8096001606a84a3009e3164002804f018e07440ee8c5d001e0de403283ac800b031c27c86130baa126c02c805f009e00bc648800500ce0b2c2e08a4300e235e413289e900e61eb4679842901520eb41b983791e0a34b47aa8c33143207bc6398219014a3902039c02f018e184c27c8e7f01520e9c28c801500c207aa038c02f0ae1017e03881d5009e13e462c83e300bd01c602784f90c2600bc64880c70ae214e41108cb31892326c6f08429186613fa02cc02f000a15c4136404f89f2184c0178c91018e05740aa815b023a047c02780c913b20d6c6ec80730829013e063811f022e056c21184f90c2600bc648808d012a013c2b881e1196603846248f690521013e04a80c7005e019c0bd8095011a031c08f8117023a056c0aa815d084613e4309802f1922019c29083d306e636ac03d808500e2013c0568c9d00b1035601786b280f7031c0178373023e045c08e815b02ba108c27c861319220ecc052807b01aa013c0ee845b0ee9029600286130a762eb431f838a80f735141d1807b06b502566e580c6811b184c0178b3f1966031c08f811709f2184c0178c910b963da404685711ab50236033882680cb00bc063861309f2078411081eb00be01940c2862680b323dc1de84650b9a200c2c981f3195900be309802f0456015a017c0c7008e184c171813309f214bc0178557198e2eb47718a1100b202342c780011a51023630980c709f2011c1718133026e00bc2ab8cc71dc62eb45088059065a125462e8c5f0496026a02cc15d022e047c1be8d23093900be30985cb07ee0f7a002c613000a00bc0468c550cba0162046c00509f2031c30980f505c604cc702800d005e023466a8e071a5a002427383bf00ae15bc51d402f89f2335430988c1000a03d417180c7005e0cec253402f8c2613e40028cd51182031c7038c5d1c0a00345198599037233ca002ccd5018e381c6968c5d0c2603d417186cb03de04cc2c7802f1c0a003427c872f00aa019c0a182cb0a4215c4648851b048e37ac0f08539014a32cc64d83d30a1e043c31f8a331432303c41381150d2a00141f187b309a602542c986a70f7e231c3698d6481eb33540638e071a5a184c07a804702c2083c1238deb03c232cc2f880f90c2103ae6de8370818f184c17580eb0c26031c65981378c26015a063c0eb018e184c27c84a30d620c7c6bc8c511092142c07c89db0a22144c17382c91b8a074c0f181370c221c3478c8415034503ae30984f904120ca41a685db01d6089c2ab856f07e200f41be809b0275089e30984f904120ca465840c7894a031c19382098c260baa063c61305d613e430980c71ae214e2063c2090c260b9c0638d7b1aa602ac11c4219906220544d28810834b06944394211816615843ac8d20840f14b44ba41fd97fa087a0fdc2011bb907b62ec82d10a4d07a63f988050906202a0f2c32518e5077e41e8b3a836304741028c8b05d906860ee81d51436169a063c20918d1030e0a987df018e030a0a9c5730c3215dc1ee40c183f610e4730409f8342358203cc5df0b7d01d62b086a50775015e03a804707ee1f0c02b809f01360fec3e5846c80eb0fdc02c826513d209b402b82eb05ce1aec1aa87bd03a2221c0a9807480b3015c66984fb093e0a84005800d07ee09a429b87c300b2011c171846d00f212b412988ce80f3139c14c825a80b33c4413482eb05ce1aec1aa87bd03a215a44438c9705323cea02bc3fb013e1f2c177856f0ab629242be852f0002176c35d859700f2334c62a82a108d608f4175800900b23bfc0a18c2d03fa24241db841316ea0f845668aab00ae1dba03cc09f0ade292429785db0b2e1aec00087cb0ab609b44f48265049e12b4235823d05d6376c6ec8c5d1c4202a46d24059836201e413680790c7e2d1402c853b15f2346c56140598cba1ab432a84b7082e016203cc63f0afa184c02a8cd500f2197419482eb09a6050c3d98005803e2d045728005158501e613481df0b2a119c356848d04b2030403c41df99a6002c00486ad09f2184c3e18f111ef236241ef848d044e221c2d9843709fd06c630987cb198e155c0d885b10b5a077c70381e519a600241be81e9043a1aa41b88ee305cd07a65ed84b308d60bac24f804309ae2caa0f2ccd30012381c3098cc70aae1f2c12e83f11dfe0df40fe89a308d62f6a0efc2670c26155c3e583af14a63bdc73f8bdb096611ac1dc809a83b701940308bc119d907661b480090b4507361548bba80bf017c51341b9872e0c3a0dbc3f5147106d66ff81cc835f02ac67141ab861206863a28d1e8303123c6ef41798fa2367413a40998596140c08e809882a70a640a984ac807f05e40b48205023a06e40ee803f0dfd05e608e84a503b105a608e8f1682c721cc1748b64814b08842304043823a08140b18653014a010a0a3c39503c904fe1f18180823715b41f3411987b60a32084c5e70831040e2e7849281d70e6452b40e980220d3a070c1350839033619384448103)))) (q (q (ReplayFast.packedGroup 6 0x19e4eb856706fe0e041e981090d6e0b6c5dd8dbd022a182c44c8d871ad2382c165825909760a0c13f8a130616188431e80ad03aa0914188826100ce018c42a848f1de20ecc2348429021608d417f83330482244c48589e7121d045630b8865158e178c0e5410981de03d44ca86af1b0e0d5c084824501920e12084c0f50d6e308c0ea8153050103e647588fb113a15ec47a40f5840e03be1fb8a3481d323dc5bd858716f9035e26783ae80d30cd4058835e8097012c01e853300d2012c030837702b236ac6e180d703b6190412a845280d3059c1bb84f6804f16740748069004e03bc2ce8377143639aa077c06f0b3903a6034802700de059a034c12f05ee12cc175402780d22f7435d812f0ada03a401382eb009501a608f856d01d2045c08d4027804e01a2076c05d0652081a008c52d00210166296805881d714b40d040e78a5a07a2072c52d03bd038e29684b081c314b426140d58a5a150a031c52d00c5034629681d6819f14b41e540cb8a5a032a064c52d052d031e296894c817f14b440140bd8a5a252205dc52d1035029e2968818814b14b441040a38a5a209204ac52d0fe1023629687f680f714b440540778a5a208a039c1fd116501c62db843e80cf121c6a8406582a225ba02ec4a307ee168466b852f0f861552026cb450c8e2d1a020c4ed0032118a00ac3ad076a01dc2178549084e0c1c00a836b05c900c601e8205023a0592012cefd0079008e678804a802f05f42a2847303a6029a009c0b105f60e2439382ad0fa10046414882508fa208a003c125024e001a005c8f7088e2252004c06b1b362f1a000c02500ca000403780fa800300940008b9116762a04558806504de1444004851b030e2c045cc816b003a087c47c87030bfa1c3c5b1800b160e00d44fe822d028619b2005c02500022e442888009030e2e6459d8a811562146c58088f90bfa2d8c0b5801d043e1c0c076871900ca01345dd8c2f0552008c5ab8aef09a2005c0778da5035a004c6064009972e019400080250a22028c59d8535001224ac6de8ce50af20044127827b04ba0e1c19c8b990a122dd2004c5f3004a000403280090b4a002c00b803119aa0042018c565113204247a740118be62c0459d800111ee00445b180a317760b6c4ba4011967600045408ab1172e13d400e821f0e121cdc38586d51722053402e899b05162c1c0e682d6801710c40008b91172e2cec5408ab115de05240058b0109ea3acc385878308a1002e0128011000a334c005802d075e10ac205819d0745004659d800115022ac45c88aef02920194051804102ce25dc56a4009804a00045c88b9716762a045588009006200445778e690d9e1c147298cd316010046018802500022e445cb8b3b15022ac40088b99000a33245b1820d1601004659d800115022ac402680650012004429480250a6a0ff40188b970b8213cc6698b010fc6034456a826101562dd4015835d1211019603282cb0002028c59d8a8100962532032cb63004a00140b58b9900ca2c0400080a316762a0476c8ab1160e007472880350e121edc0338b911d3a01bc41388f7186a0a2446f848b089613642e1406780ca2c0459d8025000a05ac0008a8115623b644fe8b0680cb00940008b3b06ee2ac466a8aef172213542ee40258b3a019459d40019676009459d800101462534033806f800a0fea033cb63167600041be806d0f8600f4695804701462e446e18a0f0962397416384c2800300040338ab119e20dea033cb3b004a00040518b3b05422b5406887fa80832d8c59d825f04c62dd4090834111d900962ce8064802709bc1268077162e1ca45c54001800200f41be4001972e2c0427a806700260094000826f170e02740208b9102b22e1c0ed8b8f0f162a3a020c02502862bbc70087030e1e38945838041002a03bc70e400180020df2011c2a9056e2fdc5ab401395622e5c5c38b0109ea394438586d5140100065808b9709ea09bc5c386bf15de008c0008013160d000601e80a3167611641bd800105b225d2033cde50e9d017602e814d1721019646b88f680bf090c3b18c4480b3186c13e85fb11f1011626382fd099100be05882890fc100ae72380218d6e310c29a802101c60992010c0e71e9e091401586b70c06224c010802f05421012017c02f0a6e091435b80e71e9e00ac3018045004300bc29b835d1c16361c2bc8c4f0041011621585b911261adc25e8e6503a2051c79d402b808a00ac1d58cd504d901161a98e47005e15244ff860d05b600ac35b83b30836011411881af037a0f8c6a240458d6e391c3068353005e15244ff83b30836109c38680971e9e10441e1402b99aa00aa017c0051c8d00ae72382db06a61adc01e8ca904da09944f483651e32039c7af88c90a6214d41be80eb02fd00361b983790a7e00340338379000a059c017802b013a084c59f81c516ca13e44138045049e092c73e8a1d017616d2022c4f90c0a064413e402f86f20014006805f02cd00361bc837300b2019401783cd000a14dc29886090c1e13e4006804519a20d4442a894d029501165b28e0f017a0d8444c8827167d003627c800516ca01c4304860f008a089400680090b6601bc0674045800a127c2988609008a0642038c609000a391c13481410b6602fc13d819e80cb01641bc805f86e633241e6405986f20dcc00284f9005e) (q (ReplayFast.packedGroup 6 0x60c01082dd013a23e202cc09700fe26c401180651126220c050831d007a224c215842f19e2186c4d88a1b0c8a03fc02c8083190a3dbc06e8ce518660e942838a8100dd019604b807f19e226c40118029013201846ec81e70fae225c64e802100c9026674c8b0d0366121203fc07f013233c44b7407f813200a404d8cf102a200f40108061022e376464e84ab00fe1a1c254409b813200a46788151007a03ac0108061050213a43438d3a813300a46698099013602765a18b3f0bf22d1a04dc04f0052334c01080990be61afc01e8061085625b427480731b421d9c1c783928133025c01e86bf085e341404c8ec90136027432d8d00813b0cb40e4830c813700a4669886511f102662b388f8812f008c134409392120d4c47c400d8b1a0032035c87b012a0f6c016403387b61a944e287950f761b943c787390e461e6c0b8847f04020cd42b180b100d209dc6268119005e31b46f780330a0a01ac04484ed000e016a048c4ed00a61002045c40d11f501fe0108565049a08ea03ec8ed00ce145444e4001800203a202cc00100b101ce00088f680df0004072406d800229aa033c0010191013e0008206808f000445e402d800221f200ec001130d006e000898c801b16145a240059a82001400685cf01da0ca41958311010a006c00088ed11ee032405c889d057223d421d870708fe0e3c477813f11e5006e00080c9143d0036514800d022e001407682610c7e008c04e864515f22a945a28cef003a01cc588400d800a03b45a283290656098431f8023007a0034527807f01ee013c0c482eb15522bdc5878271003a01ca006c00501da2d1419482610c7e062401e802312360bac5548aeb15ee2c3c138801b00e5002e0118264800b02a4011800b000a00f42518d7913d210341b18645022e14642148c33020a07940008447040e2caa005ca43005900160058d410046128c6bc831f1e56174c4f48363000a0032016c4a3063e3cac2e585d30046099407e86af1892253c42482e703aa18b47208911050500360008265081a03f40f5837f07c6327c016802104960c2c22380e8800b000407e800519223dd46a18167130a058a005c0011a82008c2518d79063e3cac2e989e901fa108c09e81eb07c6002c0028c91001a0dcc4c28dd9038a04c2005c00104ca103407e837f043a00b4010824b1b7e0c2c08b82eb1236002a016c0fd071e2cfa011c02304c600b42518e050ccd009e00080d48047011c010829b04be00b413180270e5e1374011808b0855008e08387eb038214a465082570045009e00080470042098c04282ef040e313c013404781162b9414d8b470002098c12f829b008e31040338b450c8e2c442a083ab0752126458a8b3b16721eac1ea80ca80cf2d1403385411621019e045842d04362d1c5a284f31682064c2ac87b50e7e0a7418d40478536097c131807c804f02ac007c001019203e2000c3f70b3a01bc007804707ee003c3e180fb0042026c6958b23001e3bf429b8001004e2d2c0d483d70869003e01e800f07f60bda003c37506da1c44003871480c702c40314035806a016a031c16f02da05e202dc54100d6006402d8dfd0d9a1b4438c8701012205cc1a2405d9d8e0cda02bc3d30df500262418c450f221f1c37b878f0e721e6c1ed869b0662194417a816f11a6189439e80870c9e16a4362806906da02bc004405585a60302027c2cb0cc5012e6dd80cc80030fdc0004049866a0abc158804e80870f6c18280d88063128c190402587b6336426240239b060a64111865e8043019c063802300c6008402b402380c6236c011828911ee1b6414288ec8047018c01186d9018d008e69a80670042008c01e8a81004a01b41bc87c301c234ac0d48b648047008c04280671a6a017402480210062015406780431dfa059c07180e702163b9c0cd83d30dee012c3c880bf0d19010e69a805d0062033c0108063017a2d6a018cd35004223e4031804300620342011c0671a6a018c011826c8063018c018809916ca112c10580e280cf335c063406391b6024c033806302ae0ca447d409382ae01e6193889c80cf055c18e88ea80c70ae414488f7050a018c023806701c6357c1eb80271229019e15c828911ee3bf4031c2b9051223dc01088f900c621540f88d1111e9018e15c802111f20a2447b828510ae07c46bf80e280ab226c45082850119009e1f680268093247c473828500f5008607780c701ea04246b482db00ce001401080970d0215cc024842b0126136c03c8f4e809304547058d6900c6042416d8d87012e15e42b980670a1a00841a583290d6e03bc0248565074601545ea83af14d6021407c406381263cba02ac0970ae6042403380210696143470582db1b0e01247a78329000a03bc47b8d690ace3c2c217876708f615e42b9856507460f4c2ae83110596018c42a83ab0236047406b805504ba162413e80ad113a23ac47488f111f62434096411d8b76052434c88f51c5223c208dc85500c608d448681970dee1e447b888f4822b025c2b9806708223d3a04bc10905b6019c20180210696361c70585310a6a18cc024810900ce008413f82450ace1adc16d80050c1a156c04b837d07a6361c1948e0b19f60e1204bcbbb0a22226428e80971391019e08482db0d6e361c2b3837f177622646de81150c16019c4eb825909760a0c1858f1b0c79) (ReplayFast.packedGroup 6 0x125c2488311128a11f469e4015801200441888496802301cc000800702ae23b447a82011a1a14ac47d40098002001c0ab88ed11ea080403986a5001a22bc45f852b02be2f2448480130c9611ec1558c6d1a2a1efc3b28008801701cc00388ed17921d243dd874b0dce003447a86a51bc614ac08c878918da0a1c0488880800f001c521800b0652001a005c00b000f001c47d400b8052001403988f5111a07440e9800b048a313439287970dce3114262811908f61bd40428d6301a5003e1f18026800f000401088f5040201cc0068b450aa6154400283350ac602c4007889d0906357400f8e27005e1e3c3cd8089010e1c8c39c8063189a1f4400385050069003e002863f00e6003447a8dbb1c160c9c10b88f90016091462687250f2e31147658e16800b236c000c005001e0ca447d8005001e000447a848300f1003e000800508f6003c6c38073001a002c12280110d5e0e12008c00108f6004418f8073001a0014000847b001e002c1228d870709004600280111ad21adc16d802b142600f40d34011800a002c122800108f6003c6c38073001a0194002800b049e0914000847b0022199c18582e7046e0c3a008c00108f600140078d8700e600341c2400f9b76382c6db8995064e19e46e082291b7100261c1839100210016004800108f6017400088f5000a23cc23e88fa800b23b4039828b000a3a9c18a88ed0012005c039828b11ea08042de8d0d0e961d940be81c3000211ec03988f5079e36a41c1824301e5002647a88ed00e60a2c47c800d0d86215400488f5000223b4039828b11f2003c01b83110b7a23d444e838f08fe23cc00a8ed2806f23d400088ed00e60a2c47c8009001e11ec6bc889d08fe23cc7528d49088e0e3c2de400f80e6003447a86c30656125c42a4009801201cc00688ed051623d447c86c3000202ac42a847b007d002603988ed0516001647a807d11f5000647a8073000a23b469e83110002012418a40059b0e000401b800910aa083c16c8cbb0009002603988fb11d623d4100803b02160854007889d0112063c0868008807701cc47a8c450f221bdc1008c9900f2227400580ab094a085c06940059bb6083c099803b095d000647a8073188a1e6c3a6800500821abc4768d3d17920c4407e891b08e2111c1258a3104d6000462b4041800a00dc47a8073188a1e6c3a682cb179223b46c38329078e002c624824f03a63cac187810f0c6900de47488f500e6003401b88ed051634f43ee831105960b3416788f901fa01047b983151c1e0c8c44e4041862223e407e8881018606c40494037806e23ec01485eb0d5d00de025889d1b0e23d4039826f001a23ac62287910f8e1bdc3c7873904021a9431288d30ca2326439e82f5062e1fa4631808901e22f1c147871f0e3a1bc43db81110b860ad42ec8333188a1e443e387930f9e1cc4379878f0d4a112c16882b3025212fc0f686070b5203c4029852518a61c5438986f10f6e1cb408985c5052a020432840258ac61e3c3ca879b0e461b943dd874d0fa21e24143859100820d2200cc0b10406158c41980250526037c021878f003213b439184011899004e7b8878f0e461e5c3cd856310b6324c3528e27005e31343e8801913820bc41798069006e004c0a285f705aa1cd438840038d4a158c14380df0a4a17dc01b853d0ab21eac38c870f009a092400180b503f209da026c27504e602dc11940498496002a022c5230abe267a018c04f068d009e09a839d1b460d9c689840f0792265c062402381661a9402f8d0303f500560da85d3037d00460468047048622da006c067001a015c47c400d80220f4c61a88ed002a353404681f51a82033c01180a50bae17cc71e8095017a11240068e488047005400883d31a8201ec2f98c3508f2036c24c88ed017a353403b84c70992023433b81d300e1004600a83d300da028c00883671c7e3aac1bd813906fa029c29080510c8a1a240354011802a0f4c036818100ee028c008802708fe008a013c3d3002236bc1c184a3002a02942eb85f3017e01b40c0807701462ea42c2858b004e1e4c3c787cf0f0a107c0ba85c101763cac0188311190623b2013ce55004710340134011802a0f4c036818100ee01ec3118011014a175c2f980bf01461a7c01180450b1616043238c83073623b401381f70c5210cc05d831d1499011600a85f3017e2e82011cba10d3e16142c0841f06de1f4c0e3879709810056117806100b235041ec869f07a6364c03f81ff0516012423c8499008a10541ac8015010a1704011804d00aa22e43478988809b11dc427845d1101008e011804d12a2260a03fc3d300df30d44764061893201641ec89790be60f4c2668dcb11da21d4226828b08920fac09583d1029d01666a083d907a60e7c4c08c3511da353414588b700b2036c4bd40598d1e369c04f404d92f621e41cf8449130501261e98d4c80530ca407e402385a621e2005c00b04d1004e2b180b105120cd40248012803f158c14484831bdd00067038029000200f40308100800300a412e805919e200f40a181230046000400f8ae516562d1c590804d08810006011825d02d233c41228a8100420dec12583d30002313c032ca430709000667884470001016601e8893136200a43228251054900a6014809700fe26c467880591a0a1afc01e81d9087a138444186450a52))) (q (ReplayFast.packedGroup 4 0x2003c001000b190c01640038942000615c80050002001c0ab88ed11ea01cc352800d0946017447c840d0016002400284a3000201cc00688f50006250c4a288af07c611fc5c9400380e6003400388ed0002055c47a80050946017447c86c30c7e00440018019109e22dc00785cc800711fc001401180e60034003800102ae0024374897a8013001408188f909460004003815711da23d403986a5001a0024005c00b010a0ecc1c182430eca01d4108874b0bfe2f22005c0b30d4a193402185ff118500260028de100e6003400388ed0002055c47a810311f21b0c251863f065e0804352894310ea158c0588177116e000c00485bd1a1a1f045628d3718561d2c3a184ed0a0a17fc0c681cf0e72378c351803900b500260008943016201cc006800711da055c47a86c310ea001418881951af2010c6a481ba800708043528c451c4e011469e87dd0f1e1e543cb802506260b3c39187bb00050016000800702ae23b447a8073001a00147b9894b0066002c4c7848f0012008c4c0400b80e623d400388ed000a3dcc23f898f08f600044a585f503161a940068009130235cc1c18d15076624243af400987c60602002c001000e055c47a820100e600340048b45002a001400580110026192c04540158002001c00488ed00e623d400a894b0156) (q (ReplayFast.packedGroup 2 0xc0238d4111f6001415c81ff0e8e1dec003801b091206dc47c8cfb1b66036c33a81d1003a0fa423a40078e961d0437c8319090205c468f8da70331001615c8001000e0a2c00240078002350400386431101001e003800100060ae40ff8009109e0c241fa849907620eb443a8383072206ac43c40098c86) (ReplayFast.packedGroup 1 0x20fd4000806f05720004001800d0516023a001c0050002350447d8003008e0c6434e82b9067e00c2002c00107ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21590 : (runProg 6 (evenMask 217) (s21590,get4 s21590 0) p21590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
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
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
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
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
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
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h34 h84 h86 h88 h90 h100 h102 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4197 u20 20) u26 26) u84 84) u90 90)
  have u81 := (R (R (R (R Z4198 u20 20) u26 26) u84 84) u90 90)
  have u33 := (R (R (R (R Z4199 u20 20) u26 26) u84 84) u90 90)
  have u97 := (R (R (R (R Z4200 u20 20) u26 26) u84 84) u90 90)
  have good : Claims4 f s21590 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4776 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z767 15),Z6100,(R u15 Z767 15),(R u15 Z767 15)⟩,Z2083,Z3092⟩,⟨⟨(R u65 Z239 65),(R (R Z4978 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1179 u88 88),(R (R (R Z6562 u34 34) u98 98) u118 118),(R Z1179 u88 88),(R Z1179 u88 88)⟩,Z2358,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z5241 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1482,(R (R Z7250 u34 34) u98 98),Z1482,Z1482⟩,Z2594,Z3467⟩,⟨⟨(R u79 Z657 79),(R (R Z5565 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R u100 (R Z1870 u98 98) 100) u108 108),(R Z7728 u118 118),(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R u100 (R Z1870 u98 98) 100) u108 108)⟩,Z2862,Z3729⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4820 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z889 u17 17) u22 22) u26 26),(R (R Z6310 u34 34) u98 98),(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,(R u106 Z2169 106),Z3124⟩,⟨⟨(R u102 Z288 102),(R (R Z5062 u20 20) u84 84),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6794 u88 88),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u102 Z2389 102),(R u63 Z3270 63)⟩,⟨⟨(R u106 Z503 106),(R (R Z5286 u20 20) u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1530,(R (R (R Z7491 u34 34) u88 88) u98 98),Z1530,Z1530⟩,Z2647,Z3525⟩,⟨⟨Z703,Z5738,Z703,Z703⟩,⟨Z1913,(R (R (R (R Z7761 u34 34) u98 98) u108 108) u118 118),Z1913,Z1913⟩,(R Z2910 u88 88),Z3774⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4889,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z6412 u34 34) u98 98),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,(R Z2240 u108 108),Z3182⟩,⟨⟨(R u79 Z335 79),Z5116,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1388,(R Z6948 u88 88),Z1388,Z1388⟩,Z2477,Z3318⟩,⟨⟨Z562,(R (R Z5420 u26 26) u90 90),Z562,Z562⟩,⟨Z1617,(R (R (R Z7527 u34 34) u88 88) u98 98),Z1617,Z1617⟩,(R u49 Z2707 49),Z3613⟩,⟨⟨Z723,Z5829,Z723,Z723⟩,Z2004,Z2965,Z3832⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z4934 u20 20) u84 84),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u86 Z1110 86),(R (R Z6539 u34 34) u98 98),(R u86 Z1110 86),(R u86 Z1110 86)⟩,Z2327,(R Z3225 u118 118)⟩,⟨⟨Z390,(R (R Z5214 u20 20) u84 84),Z390,Z390⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z7083 u88 88),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R u113 Z2527 113),Z3378⟩,⟨⟨Z612,(R (R Z5510 u26 26) u90 90),Z612,Z612⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z7643 u34 34) u98 98),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R u63 Z2814 63),Z3682⟩,⟨⟨(R u79 Z750 79),Z5869,(R u79 Z750 79),(R u79 Z750 79)⟩,(R (R Z2053 u36 36) u38 38),(R u127 Z3049 127),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4782 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z787 79),(R (R Z6131 u34 34) u98 98),(R u79 Z787 79),(R u79 Z787 79)⟩,(R Z2109 u33 33),Z3099⟩,⟨⟨Z258,Z5011,Z258,Z258⟩,⟨Z1192,(R (R Z6567 u34 34) u98 98),Z1192,Z1192⟩,(R u102 Z2376 102),(R u127 Z3258 127)⟩,⟨⟨Z455,(R (R Z5247 u20 20) u84 84),Z455,Z455⟩,⟨Z1495,(R (R (R Z7357 u34 34) u98 98) u108 108),Z1495,Z1495⟩,(R u49 Z2608 49),Z3493⟩,⟨⟨Z669,(R (R Z5576 u26 26) u90 90),Z669,Z669⟩,⟨(R (R Z1892 u33 33) u38 38),(R (R (R Z7736 u34 34) u98 98) u108 108),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,Z2874,Z3739⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4825 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z934,(R (R (R Z6362 u34 34) u88 88) u98 98),Z934,Z934⟩,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R u63 Z3140 63)⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R Z5069 u20 20) u84 84),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1341,(R (R Z6819 u34 34) u98 98),Z1341,Z1341⟩,(R u102 Z2394 102),(R u63 Z3274 63)⟩,⟨⟨(R u15 Z518 15),(R (R Z5299 u20 20) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u86 Z1541 86),(R Z7511 u88 88),(R u86 Z1541 86),(R u86 Z1541 86)⟩,(R (R Z2670 u20 20) u36 36),Z3553⟩,⟨⟨Z708,Z5742,Z708,Z708⟩,⟨(R u102 Z1959 102),(R (R Z7844 u108 108) u118 118),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u49 Z2921 49),Z3799⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4901,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z6476 u108 108),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,Z2252,Z3196⟩,⟨⟨(R u79 Z344 79),Z5145,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1393,(R (R Z6957 u88 88) u118 118),Z1393,Z1393⟩,(R Z2502 u108 108),Z3325⟩,⟨⟨Z580,(R (R Z5428 u26 26) u90 90),Z580,Z580⟩,⟨Z1631,(R (R Z7558 u88 88) u108 108),Z1631,Z1631⟩,(R u113 Z2743 113),Z3617⟩,⟨⟨(R u15 Z730 15),Z5833,(R u15 Z730 15),(R u15 Z730 15)⟩,Z2019,(R u106 Z2994 106),Z3848⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4960,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z6544 u34 34) u98 98),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,Z2338,(R Z3229 u118 118)⟩,⟨⟨(R Z402 u88 88),(R (R (R (R Z5222 u20 20) u26 26) u84 84) u90 90),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1445 u84 84),(R Z7091 u88 88),(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3399⟩,⟨⟨(R Z616 u108 108),(R (R Z5520 u26 26) u90 90),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u100 Z1797 100),(R (R (R Z7650 u34 34) u98 98) u118 118),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u127 Z2834 127),Z3689⟩,⟨⟨(R u79 Z754 79),(R (R Z5990 u34 34) u98 98),(R u79 Z754 79),(R u79 Z754 79)⟩,(R u102 Z2060 102),(R u127 Z3057 127),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4807,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z791 79),(R Z6164 u118 118),(R u79 Z791 79),(R u79 Z791 79)⟩,(R u106 Z2115 106),Z3110⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z5034,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1254,Z6700,Z1254,Z1254⟩,(R u106 Z2381 106),(R u127 Z3262 127)⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z5256 u20 20) u84 84),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1500,(R (R (R Z7401 u34 34) u88 88) u98 98),Z1500,Z1500⟩,(R u113 Z2623 113),Z3500⟩,⟨⟨Z689,(R (R Z5581 u26 26) u90 90),Z689,Z689⟩,⟨(R u102 Z1899 102),(R (R (R Z7749 u34 34) u98 98) u108 108),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z2883,Z3759⟩⟩,⟨⟨⟨Z88,Z4855,Z88,Z88⟩,⟨(R (R Z940 u17 17) u20 20),(R Z6376 u88 88),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,Z2189,(R u127 Z3154 127)⟩,⟨⟨(R u15 Z308 15),Z5094,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1351,(R (R Z6841 u34 34) u98 98),Z1351,Z1351⟩,(R u63 (R u15 Z2420 15) 63),(R u127 Z3294 127)⟩,⟨⟨(R u79 Z543 79),(R (R Z5303 u20 20) u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7519 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u100 Z2681 100),Z3575⟩,⟨⟨Z714,Z5750,Z714,Z714⟩,(R (R u102 Z1974 102) u118 118),(R u113 Z2946 113),Z3814⟩⟩,⟨⟨⟨Z141,Z4918,Z141,Z141⟩,⟨(R u86 Z1057 86),(R (R Z6496 u34 34) u98 98),(R u86 Z1057 86),(R u86 Z1057 86)⟩,(R (R Z2266 u36 36) u42 42),Z3201⟩,⟨⟨Z365,Z5168,Z365,Z365⟩,⟨Z1404,(R Z6987 u108 108),Z1404,Z1404⟩,(R u49 Z2509 49),Z3353⟩,⟨⟨Z590,Z5462,Z590,Z590⟩,⟨(R Z1654 u88 88),(R Z7565 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2755,Z3642⟩,⟨⟨(R u79 Z742 79),Z5853,(R u79 Z742 79),(R u79 Z742 79)⟩,Z2028,(R u106 Z3005 106),Z3861⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4967 u26 26) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1130,(R (R (R Z6551 u34 34) u98 98) u108 108),Z1130,Z1130⟩,Z2342,(R u63 Z3244 63)⟩,⟨⟨(R u1 Z414 1),(R (R (R (R Z5229 u20 20) u26 26) u84 84) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1455,(R (R (R Z7132 u34 34) u98 98) u108 108),Z1455,Z1455⟩,(R u49 Z2545 49),Z3418⟩,⟨⟨(R u15 Z622 15),(R (R Z5534 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1817 u97 97),(R (R Z7688 u34 34) u98 98),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u127 Z2846 127),Z3697⟩,⟨⟨(R u15 Z759 15),Z6028,(R u15 Z759 15),(R u15 Z759 15)⟩,Z2065,Z3068,(R (R Z4737 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4813 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z810,Z6232,Z810,Z810⟩,Z2125,(R Z3120 u108 108)⟩,⟨⟨(R u86 Z281 86),Z5054,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1274,Z6720,Z1274,Z1274⟩,(R u106 (R u102 Z2385 102) 106),(R u63 Z3266 63)⟩,⟨⟨(R u106 Z492 106),(R (R Z5264 u20 20) u84 84),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1516,(R (R (R Z7448 u34 34) u98 98) u108 108),Z1516,Z1516⟩,(R u113 Z2634 113),Z3517⟩,⟨⟨Z695,Z5726,Z695,Z695⟩,⟨(R u102 Z1906 102),(R (R Z7753 u34 34) u98 98),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R Z2906 u118 118),Z3763⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4878,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z963,(R (R Z6395 u88 88) u118 118),Z963,Z963⟩,Z2214,(R u127 Z3165 127)⟩,⟨⟨(R u15 Z320 15),(R (R Z5109 u26 26) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1371,(R Z6887 u88 88),Z1371,Z1371⟩,(R u127 (R u79 Z2446 79) 127),(R u127 Z3298 127)⟩,⟨⟨(R u79 Z551 79),(R (R Z5310 u20 20) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z7523 u34 34) u88 88) u98 98),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z2695 u84 84),Z3589⟩,⟨⟨Z719,Z5825,Z719,Z719⟩,Z1978,(R u113 Z2955 113),Z3826⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4929 u20 20) u84 84),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1069,(R (R Z6534 u34 34) u98 98),Z1069,Z1069⟩,Z2317,Z3216⟩,⟨⟨Z377,Z5191,Z377,Z377⟩,⟨Z1426,(R (R (R Z6999 u34 34) u98 98) u118 118),Z1426,Z1426⟩,(R u49 Z2515 49),Z3372⟩,⟨⟨Z602,Z5497,Z602,Z602⟩,⟨Z1765,(R (R (R Z7595 u34 34) u98 98) u118 118),Z1765,Z1765⟩,(R (R Z2778 u22 22) u38 38),Z3661⟩,⟨⟨(R u79 Z746 79),Z5857,(R u79 Z746 79),(R u79 Z746 79)⟩,Z2040,(R u63 Z3025 63),Z3868⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4974 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,(R (R Z6556 u34 34) u98 98),Z1167,Z1167⟩,Z2347,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z5233 u20 20) u26 26) u84 84) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1478,(R (R (R Z7205 u34 34) u88 88) u98 98),Z1478,Z1478⟩,(R u113 Z2569 113),Z3456⟩,⟨⟨(R u79 Z646 79),(R (R Z5560 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1863 100),(R (R (R Z7692 u34 34) u98 98) u108 108),(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u127 Z2852 127),Z3716⟩,⟨⟨(R u15 Z763 15),(R (R Z6063 u34 34) u98 98),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u102 (R u100 Z2069 100) 102),Z3085,Z4757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4778 u20 20) u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z768 15),(R Z6116 u88 88),(R u15 Z768 15),(R u15 Z768 15)⟩,(R (R Z2105 u33 33) u42 42),Z3093⟩,⟨⟨Z244,Z5006,Z244,Z244⟩,⟨(R Z1180 u88 88),(R (R (R Z6563 u34 34) u98 98) u118 118),(R Z1180 u88 88),(R Z1180 u88 88)⟩,Z2364,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z5243 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1483,(R (R (R Z7252 u34 34) u98 98) u108 108),Z1483,Z1483⟩,(R u49 Z2597 49),Z3488⟩,⟨⟨(R u79 Z658 79),(R (R Z5572 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1871,(R Z7730 u118 118),Z1871,Z1871⟩,Z2870,Z3730⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4821 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z909 86),(R (R Z6312 u34 34) u98 98),(R u86 Z909 86),(R u86 Z909 86)⟩,(R u106 Z2172 106),(R u63 Z3127 63)⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R (R Z5065 u20 20) u84 84),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6795 u88 88),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u106 (R u102 Z2391 102) 106),(R u63 Z3271 63)⟩,⟨⟨(R Z506 u90 90),(R (R Z5288 u20 20) u84 84),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u86 Z1534 86),(R (R (R Z7502 u34 34) u88 88) u98 98),(R u86 Z1534 86),(R u86 Z1534 86)⟩,Z2652,Z3536⟩,⟨⟨Z704,Z5739,Z704,Z704⟩,⟨(R Z1923 u97 97),(R (R (R Z7766 u34 34) u98 98) u118 118),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R (R Z2911 u88 88) u118 118),Z3793⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4891,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z969 u81 81),(R (R Z6454 u34 34) u98 98),(R Z969 u81 81),(R Z969 u81 81)⟩,Z2241,Z3185⟩,⟨⟨(R u79 Z340 79),Z5140,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1389,(R (R (R Z6949 u34 34) u88 88) u98 98),Z1389,Z1389⟩,Z2478,Z3320⟩,⟨⟨Z565,(R (R Z5423 u26 26) u90 90),Z565,Z565⟩,⟨Z1628,(R (R (R Z7528 u34 34) u88 88) u98 98),Z1628,Z1628⟩,(R u49 Z2719 49),Z3614⟩,⟨⟨(R u15 Z726 15),Z5830,(R u15 Z726 15),(R u15 Z726 15)⟩,Z2006,(R (R Z2989 u26 26) u42 42),Z3842⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4935 u20 20) u84 84),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u86 Z1119 86),(R (R Z6540 u34 34) u98 98),(R u86 Z1119 86),(R u86 Z1119 86)⟩,Z2328,Z3226⟩,⟨⟨Z392,(R (R Z5218 u20 20) u84 84),Z392,Z392⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z7084 u88 88),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u113 Z2530 113),Z3380⟩,⟨⟨(R Z613 u108 108),(R (R Z5515 u26 26) u90 90),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z7645 u34 34) u98 98),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R u63 Z2815 63),Z3684⟩,⟨⟨(R u79 Z751 79),Z5870,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u102 (R u100 Z2057 100) 102),(R u127 Z3050 127),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4783 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z788 79),(R (R Z6132 u34 34) u98 98),(R u79 Z788 79),(R u79 Z788 79)⟩,(R u106 Z2110 106),Z3101⟩,⟨⟨(R Z268 u22 22),Z5030,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1202,(R (R Z6568 u34 34) u98 98),Z1202,Z1202⟩,Z2377,(R u127 Z3259 127)⟩,⟨⟨Z459,(R (R Z5252 u20 20) u84 84),Z459,Z459⟩,⟨Z1496,(R (R (R Z7360 u34 34) u98 98) u118 118),Z1496,Z1496⟩,(R u49 Z2610 49),Z3495⟩,⟨⟨Z671,(R (R Z5577 u26 26) u90 90),Z671,Z671⟩,⟨(R (R Z1893 u33 33) u38 38),(R (R Z7741 u34 34) u98 98),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,Z2875,Z3746⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4851,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z935,(R (R (R Z6363 u34 34) u88 88) u98 98),Z935,Z935⟩,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R u127 Z3151 127)⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R (R Z5071 u20 20) u84 84),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1343,(R (R Z6829 u34 34) u98 98),Z1343,Z1343⟩,Z2401,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z519 15),(R (R Z5300 u20 20) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u86 Z1546 86),(R (R (R Z7512 u34 34) u88 88) u98 98),(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R (R Z2671 u20 20) u36 36),Z3555⟩,⟨⟨Z709,Z5747,Z709,Z709⟩,⟨(R u102 Z1965 102),(R (R Z7846 u108 108) u118 118),(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R u49 Z2932 49),Z3810⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4902,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1051 86),Z6492,(R u86 Z1051 86),(R u86 Z1051 86)⟩,Z2261,Z3197⟩,⟨⟨(R u79 Z346 79),Z5146,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1394,(R (R Z6972 u34 34) u98 98),Z1394,Z1394⟩,(R Z2503 u108 108),Z3328⟩,⟨⟨Z581,(R (R Z5430 u26 26) u90 90),Z581,Z581⟩,⟨Z1644,(R (R Z7560 u88 88) u108 108),Z1644,Z1644⟩,(R u113 Z2744 113),Z3618⟩,⟨⟨(R u15 Z734 15),Z5834,(R u15 Z734 15),(R u15 Z734 15)⟩,Z2024,(R u106 Z2997 106),Z3854⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4962,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u86 Z1127 86) u118 118),(R (R Z6546 u34 34) u98 98),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,Z2339,(R u63 Z3235 63)⟩,⟨⟨(R Z403 u88 88),(R (R (R (R Z5223 u20 20) u26 26) u84 84) u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z7108 u34 34) u98 98),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,Z2541,Z3412⟩,⟨⟨(R Z617 u108 108),(R (R Z5528 u26 26) u90 90),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u100 Z1798 100),(R (R Z7651 u34 34) u98 98),(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u127 Z2837 127),Z3690⟩,⟨⟨(R u79 Z755 79),(R (R Z5991 u34 34) u98 98),(R u79 Z755 79),(R u79 Z755 79)⟩,(R u100 Z2061 100),(R u127 Z3061 127),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4808,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z792 79),(R (R Z6194 u34 34) u98 98),(R u79 Z792 79),(R u79 Z792 79)⟩,(R u106 Z2116 106),Z3112⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z5042,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z6703 u118 118),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,(R u102 Z2382 102),(R u127 Z3263 127)⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z5257 u20 20) u84 84),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1503,(R (R Z7406 u88 88) u108 108),Z1503,Z1503⟩,(R u113 Z2624 113),Z3503⟩,⟨⟨Z690,(R (R Z5583 u26 26) u90 90),Z690,Z690⟩,⟨(R u102 Z1900 102),(R (R Z7750 u34 34) u98 98),(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z2884,Z3760⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4857,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z6380 u88 88),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,Z2191,(R u127 Z3162 127)⟩,⟨⟨(R u15 Z309 15),(R (R Z5103 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1364,(R (R (R Z6843 u34 34) u98 98) u108 108),Z1364,Z1364⟩,(R u63 (R u15 Z2421 15) 63),(R u127 Z3295 127)⟩,⟨⟨(R u79 Z544 79),(R (R Z5307 u20 20) u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7520 u88 88) u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u100 Z2685 100),Z3578⟩,⟨⟨Z716,Z5751,Z716,Z716⟩,(R (R u102 (R Z1975 u98 98) 102) u118 118),(R u113 Z2947 113),Z3816⟩⟩,⟨⟨⟨Z152,(R (R Z4922 u20 20) u84 84),Z152,Z152⟩,⟨(R u86 Z1058 86),Z6520,(R u86 Z1058 86),(R u86 Z1058 86)⟩,(R (R Z2268 u36 36) u42 42),Z3209⟩,⟨⟨Z366,Z5178,Z366,Z366⟩,⟨Z1413,(R Z6990 u118 118),Z1413,Z1413⟩,(R u49 Z2510 49),Z3355⟩,⟨⟨Z593,Z5484,Z593,Z593⟩,⟨Z1655,(R (R Z7566 u88 88) u118 118),Z1655,Z1655⟩,Z2764,Z3644⟩,⟨⟨(R u79 Z743 79),Z5854,(R u79 Z743 79),(R u79 Z743 79)⟩,Z2030,(R u106 Z3008 106),Z3863⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4968 u26 26) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1151,(R (R (R Z6552 u34 34) u98 98) u108 108),Z1151,Z1151⟩,Z2343,(R u63 Z3247 63)⟩,⟨⟨(R u1 Z415 1),(R (R (R (R Z5230 u20 20) u26 26) u84 84) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1456,(R (R (R Z7135 u34 34) u98 98) u118 118),Z1456,Z1456⟩,(R u49 Z2546 49),Z3434⟩,⟨⟨(R u15 Z630 15),(R (R Z5538 u26 26) u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u100 Z1850 100),(R (R Z7689 u34 34) u98 98),(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u127 Z2847 127),Z3703⟩,⟨⟨(R u15 Z760 15),Z6032,(R u15 Z760 15),(R u15 Z760 15)⟩,Z2066,Z3071,(R (R Z4751 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4814 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),(R (R Z6254 u34 34) u98 98),(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26)⟩,Z2128,(R Z3121 u108 108)⟩,⟨⟨(R u102 Z282 102),(R (R Z5058 u20 20) u84 84),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1277,(R (R Z6721 u34 34) u98 98),Z1277,Z1277⟩,(R u106 Z2386 106),(R u63 Z3267 63)⟩,⟨⟨Z496,(R (R Z5265 u20 20) u84 84),Z496,Z496⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R (R Z7451 u34 34) u98 98) u118 118),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,(R u113 Z2635 113),Z3521⟩,⟨⟨Z696,Z5727,Z696,Z696⟩,⟨(R u102 Z1907 102),(R (R (R Z7754 u34 34) u98 98) u108 108),(R u102 Z1907 102),(R u102 Z1907 102)⟩,(R (R Z2907 u88 88) u118 118),Z3764⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4879,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z6396 u88 88) u118 118),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,(R Z2236 u108 108),(R u127 Z3166 127)⟩,⟨⟨(R u79 Z328 79),(R (R Z5111 u26 26) u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1375,(R Z6896 u108 108),Z1375,Z1375⟩,(R u127 (R u79 Z2447 79) 127),(R u127 Z3299 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z5311 u20 20) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z7524 u34 34) u88 88) u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2700,Z3595⟩,⟨⟨Z720,Z5826,Z720,Z720⟩,Z2001,(R u113 Z2956 113),Z3829⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4931 u20 20) u84 84),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1075 u81 81),(R (R Z6535 u34 34) u98 98),(R Z1075 u81 81),(R Z1075 u81 81)⟩,Z2318,Z3219⟩,⟨⟨Z378,(R (R (R (R Z5208 u20 20) u26 26) u84 84) u90 90),Z378,Z378⟩,⟨Z1427,(R Z7027 u108 108),Z1427,Z1427⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3373⟩,⟨⟨Z603,Z5504,Z603,Z603⟩,⟨Z1782,(R (R Z7633 u34 34) u98 98),Z1782,Z1782⟩,(R (R Z2779 u22 22) u38 38),Z3663⟩,⟨⟨(R u79 Z747 79),Z5860,(R u79 Z747 79),(R u79 Z747 79)⟩,Z2050,(R u63 Z3036 63),Z3874⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4975 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1168,(R (R Z6558 u34 34) u98 98),Z1168,Z1168⟩,Z2348,(R u127 Z3251 127)⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5234 u20 20) u26 26) u84 84) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1479,(R (R Z7210 u88 88) u108 108),Z1479,Z1479⟩,(R u113 Z2571 113),Z3458⟩,⟨⟨(R u79 Z647 79),(R (R Z5561 u26 26) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R Z7694 u34 34) u98 98),(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R u100 (R Z1865 u98 98) 100) u108 108)⟩,Z2855,Z3719⟩,⟨⟨(R u15 Z764 15),(R (R Z6064 u34 34) u98 98),(R u15 Z764 15),(R u15 Z764 15)⟩,(R u102 Z2072 102),Z3086,(R (R (R (R Z4770 u20 20) u26 26) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4780 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z785 79),Z6128,(R u79 Z785 79),(R u79 Z785 79)⟩,(R (R Z2107 u33 33) u42 42),Z3094⟩,⟨⟨Z247,Z5008,Z247,Z247⟩,⟨Z1190,(R (R (R Z6564 u34 34) u98 98) u118 118),Z1190,Z1190⟩,(R (R Z2373 u38 38) u42 42),(R u127 Z3256 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z5244 u20 20) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1490,(R (R (R Z7310 u34 34) u88 88) u98 98),Z1490,Z1490⟩,(R u49 Z2598 49),Z3489⟩,⟨⟨(R u79 Z659 79),(R (R Z5573 u26 26) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1885,(R Z7732 u118 118),Z1885,Z1885⟩,Z2871,Z3733⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4822 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z914 u81 81) u84 84) u90 90),(R Z6352 u88 88),(R (R (R Z914 u81 81) u84 84) u90 90),(R (R (R Z914 u81 81) u84 84) u90 90)⟩,(R u106 Z2181 106),(R u63 Z3128 63)⟩,⟨⟨(R u86 Z290 86),(R (R Z5067 u20 20) u84 84),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R (R Z6796 u34 34) u88 88) u98 98),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R u106 (R u102 Z2392 102) 106),(R u63 Z3272 63)⟩,⟨⟨(R u15 Z513 15),(R (R Z5289 u20 20) u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u86 Z1535 86),(R (R Z7507 u88 88) u108 108),(R u86 Z1535 86),(R u86 Z1535 86)⟩,Z2658,Z3542⟩,⟨⟨Z706,Z5740,Z706,Z706⟩,⟨(R u102 Z1952 102),(R (R Z7767 u34 34) u98 98),(R u102 Z1952 102),(R u102 Z1952 102)⟩,Z2912,Z3794⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4899,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,(R (R Z6456 u34 34) u98 98),Z1023,Z1023⟩,Z2248,Z3194⟩,⟨⟨(R u79 Z341 79),Z5142,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1390,(R (R Z6954 u88 88) u108 108),Z1390,Z1390⟩,Z2479,Z3323⟩,⟨⟨Z573,(R (R Z5426 u26 26) u90 90),Z573,Z573⟩,⟨Z1629,(R (R (R (R Z7529 u34 34) u88 88) u98 98) u118 118),Z1629,Z1629⟩,(R u113 Z2738 113),Z3615⟩,⟨⟨(R u15 Z727 15),Z5831,(R u15 Z727 15),(R u15 Z727 15)⟩,Z2010,(R (R Z2990 u26 26) u42 42),Z3843⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z4936 u20 20) u84 84),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R Z6542 u34 34) u98 98),(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,Z2330,(R Z3227 u118 118)⟩,⟨⟨Z397,(R (R Z5220 u20 20) u84 84),Z397,Z397⟩,⟨(R Z1443 u90 90),(R (R (R Z7085 u34 34) u88 88) u98 98),(R Z1443 u90 90),(R Z1443 u90 90)⟩,(R u113 Z2531 113),Z3395⟩,⟨⟨(R Z614 u108 108),(R (R Z5518 u26 26) u90 90),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R (R Z7647 u34 34) u98 98) u108 108),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R u63 Z2824 63),Z3686⟩,⟨⟨(R u79 Z752 79),(R (R Z5914 u34 34) u98 98),(R u79 Z752 79),(R u79 Z752 79)⟩,(R u102 Z2058 102),(R u127 Z3051 127),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4799 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z789 79),(R Z6152 u108 108),(R u79 Z789 79),(R u79 Z789 79)⟩,(R u106 Z2112 106),Z3106⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z5031,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1235,(R Z6688 u108 108),Z1235,Z1235⟩,Z2378,(R u127 Z3260 127)⟩,⟨⟨Z460,(R (R Z5253 u20 20) u84 84),Z460,Z460⟩,⟨Z1497,(R (R Z7390 u108 108) u118 118),Z1497,Z1497⟩,(R u113 Z2621 113),Z3496⟩,⟨⟨Z680,(R (R Z5578 u26 26) u90 90),Z680,Z680⟩,⟨(R (R Z1894 u33 33) u38 38),(R (R (R Z7743 u34 34) u98 98) u108 108),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,Z2878,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4853,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z938 u17 17) u20 20),(R (R (R Z6364 u34 34) u88 88) u98 98),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,(R u106 (R Z2187 u98 98) 106),(R u127 Z3152 127)⟩,⟨⟨Z300,(R (R Z5072 u20 20) u84 84),Z300,Z300⟩,⟨Z1349,Z6832,Z1349,Z1349⟩,(R u63 (R u15 Z2411 15) 63),(R u127 Z3292 127)⟩,⟨⟨(R u15 Z531 15),(R (R Z5301 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1549 u90 90),(R Z7515 u88 88),(R Z1549 u90 90),(R Z1549 u90 90)⟩,Z2678,Z3559⟩,⟨⟨Z712,Z5748,Z712,Z712⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R Z7848 u108 108) u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118)⟩,(R u113 Z2940 113),Z3811⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4904 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1052 86),(R (R Z6493 u34 34) u98 98),(R u86 Z1052 86),(R u86 Z1052 86)⟩,(R (R Z2263 u36 36) u42 42),Z3199⟩,⟨⟨Z349,Z5166,Z349,Z349⟩,⟨Z1400,(R (R Z6982 u34 34) u98 98),Z1400,Z1400⟩,Z2504,Z3351⟩,⟨⟨Z585,Z5458,Z585,Z585⟩,⟨Z1645,(R (R Z7562 u88 88) u118 118),Z1645,Z1645⟩,(R u113 Z2745 113),Z3619⟩,⟨⟨(R u15 Z739 15),Z5835,(R u15 Z739 15),(R u15 Z739 15)⟩,Z2025,Z3002,Z3858⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4964,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R Z6547 u34 34) u98 98),(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,Z2340,(R u63 Z3239 63)⟩,⟨⟨(R Z405 u88 88),(R (R (R (R Z5224 u20 20) u26 26) u84 84) u90 90),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1447,(R Z7123 u108 108),Z1447,Z1447⟩,(R u49 Z2542 49),Z3413⟩,⟨⟨(R u15 Z619 15),(R (R Z5529 u26 26) u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u100 Z1799 100),(R Z7685 u118 118),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u127 Z2840 127),Z3694⟩,⟨⟨(R u79 Z757 79),(R (R Z5992 u34 34) u98 98),(R u79 Z757 79),(R u79 Z757 79)⟩,(R u100 Z2062 100),(R u127 Z3062 127),Z4733⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4811,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u79 Z793 79),(R (R Z6195 u34 34) u98 98),(R u79 Z793 79),(R u79 Z793 79)⟩,(R u106 Z2119 106),Z3115⟩,⟨⟨Z275,Z5044,Z275,Z275⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z6712 u118 118),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,(R u102 Z2383 102),Z3264⟩,⟨⟨Z486,(R (R Z5260 u20 20) u84 84),Z486,Z486⟩,⟨Z1504,(R (R Z7445 u34 34) u98 98),Z1504,Z1504⟩,(R u113 Z2632 113),Z3505⟩,⟨⟨Z691,(R (R Z5585 u26 26) u90 90),Z691,Z691⟩,⟨(R u102 Z1901 102),(R (R Z7751 u34 34) u98 98),(R u102 Z1901 102),(R u102 Z1901 102)⟩,Z2891,Z3761⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4858,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z960,(R Z6387 u88 88),Z960,Z960⟩,Z2193,(R u127 Z3163 127)⟩,⟨⟨(R u15 Z314 15),(R (R Z5104 u26 26) u90 90),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1366,(R (R (R Z6846 u34 34) u98 98) u118 118),Z1366,Z1366⟩,(R u127 (R u79 Z2437 79) 127),(R u127 Z3296 127)⟩,⟨⟨(R u79 Z545 79),(R (R Z5308 u20 20) u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7521 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u100 Z2687 100),Z3581⟩,⟨⟨Z717,Z5823,Z717,Z717⟩,(R (R u102 (R Z1976 u98 98) 102) u118 118),(R u113 Z2952 113),Z3817⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R (R Z4923 u20 20) u26 26) u84 84) u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u86 Z1059 86),(R Z6528 u118 118),(R u86 Z1059 86),(R u86 Z1059 86)⟩,Z2295,Z3210⟩,⟨⟨Z369,Z5180,Z369,Z369⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z6994 u34 34) u98 98),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,(R u49 Z2511 49),Z3357⟩,⟨⟨Z594,Z5495,Z594,Z594⟩,⟨(R Z1656 u88 88),(R (R Z7578 u34 34) u98 98),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R (R Z2776 u22 22) u38 38),Z3647⟩,⟨⟨(R u79 Z744 79),Z5855,(R u79 Z744 79),(R u79 Z744 79)⟩,Z2038,(R Z3013 u90 90),Z3864⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4971 u26 26) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1153,(R (R Z6554 u34 34) u98 98),Z1153,Z1153⟩,Z2344,(R u127 Z3248 127)⟩,⟨⟨(R u1 Z426 1),(R (R (R (R Z5231 u20 20) u26 26) u84 84) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1470,(R Z7163 u108 108),Z1470,Z1470⟩,(R u49 Z2548 49),Z3437⟩,⟨⟨(R u15 Z634 15),(R (R Z5539 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u100 Z1851 100),(R (R Z7690 u34 34) u98 98),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u127 Z2849 127),Z3704⟩,⟨⟨(R u15 Z761 15),(R Z6048 u88 88),(R u15 Z761 15),(R u15 Z761 15)⟩,(R u102 (R u100 Z2067 100) 102),Z3079,Z4753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4815 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),(R (R Z6256 u34 34) u98 98),(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26)⟩,(R Z2135 u97 97),(R Z3122 u108 108)⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R (R (R (R Z5059 u20 20) u26 26) u84 84) u90 90),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1280,(R Z6729 u118 118),Z1280,Z1280⟩,(R u106 Z2387 106),(R u63 Z3268 63)⟩,⟨⟨(R u106 Z498 106),(R (R Z5266 u20 20) u84 84),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u86 Z1528 86),(R (R Z7481 u108 108) u118 118),(R u86 Z1528 86),(R u86 Z1528 86)⟩,(R u113 Z2636 113),Z3522⟩,⟨⟨Z697,Z5728,Z697,Z697⟩,⟨Z1911,(R (R (R Z7759 u34 34) u98 98) u108 108),Z1911,Z1911⟩,(R (R Z2908 u88 88) u118 118),Z3765⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z6410 u34 34) u98 98),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,(R Z2237 u108 108),Z3175⟩,⟨⟨(R u79 Z331 79),(R (R Z5112 u26 26) u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1376,(R Z6930 u118 118),Z1376,Z1376⟩,Z2471,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z556 79),(R (R Z5312 u20 20) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z7525 u34 34) u88 88) u98 98),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u49 Z2705 49),Z3596⟩,⟨⟨Z721,Z5827,Z721,Z721⟩,Z2002,(R u113 Z2958 113),Z3830⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4932 u20 20) u84 84),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u86 Z1107 86),(R (R Z6536 u34 34) u98 98),(R u86 Z1107 86),(R u86 Z1107 86)⟩,Z2319,Z3222⟩,⟨⟨Z380,(R (R Z5209 u20 20) u84 84),Z380,Z380⟩,⟨Z1430,(R Z7032 u118 118),Z1430,Z1430⟩,(R u113 Z2525 113),Z3375⟩,⟨⟨Z605,Z5506,Z605,Z605⟩,⟨Z1784,Z7640,Z1784,Z1784⟩,Z2806,Z3666⟩,⟨⟨(R u79 Z748 79),Z5864,(R u79 Z748 79),(R u79 Z748 79)⟩,(R (R Z2051 u36 36) u38 38),(R u63 Z3037 63),Z3875⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4976 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1176 u88 88),(R (R Z6559 u34 34) u98 98),(R Z1176 u88 88),(R Z1176 u88 88)⟩,Z2351,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z5235 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1480,(R (R Z7228 u34 34) u98 98),Z1480,Z1480⟩,(R u113 Z2576 113),Z3460⟩,⟨⟨(R u79 Z648 79),(R (R Z5562 u26 26) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R (R Z7695 u34 34) u98 98) u118 118),(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,Z2859,Z3722⟩,⟨⟨(R u15 Z765 15),Z6088,(R u15 Z765 15),(R u15 Z765 15)⟩,(R u100 Z2073 100),Z3087,(R (R Z4771 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4781 u20 20) u84 84),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u79 Z786 79),(R (R Z6130 u34 34) u98 98),(R u79 Z786 79),(R u79 Z786 79)⟩,(R (R Z2108 u33 33) u42 42),Z3096⟩,⟨⟨Z249,Z5010,Z249,Z249⟩,⟨Z1191,(R (R Z6566 u34 34) u98 98),Z1191,Z1191⟩,(R u106 Z2375 106),(R u127 Z3257 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z5246 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1494,(R (R Z7355 u34 34) u98 98),Z1494,Z1494⟩,(R u49 Z2606 49),Z3491⟩,⟨⟨(R u79 Z660 79),(R (R Z5574 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1886,(R (R Z7734 u34 34) u98 98),Z1886,Z1886⟩,Z2872,Z3735⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4823 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,(R Z6360 u88 88),Z917,Z917⟩,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R u63 Z3137 63)⟩,⟨⟨(R u102 Z291 102),(R (R Z5068 u20 20) u84 84),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1287 u81 81),(R (R Z6801 u88 88) u108 108),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u106 Z2393 106),(R u63 Z3273 63)⟩,⟨⟨(R u15 Z517 15),(R (R Z5290 u20 20) u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u86 Z1540 86),(R Z7509 u88 88),(R u86 Z1540 86),(R u86 Z1540 86)⟩,(R Z2668 u36 36),Z3543⟩,⟨⟨Z707,Z5741,Z707,Z707⟩,⟨(R u102 Z1954 102),(R (R (R Z7768 u34 34) u98 98) u118 118),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u49 Z2920 49),Z3795⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4900,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z6474 u108 108),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,Z2249,Z3195⟩,⟨⟨(R u79 Z343 79),Z5144,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1392,(R Z6955 u88 88),Z1392,Z1392⟩,(R Z2501 u108 108),Z3324⟩,⟨⟨Z579,(R (R Z5427 u26 26) u90 90),Z579,Z579⟩,⟨Z1630,(R (R (R Z7530 u34 34) u88 88) u98 98),Z1630,Z1630⟩,(R u113 Z2739 113),Z3616⟩,⟨⟨(R u15 Z729 15),Z5832,(R u15 Z729 15),(R u15 Z729 15)⟩,Z2016,Z2992,Z3847⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z4952 u26 26) u90 90),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R Z6543 u34 34) u98 98),(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,Z2331,(R Z3228 u118 118)⟩,⟨⟨(R Z400 u88 88),(R (R Z5221 u20 20) u84 84),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z7090 u88 88) u108 108),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R u113 Z2534 113),Z3397⟩,⟨⟨(R Z615 u108 108),(R (R Z5519 u26 26) u90 90),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u100 Z1796 100),(R (R Z7649 u34 34) u98 98),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u63 Z2826 63),Z3688⟩,⟨⟨(R u79 Z753 79),(R Z5976 u88 88),(R u79 Z753 79),(R u79 Z753 79)⟩,(R u102 Z2059 102),(R u127 Z3056 127),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4802,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z790 79),Z6156,(R u79 Z790 79),(R u79 Z790 79)⟩,(R u106 Z2113 106),Z3108⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z5032,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1248,(R Z6696 u118 118),Z1248,Z1248⟩,(R u106 (R u102 Z2379 102) 106),(R u127 Z3261 127)⟩,⟨⟨(R Z481 u42 42),(R (R Z5254 u20 20) u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1499,(R Z7399 u88 88),Z1499,Z1499⟩,(R u113 Z2622 113),Z3498⟩,⟨⟨Z688,(R (R Z5580 u26 26) u90 90),Z688,Z688⟩,⟨(R (R Z1896 u33 33) u38 38),(R (R Z7748 u34 34) u98 98),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,Z2881,Z3758⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4854,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z939 u17 17) u20 20),(R Z6372 u88 88),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R u127 Z3153 127)⟩,⟨⟨(R u15 Z305 15),(R (R Z5088 u26 26) u90 90),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1350,(R Z6837 u118 118),Z1350,Z1350⟩,(R u63 (R u15 Z2417 15) 63),(R u127 Z3293 127)⟩,⟨⟨(R u79 Z539 79),(R (R Z5302 u20 20) u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7518 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u100 Z2679 100),Z3560⟩,⟨⟨Z713,Z5749,Z713,Z713⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u118 118),(R Z7852 u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118)⟩,(R u113 Z2943 113),Z3813⟩⟩,⟨⟨⟨Z139,(R (R Z4907 u26 26) u90 90),Z139,Z139⟩,⟨(R u86 Z1053 86),(R (R Z6494 u34 34) u98 98),(R u86 Z1053 86),(R u86 Z1053 86)⟩,(R (R Z2264 u36 36) u42 42),Z3200⟩,⟨⟨Z353,Z5167,Z353,Z353⟩,⟨Z1401,Z6985,Z1401,Z1401⟩,(R Z2505 u108 108),Z3352⟩,⟨⟨Z588,Z5460,Z588,Z588⟩,⟨(R Z1653 u88 88),(R Z7563 u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R Z2750 u118 118),Z3620⟩,⟨⟨(R u15 Z741 15),Z5836,(R u15 Z741 15),(R u15 Z741 15)⟩,Z2027,(R u106 Z3003 106),Z3860⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4966 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1129,(R (R Z6548 u34 34) u98 98),Z1129,Z1129⟩,Z2341,(R u63 Z3242 63)⟩,⟨⟨Z406,(R (R (R (R Z5227 u20 20) u26 26) u84 84) u90 90),Z406,Z406⟩,⟨Z1452,(R (R Z7130 u34 34) u98 98),Z1452,Z1452⟩,(R u49 Z2543 49),Z3417⟩,⟨⟨(R u15 Z621 15),(R (R Z5531 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u100 Z1800 100),(R Z7687 u118 118),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u127 Z2841 127),Z3696⟩,⟨⟨Z758,(R Z6012 u108 108),Z758,Z758⟩,(R u100 Z2063 100),(R u127 Z3063 127),(R (R Z4734 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4812,Z35,Z35⟩,⟨(R u79 Z794 79),(R (R Z6196 u34 34) u98 98),(R u79 Z794 79),(R u79 Z794 79)⟩,Z2122,(R Z3118 u108 108)⟩,⟨⟨(R u86 Z276 86),Z5051,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1273,Z6719,Z1273,Z1273⟩,Z2384,(R u63 Z3265 63)⟩,⟨⟨(R u106 Z489 106),(R (R Z5262 u20 20) u84 84),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1510,(R (R Z7446 u34 34) u98 98),Z1510,Z1510⟩,(R u113 Z2633 113),Z3506⟩,⟨⟨Z694,Z5655,Z694,Z694⟩,⟨(R u102 Z1905 102),(R (R (R Z7752 u34 34) u98 98) u118 118),(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z2902,Z3762⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4877,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z961,(R Z6388 u88 88),Z961,Z961⟩,Z2212,(R u127 Z3164 127)⟩,⟨⟨(R u15 Z317 15),(R (R Z5107 u26 26) u90 90),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1369,(R Z6879 u118 118),Z1369,Z1369⟩,(R u127 (R u79 Z2443 79) 127),(R u127 Z3297 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z5309 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z7522 u34 34) u88 88) u98 98),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u100 Z2690 100),Z3585⟩,⟨⟨Z718,Z5824,Z718,Z718⟩,Z1977,(R u113 Z2953 113),Z3823⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4926 u20 20) u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1063,Z6532,Z1063,Z1063⟩,Z2300,Z3215⟩,⟨⟨Z372,Z5187,Z372,Z372⟩,⟨(R Z1419 u20 20),(R (R (R Z6996 u34 34) u98 98) u108 108),(R Z1419 u20 20),(R Z1419 u20 20)⟩,(R u49 Z2514 49),Z3359⟩,⟨⟨Z599,Z5496,Z599,Z599⟩,⟨(R Z1657 u88 88),(R (R Z7590 u34 34) u98 98),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R (R Z2777 u22 22) u38 38),Z3651⟩,⟨⟨(R u79 Z745 79),Z5856,(R u79 Z745 79),(R u79 Z745 79)⟩,Z2039,(R u63 Z3024 63),Z3866⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4973 u26 26) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1154,(R (R Z6555 u34 34) u98 98),Z1154,Z1154⟩,Z2345,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z5232 u20 20) u26 26) u84 84) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1471,(R Z7203 u88 88),Z1471,Z1471⟩,(R u49 Z2550 49),Z3452⟩,⟨⟨(R u79 Z645 79),(R (R Z5540 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u100 Z1854 100),(R (R Z7691 u34 34) u98 98),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u127 Z2850 127),Z3706⟩,⟨⟨(R u15 Z762 15),(R (R Z6062 u34 34) u98 98),(R u15 Z762 15),(R u15 Z762 15)⟩,(R u102 (R u100 Z2068 100) 102),Z3080,(R (R Z4754 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4818 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z887 u17 17) u20 20) u22 22),(R Z6296 u88 88),(R (R (R Z887 u17 17) u20 20) u22 22),(R (R (R Z887 u17 17) u20 20) u22 22)⟩,(R u106 Z2168 106),(R Z3123 u108 108)⟩,⟨⟨(R u86 Z285 86),(R (R Z5060 u20 20) u84 84),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z6734 u88 88),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u102 Z2388 102),(R u63 Z3269 63)⟩,⟨⟨(R u106 Z500 106),(R (R Z5267 u20 20) u84 84),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1529,(R Z7490 u88 88),Z1529,Z1529⟩,Z2645,Z3524⟩,⟨⟨Z702,Z5731,Z702,Z702⟩,⟨Z1912,(R (R (R Z7760 u34 34) u98 98) u108 108),Z1912,Z1912⟩,(R (R Z2909 u88 88) u118 118),Z3767⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z6411 u34 34) u98 98),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,(R Z2238 u108 108),Z3177⟩,⟨⟨(R u79 Z334 79),(R (R Z5114 u26 26) u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1381,(R Z6947 u88 88),Z1381,Z1381⟩,Z2476,Z3317⟩,⟨⟨(R u79 Z557 79),(R (R Z5418 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1606,(R (R (R (R Z7526 u34 34) u88 88) u98 98) u108 108),Z1606,Z1606⟩,(R u49 Z2706 49),Z3604⟩,⟨⟨Z722,Z5828,Z722,Z722⟩,Z2003,Z2961,Z3831⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z4933 u20 20) u84 84),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u86 Z1108 86),(R (R Z6538 u34 34) u98 98),(R u86 Z1108 86),(R u86 Z1108 86)⟩,Z2326,(R Z3224 u118 118)⟩,⟨⟨Z386,(R (R Z5211 u20 20) u84 84),Z386,Z386⟩,⟨Z1439,(R Z7036 u118 118),Z1439,Z1439⟩,(R u113 Z2526 113),Z3376⟩,⟨⟨Z608,Z5507,Z608,Z608⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z7641 u118 118),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R u63 Z2811 63),Z3680⟩,⟨⟨(R u79 Z749 79),Z5867,(R u79 Z749 79),(R u79 Z749 79)⟩,(R (R Z2052 u36 36) u38 38),(R u127 Z3045 127),Z3879⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4977 u26 26) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1177 u88 88),(R (R Z6560 u34 34) u98 98),(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2352,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z5239 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1481,Z7237,Z1481,Z1481⟩,(R (R Z2593 u98 98) u118 118),Z3465⟩,⟨⟨(R u79 Z656 79),(R (R Z5563 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R Z7723 u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,Z2860,Z3726⟩,⟨⟨(R u15 Z766 15),(R Z6096 u118 118),(R u15 Z766 15),(R u15 Z766 15)⟩,(R u100 Z2074 100),Z3091,(R (R Z4773 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21590 ok21590)
