import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s38093 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424537) (lf 9003074034455920082956) (lf 90117)) (node (lf 10805780625) (lf 9297861653864642740240) (lf 8117513256112264724548) (lf 10805780625)) (node (lf 860231) (lf 7084387489496965791790) (lf 860231) (lf 860231)) (node (lf 66528037642281) (lf 129755190755376) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 42333143965709) (lf 3162439) (lf 9002947938064399990804) (lf 42333143965709)) (node (lf 61026184060971) (lf 9150566924451595370512) (lf 61026184060971) (lf 61026184060971)) (node (lf 936862535504150670) (lf 9298239979323086733370) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 111225898279995991999184944) (lf 945870277333106768) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 7748434236364146507923) (lf 3342709) (lf 936849882931986480) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 8043735262827291246616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470319301) (lf 8855401042256591503444) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577650871) (lf 828737101985349640) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111123) (lf 1080971124630487086) (lf 9002857885863061717048) (lf 14698111123)) (node (lf 12953559197) (lf 9298275991627431346204) (lf 12953559197) (lf 12953559197)) (node (lf 68725718556749) (lf 1044912086343999500) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056879) (lf 9003056017858387312648) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4630618117) (lf 3227943) (lf 801722100888240148) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 7600842263873569800208) (lf 8707854103567829532742) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 1080959575597350958) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846266603) (lf 945860937456959544) (lf 16846266603) (lf 16846266603))) (node (node (lf 5301985295) (lf 3539277) (lf 945847186716229670) (lf 5301985295)) (node (lf 35737416622097) (lf 837753097467265048) (lf 35737416622097) (lf 35737416622097)) (node (lf 14027448465) (lf 9298113881832055013440) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011731804368) (lf 6272523563778688778248) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14295408787) (lf 3506559) (lf 936856480001851440) (lf 14295408787)) (node (lf 66524279136297) (lf 954848888546983964) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804116164807) (lf 9298239996915272777818) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315284664) (lf 8560090965708674318344) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85837127663781805736230924) (lf 1080971125838446656) (lf 8560226100085774745656) (lf 85837127663781805736230924)) (node (lf 1564847) (lf 954863182198259752) (lf 1564847) (lf 1564847)) (node (lf 139103053717661) (lf 936830092729516052) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023663) (lf 882782497342357516) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1122313) (lf 3244337) (lf 6936804515414115024916) (lf 1122313)) (node (lf 57727112241161) (lf 9297996761853464100880) (lf 9003074072938827055186) (lf 57727112241161)) (node (lf 59928551710789) (lf 8855274924974350483510) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788193594314408036) (lf 1062954528037240892) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 82208726765350394861289480) (lf 3391835) (lf 8560181054193896308774) (lf 82208726765350394861289480)) (node (lf 16308953267) (lf 7084369463003828371480) (lf 16308953267) (lf 16308953267)) (node (lf 133605361361107) (lf 1135020364117164108) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727329415253) (lf 6789068426640514777096) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12282159239) (lf 878307490654584856) (lf 1062963868517138480) (lf 12282159239)) (node (lf 1116998273120780440) (lf 9150404801462079504412) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 696345) (lf 882810539452432392) (lf 696345) (lf 696345)) (node (lf 16846119099) (lf 7748479262460251439112) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117414157133615939724) (lf 1117009268907638868) (lf 8707746011679214305340) (lf 8117414157133615939724)) (node (lf 614467) (lf 981890277923356712) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 1098983323579875366) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105593) (lf 9002839847275296391180) (lf 2105593) (lf 2105593)))) (node (node (node (lf 5033271307) (lf 3244349) (lf 7748515297854340235284) (lf 5033271307)) (node (lf 15772115115) (lf 7822347307946563190800) (lf 15772115115) (lf 15772115115)) (node (lf 100344237589254090412032012) (lf 9150666024534118629430) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194347) (lf 1098986069003329604) (lf 16175194347) (lf 16175194347))) (node (node (lf 936836693155233932) (lf 3178861) (lf 8707746001783609655338) (lf 936836693155233932)) (node (lf 1548473) (lf 8855301930079440338968) (lf 1548473) (lf 1548473)) (node (lf 64327135158341) (lf 7896161339924160348238) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712114389) (lf 8117315064743311228936) (lf 16712114389) (lf 16712114389))) (node (node (lf 101715631349897) (lf 1116999920441557020) (lf 7453367409167124955186) (lf 101715631349897)) (node (lf 68723839311931) (lf 981870486714155036) (lf 68723839311931) (lf 68723839311931)) (node (lf 138003542139035) (lf 747674510333100044) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067180221) (lf 8707754990291166740488) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1269903) (lf 684626313297985552) (lf 9003056046445689634876) (lf 1269903)) (node (lf 6912925767) (lf 1080980466318344232) (lf 6912925767) (lf 6912925767)) (node (lf 7449927719) (lf 105015977410608) (lf 7449927719) (lf 7449927719)) (node (lf 3260685) (lf 7674737324360576057356) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 7231871355800711905300) (lf 77978150488493595035746308)) (node (lf 1319057) (lf 864770297587630096) (lf 8560280149878373056580) (lf 1319057)) (node (lf 7047094341) (lf 9297996778346138517550) (lf 7047094341) (lf 7047094341)) (node (lf 136905372803303) (lf 860290894866645042) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9887797112474035109892) (lf 3293511) (lf 9002956945263654748180) (lf 9887797112474035109892)) (node (lf 91277957943850287122169870) (lf 9298275985030361579536) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 963875879145537600) (lf 1712209) (lf 1712209)) (node (lf 111225898279994892218925104) (lf 1098992666073096272) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 46731190542357) (lf 3539321) (lf 1062950674377408560) (lf 46731190542357)) (node (lf 135801968418983) (lf 8043744270026546003992) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510330671253) (lf 9150566961834990714964) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121131113) (lf 909801896485978120) (lf 8121131113) (lf 8121131113))) (node (node (lf 8043618171440365453450) (lf 963877534855512118) (lf 7748515317645549535288) (lf 8043618171440365453450)) (node (lf 139101174472861) (lf 95662612267048) (lf 139101174472861) (lf 139101174472861)) (node (lf 12839492372788973043788) (lf 1098955282677751820) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 974959) (lf 6567707499954620760076) (lf 974959) (lf 974959)))) (node (node (node (lf 4764803079) (lf 3424553) (lf 909808493555744788) (lf 4764803079)) (node (lf 127005338427527) (lf 8855220860888101011472) (lf 8707809069770579001418) (lf 127005338427527)) (node (lf 129207314800843) (lf 8855364992568851546158) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 1062954527768805432) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892722831) (lf 3490127) (lf 7305739406784581795878) (lf 13892722831)) (node (lf 62126769446953) (lf 954846689523728408) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728595) (lf 9298122889031309770816) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 6936606350433440595976) (lf 7718199347) (lf 7718199347))) (node (node (lf 14295474325) (lf 107212047712272) (lf 1062957271447273520) (lf 14295474325)) (node (lf 66524816023577) (lf 1116978477548240924) (lf 66524816023577) (lf 66524816023577)) (node (lf 135254360342726) (lf 630578720997998600) (lf 135254360342726) (lf 135254360342726)) (node (lf 2056315) (lf 7231952413996934955016) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186381) (lf 117660831105100) (lf 8560280143281303289912) (lf 103914386186381)) (node (lf 96718788228421268288241712) (lf 1135007169977434152) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 778319) (lf 1044916484390510612) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 990868890009862156) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2751602697) (lf 3309875) (lf 7748461254658811691028) (lf 2751602697)) (node (lf 57728185999369) (lf 7896071233846752313360) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551710733) (lf 8855301946572114755638) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788193594314358860) (lf 909834889686761540) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 82209907429036952849072136) (lf 3539291) (lf 846770192460939306) (lf 82209907429036952849072136)) (node (lf 133602945163411) (lf 9150404799263056248856) (lf 133602945163411) (lf 133602945163411)) (node (lf 8043744303020015894674) (lf 1117009263874179148) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724936103172250681428) (lf 7674512142180183867400) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1253401) (lf 963877532842246168) (lf 1098993765584617520) (lf 1253401)) (node (lf 67623924949035) (lf 8855274910680699322396) (lf 67623924949035) (lf 67623924949035)) (node (lf 1794139) (lf 909801897895477256) (lf 1794139) (lf 1794139)) (node (lf 70926889558125) (lf 9002857859474782650376) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 270351) (lf 1117010368419266646) (lf 8560181066288524214332) (lf 270351)) (node (lf 1663171) (lf 113254932774952) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 860288695306485802) (lf 1990891) (lf 1990891)) (node (lf 2105537) (lf 7748479264659274694668) (lf 2105537) (lf 2105537)))) (node (node (node (lf 11476770955) (lf 3375425) (lf 9002893894868871446548) (lf 11476770955)) (node (lf 1400973) (lf 9150512881256066826256) (lf 1400973) (lf 1400973)) (node (lf 44535523139655) (lf 8043645209526441345082) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943823) (lf 1044943978019749958) (lf 16040943823) (lf 16040943823))) (node (node (lf 3422724115) (lf 3342701) (lf 828760191729549360) (lf 3422724115)) (node (lf 2007225) (lf 954846689524023320) (lf 2007225) (lf 2007225)) (node (lf 7852499029) (lf 9298113889528636407886) (lf 7852499029) (lf 7852499029)) (node (lf 8121147479) (lf 6789167505832317108232) (lf 8121147479) (lf 8121147479))) (node (node (lf 828746454143238280) (lf 5100601379) (lf 8560172053591711318066) (lf 828746454143238280)) (node (lf 1423205656265465914) (lf 7822347314543632957468) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1126020867820241098) (lf 860285394758287372) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 141304224653533) (lf 9002920909869565952008) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1564815) (lf 8043465042451602014224) (lf 8560181070686570725444) (lf 1564815)) (node (lf 1035945575865442498) (lf 1080981565829988392) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638257863) (lf 108864469516336) (lf 15638257863) (lf 15638257863)) (node (lf 3408145) (lf 7748542315054057996300) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204363) (lf 3522845) (lf 6567806583544469602324) (lf 1204363)) (node (lf 417827) (lf 963849490866176016) (lf 9003056050843736145988) (lf 417827)) (node (lf 7046995977) (lf 7896071250339426730030) (lf 7046995977) (lf 7046995977)) (node (lf 16644907238) (lf 1044940128856637490) (lf 16644907238) (lf 16644907238))) (node (node (lf 10537246859) (lf 3244363) (lf 8707908119275567382548) (lf 10537246859)) (node (lf 855780147877691534) (lf 6862891440528599253016) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7583965263) (lf 1135012667535753280) (lf 7583965263) (lf 7583965263)) (node (lf 141303419347177) (lf 1062970465587028060) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10182981044251920580612) (lf 3391869) (lf 909830483788398640) (lf 10182981044251920580612)) (node (lf 9076653869361651925142) (lf 9298239960631389061144) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990909030104334484) (lf 9298276022413756923988) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 113643749955258445950943288) (lf 1062924286098276360) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 33537050976269) (lf 963877535123947578) (lf 9002893914660080746552) (lf 33537050976269)) (node (lf 1564735) (lf 981880382318559272) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 81370236190740) (lf 14832853205) (lf 14832853205)) (node (lf 115457138689183988937637950) (lf 7748299120674179547148) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 11208302727) (lf 3244331) (lf 1098959680723877908) (lf 11208302727)) (node (lf 126455515504774) (lf 7084369458605781860368) (lf 8707908148962381332554) (lf 126455515504774)) (node (lf 1053962173398212802) (lf 9150539919346505515054) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9224444023324234301610) (lf 882808887433527356) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892706439) (lf 3227987) (lf 7231970444888118886438) (lf 13892706439)) (node (lf 11216124835161333678120) (lf 1116976278524985368) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 102158438020456222141603906) (lf 9150666030031676768320) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662515) (lf 7674476113383164837896) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838675991) (lf 954870333050617872) (lf 1044943972181000240) (lf 5838675991)) (node (lf 12953526455) (lf 783712102170083356) (lf 12953526455) (lf 12953526455)) (node (lf 1108003719927611542) (lf 105012487651336) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980599027) (lf 8117396129536604045320) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506840682645) (lf 963883583041880142) (lf 9003056044246666379320) (lf 121506840682645)) (node (lf 869299194305118368) (lf 981886979388424232) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 14765654176) (lf 105014500917286) (lf 14765654176) (lf 14765654176)) (node (lf 8658034801) (lf 7231925394598193938444) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 83572548509830) (lf 3506487) (lf 7305757411287486660628) (lf 83572548509830)) (node (lf 1400875) (lf 9298023783451228373008) (lf 1400875) (lf 1400875)) (node (lf 59929625501773) (lf 963870381587398710) (lf 59929625501773) (lf 59929625501773)) (node (lf 16980517101) (lf 945863686705791044) (lf 16980517101) (lf 16980517101))) (node (node (lf 114908697059465) (lf 3293533) (lf 1062942977795948586) (lf 114908697059465)) (node (lf 1515699) (lf 7822257240352062128152) (lf 1515699) (lf 1515699)) (node (lf 1744981) (lf 1117010363385823308) (lf 1744981) (lf 1744981)) (node (lf 139104933028083) (lf 8707529810309797806088) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3825410069) (lf 1135014318682636312) (lf 1062977062656868400) (lf 3825410069)) (node (lf 138001260044443) (lf 7822284264148849655836) (lf 138001260044443) (lf 138001260044443)) (node (lf 104575551798932480008470554) (lf 1044940126038065160) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68726792364093) (lf 7748515291257270468616) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 188431) (lf 1117024662070427760) (lf 8560199080687033729084) (lf 188431)) (node (lf 97926681115943859833552900) (lf 131948912148520) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 936842187357421610) (lf 7315726437) (lf 7315726437)) (node (lf 3260675) (lf 7453367388276404027404) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11476885643) (lf 3506497) (lf 7748542319452104507412) (lf 11476885643)) (node (lf 15906201741) (lf 8855391997673941401616) (lf 15906201741) (lf 15906201741)) (node (lf 114912858300615) (lf 954865381221695546) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040714415) (lf 936859779543466058) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403094675) (lf 3457393) (lf 990889780730806320) (lf 10403094675)) (node (lf 16443220117) (lf 1116976278525280280) (lf 16443220117) (lf 16443220117)) (node (lf 7852433429) (lf 9298122896727891165262) (lf 7852433429) (lf 7852433429)) (node (lf 16712130803) (lf 7453250292487068925960) (lf 16712130803) (lf 16712130803))) (node (node (lf 3959660571) (lf 131954482479144) (lf 9002902918560800620594) (lf 3959660571)) (node (lf 12953559227) (lf 8043735265026314502172) (lf 12953559227) (lf 12953559227)) (node (lf 1126020317460381850) (lf 882782499154460684) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 139104127525053) (lf 9002947931467330224136) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 4362346525) (lf 702640709391581200) (lf 7748542345840383574084) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 1117012562409111592) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 114362027737136) (lf 16577781959) (lf 16577781959)) (node (lf 3522833) (lf 9002920912068589207564) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 872488965) (lf 3473695) (lf 7674611227969055965204) (lf 872488965)) (node (lf 30239724199943) (lf 1134986279256391696) (lf 8707773038774536716358) (lf 30239724199943)) (node (lf 860169) (lf 9298023799943902789678) (lf 860169) (lf 860169)) (node (lf 7315742795) (lf 882806688410271800) (lf 7315742795) (lf 7315742795))) (node (node (lf 1140973575) (lf 3375437) (lf 828753594659766310) (lf 1140973575)) (node (lf 8781505959233624260750) (lf 9150287705672744402968) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436448785) (lf 9298086860234290741312) (lf 5436448785) (lf 5436448785)) (node (lf 9445818464107210014928) (lf 1099005865245966440) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10268876947) (lf 3539325) (lf 1062952873400696880) (lf 10268876947)) (node (lf 35737953558569) (lf 837755296490520604) (lf 35737953558569) (lf 35737953558569)) (node (lf 1761367) (lf 9150666042126304673878) (lf 1761367) (lf 1761367)) (node (lf 136905641238713) (lf 7453286321284087955464) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85837127537679366701088780) (lf 927848738507571264) (lf 8117477220718175928376) (lf 85837127537679366701088780)) (node (lf 516143) (lf 837769590141796392) (lf 516143) (lf 516143)) (node (lf 121510733455517) (lf 882810540257738772) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105535) (lf 6789149493632830849036) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11208417415) (lf 3359023) (lf 7674647256766074994708) (lf 11208417415)) (node (lf 26940786663433) (lf 7084387473004291375120) (lf 8707908152260916215888) (lf 26940786663433)) (node (lf 44535388921925) (lf 9298239972726016966702) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727060930661) (lf 945860937725395004) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 26939175837705) (lf 3277145) (lf 7674728331454972461094) (lf 26939175837705)) (node (lf 11289920813158002606098) (lf 7822203197156533583896) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 102158438020456222074355730) (lf 963883575726948428) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315699) (lf 8707493781512778776584) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282175639) (lf 878287699444989976) (lf 1044946171204288560) (lf 12282175639)) (node (lf 12953526425) (lf 9297942725255005323292) (lf 12953526425) (lf 12953526425)) (node (lf 991319) (lf 828737104602660872) (lf 991319) (lf 991319)) (node (lf 16846315739) (lf 7231970428395444469768) (lf 16846315739) (lf 16846315739))) (node (node (lf 121508719730829) (lf 981901280086278228) (lf 7674728343549600366652) (lf 121508719730829)) (node (lf 1153027620231119008) (lf 105558217064488) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 876645) (lf 882810541465698342) (lf 876645) (lf 876645)) (node (lf 17249050865) (lf 7674674273965792755724) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10201727113) (lf 3391803) (lf 9002857866071852417044) (lf 10201727113)) (node (lf 12550791339) (lf 981863889644388368) (lf 12550791339) (lf 12550791339)) (node (lf 51132458639373) (lf 9150512902146787754038) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211047) (lf 1044942872669577284) (lf 7584211047) (lf 7584211047))) (node (node (lf 114909770817673) (lf 3260771) (lf 7305793452179133595690) (lf 114909770817673)) (node (lf 16443220147) (lf 7600923333064909127704) (lf 16443220147) (lf 16443220147)) (node (lf 5704933397) (lf 1135026961187029068) (lf 5704933397) (lf 5704933397)) (node (lf 16980549875) (lf 6936723444023752441864) (lf 16980549875) (lf 16980549875))) (node (node (lf 84122774184073) (lf 927848736091652124) (lf 7231970451485188653106) (lf 84122774184073)) (node (lf 9224227824150619963546) (lf 9298023790048298139676) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003542139091) (lf 1098983321566609416) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672121417788) (lf 9002893888271801679880) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319063) (lf 6420151563962208682000) (lf 9002956967253887303740) (lf 1319063)) (node (lf 1630279) (lf 981897974504865832) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 1098983323848310826) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 8560172032700990390284) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155085) (lf 3227973) (lf 9002920916466635718676) (lf 1155085)) (node (lf 129754989936780) (lf 8855401004873196158992) (lf 129754989936780) (lf 129754989936780)) (node (lf 114912858267791) (lf 7896161328929044070458) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722695729) (lf 1044946171204460618) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14161207443) (lf 3178869) (lf 846777889042399280) (lf 14161207443)) (node (lf 31339772796967) (lf 8855364980474223640600) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 9150666037728258162766) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 8560054936911655288840) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361547) (lf 95662612439086) (lf 7453331383668640809016) (lf 10537361547)) (node (lf 12685107357) (lf 8043744272225569259548) (lf 12685107357) (lf 12685107357)) (node (lf 51133398294557) (lf 936825694683004940) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513899808129212) (lf 8560280116893024223240) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10805813401) (lf 702640711807500304) (lf 9002920942854914785348) (lf 10805813401)) (node (lf 4765294601) (lf 1135043453861691432) (lf 4765294601) (lf 4765294601)) (node (lf 1908841) (lf 120959097602096) (lf 1908841) (lf 1908841)) (node (lf 3293461) (lf 9002956940865608237068) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155653) (lf 3473689) (lf 747678905225494548) (lf 155653)) (node (lf 12953329817) (lf 783705503087001616) (lf 8560235113882099269700) (lf 12953329817)) (node (lf 581641) (lf 837765193303277614) (lf 581641) (lf 581641)) (node (lf 7584161833) (lf 134153237332016) (lf 7584161833) (lf 7584161833))) (node (node (lf 42333143932933) (lf 3211591) (lf 8117513229723985657876) (lf 42333143932933)) (node (lf 61026184060967) (lf 9298140877041540218896) (lf 61026184060967) (lf 61026184060967)) (node (lf 1071971074416656526) (lf 9298276008120105762874) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 111225344864161882050265136) (lf 990906273606893648) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1220629) (lf 3252619) (lf 945857082320945200) (lf 1220629)) (node (lf 101717107957927) (lf 8855392002071987912728) (lf 101717107957927) (lf 101717107957927)) (node (lf 117112149942421) (lf 9150548947436481200212) (lf 117112149942421) (lf 117112149942421)) (node (lf 9150697582724241866934) (lf 846751500763267080) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550627467) (lf 1116999921649516590) (lf 7305793459875714990136) (lf 12550627467)) (node (lf 16980123837) (lf 819750793317302312) (lf 16980123837) (lf 16980123837)) (node (lf 51132995575837) (lf 1062954524816015372) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056863) (lf 9003074032256896827400) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630683653) (lf 3309863) (lf 828743699055116308) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 7822203192758487072784) (lf 8707908146763358076998) (lf 88859811120682653817520134)) (node (lf 99740291179273090748661770) (lf 1116988373153185838) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726091) (lf 990893079467360312) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956875) (lf 3359055) (lf 1044926379994775590) (lf 9731956875)) (node (lf 62126769446959) (lf 864774695634141208) (lf 62126769446959) (lf 62126769446959)) (node (lf 132505178595473) (lf 8043744292016778559552) (lf 132505178595473) (lf 132505178595473)) (node (lf 1153054011597586640) (lf 630578717843881992) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10537345173) (lf 107215269134371) (lf 945863679390810160) (lf 10537345173)) (node (lf 66524279136281) (lf 963856087935942684) (lf 66524279136281) (lf 66524279136281)) (node (lf 118211661586583) (lf 9298276037806919712880) (lf 118211661586583) (lf 118211661586583)) (node (lf 1121531563521933496) (lf 8707664918298619166728) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 86322065875085) (lf 1116999922857476160) (lf 8707800052675719594040) (lf 86322065875085)) (node (lf 1581121) (lf 981884780365135912) (lf 1581121) (lf 1581121)) (node (lf 1135028616763703452) (lf 945837291984273428) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2023615) (lf 909804095509233676) (lf 2023615) (lf 2023615)))) (node (node (node (lf 22541129293831) (lf 3162419) (lf 7231952420594004721684) (lf 22541129293831)) (node (lf 31339370061833) (lf 864770298393133072) (lf 8707908158857985982556) (lf 31339370061833)) (node (lf 42336231399437) (lf 9150422830154240180278) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429734148749317144652) (lf 1098983325056270396) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 82209907356971112272592904) (lf 3440987) (lf 8707854085975643488294) (lf 82209907356971112272592904)) (node (lf 12550824083) (lf 819738700165857304) (lf 12550824083) (lf 12550824083)) (node (lf 133605361377491) (lf 963886874261880908) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867093) (lf 6936642379230459625480) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429642887) (lf 107212584878104) (lf 990907372917112880) (lf 14429642887)) (node (lf 1531963) (lf 7084387479601361141788) (lf 1531963) (lf 1531963)) (node (lf 8120868889) (lf 882780300131205128) (lf 8120868889) (lf 8120868889)) (node (lf 9298289549712696230074) (lf 8117414143935113560072) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8117414155484147122316) (lf 1135023667417153620) (lf 9002893916859104002108) (lf 8117414155484147122316)) (node (lf 680003) (lf 1080969471201902632) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 1098969576328912934) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 7231970430594467725324) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 5033517067) (lf 3277117) (lf 8117450179329202356244) (lf 5033517067)) (node (lf 15771984011) (lf 7896134284241535614992) (lf 15771984011) (lf 15771984011)) (node (lf 100344827939109294114947084) (lf 864793388137316410) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194343) (lf 909835982755938374) (lf 16175194343) (lf 16175194343))) (node (node (lf 936836693155233928) (lf 3244397) (lf 8560181056392919564330) (lf 936836693155233928)) (node (lf 12685090965) (lf 9150449835259330035736) (lf 12685090965) (lf 12685090965)) (node (lf 46734814781461) (lf 8043735292514105196622) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549845) (lf 8560036922513145774088) (lf 16980549845) (lf 16980549845))) (node (node (lf 6789122479188201341064) (lf 107214061027368) (lf 7674728338052042227762) (lf 6789122479188201341064)) (node (lf 68723570860061) (lf 1080949679992700956) (lf 68723570860061) (lf 68723570860061)) (node (lf 138003407855819) (lf 860280996711710732) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067049149) (lf 8117477194329896861704) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1564827) (lf 7600743184681767469072) (lf 7453376426261984362564) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 1117009263874179112) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6912794663) (lf 103360468844592) (lf 6912794663) (lf 6912794663)) (node (lf 3293453) (lf 8560181039900245147660) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138823) (lf 3440925) (lf 8560036929110215540756) (lf 1138823)) (node (lf 1581217) (lf 79169937801232) (lf 8707854102468317904964) (lf 1581217)) (node (lf 5436383241) (lf 864786791067549742) (lf 5436383241) (lf 5436383241)) (node (lf 136355549880550) (lf 882810542271004722) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 9887797112474236461060) (lf 3342663) (lf 8560280123490093989908) (lf 9887797112474236461060)) (node (lf 91277957943850287122137102) (lf 702645107438092312) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465229) (lf 981890277923455040) (lf 5436465229) (lf 5436465229)) (node (lf 132507192107241) (lf 1044950569250971730) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10182728842672787832836) (lf 3187075) (lf 1098979471933243440) (lf 10182728842672787832836)) (node (lf 135801968320663) (lf 9150548914451132366872) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007206549) (lf 9298140914424935563348) (lf 134705007206549) (lf 134705007206549)) (node (lf 66528306077753) (lf 936823494652854280) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1286173) (lf 1116999922186387510) (lf 8117450199120411656248) (lf 1286173)) (node (lf 1548445) (lf 927837185984806952) (lf 1548445) (lf 1548445)) (node (lf 12839352759550854397980) (lf 860278798225293332) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 974943) (lf 6789068428839538032652) (lf 974943) (lf 974943)))) (node (node (node (lf 4765048839) (lf 3506473) (lf 990873288056373268) (lf 4765048839)) (node (lf 127005875298439) (lf 9150368766067990708240) (lf 9002956974950468698186) (lf 127005875298439)) (node (lf 120410416439435) (lf 7896161322331974303790) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 1098983324787834936) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745222795) (lf 3539279) (lf 7674674288259443916838) (lf 11745222795)) (node (lf 62125695639569) (lf 963853888912687128) (lf 62125695639569) (lf 62125695639569)) (node (lf 50033618231379) (lf 8855419045659984740416) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577896691) (lf 7231754255613330292744) (lf 16577896691) (lf 16577896691))) (node (node (lf 954848893111279762) (lf 878297594512916496) (lf 1098986069003108400) (lf 954848893111279762)) (node (lf 66524279021593) (lf 1134992876326158364) (lf 66524279021593) (lf 66524279021593)) (node (lf 118211594469526) (lf 666607518017028104) (lf 118211594469526) (lf 118211594469526)) (node (lf 8389615707) (lf 7305739390291907379208) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506572230797) (lf 136352529055820) (lf 8707854095871248138296) (lf 121506572230797)) (node (lf 96718788228421268288241696) (lf 864793387331960872) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 17248788689) (lf 1062954525352886292) (lf 17248788689) (lf 17248788689)) (node (lf 8658067577) (lf 1044912086343614476) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2751668233) (lf 3326259) (lf 8117396136133673811988) (lf 2751668233)) (node (lf 10920940892388331929608) (lf 8043645186436697161744) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 51132727140421) (lf 9150449851752004452406) (lf 51132727140421) (lf 51132727140421)) (node (lf 139104396091627) (lf 909834883244310596) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 82209907429036952849055752) (lf 3178845) (lf 882798990016774186) (lf 82209907429036952849055752)) (node (lf 133603213598867) (lf 9297978751853001097240) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929188018558074372242) (lf 1135023662652096588) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724918087124272316500) (lf 7748299118475156291592) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1677910037) (lf 981891931351760920) (lf 1044956066809086000) (lf 1677910037)) (node (lf 94905178124558541550665754) (lf 9150422815860589019164) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398278219) (lf 936823495659749384) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366109) (lf 7305793433487435923464) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 778273) (lf 1135024766928781398) (lf 8707755018878469062716) (lf 778273)) (node (lf 1728707) (lf 116553870311464) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 860290894329774122) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 8117414146134136815628) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13624254603) (lf 3408193) (lf 8560181044298291658772) (lf 13624254603)) (node (lf 1941675) (lf 9298086833846011674640) (lf 1941675) (lf 1941675)) (node (lf 100948774286038799349235726) (lf 8855301948771138011194) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943791) (lf 1044943972181205062) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570207763) (lf 3285391) (lf 846774590507466800) (lf 5570207763)) (node (lf 16443187349) (lf 963853888912982040) (lf 16443187349) (lf 16443187349)) (node (lf 6241820693) (lf 8043744299713359953998) (lf 6241820693) (lf 6241820693)) (node (lf 8121147447) (lf 6936741458422261956616) (lf 8121147447) (lf 8121147447))) (node (node (lf 828750302635278472) (lf 5100822568) (lf 8707746006181656166450) (lf 828750302635278472)) (node (lf 1423205656064114716) (lf 8043708243428550230044) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 990912328639266970) (lf 860288693293219852) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 141304224653501) (lf 8117504215927661133832) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 855771900466610318) (lf 8855121781696298680336) (lf 8707755023276515573828) (lf 855771900466610318)) (node (lf 963883583311200390) (lf 1117010363385823272) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638257831) (lf 108858027065392) (lf 15638257831) (lf 15638257831)) (node (lf 3440913) (lf 8117477196528920117260) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597579) (lf 3359007) (lf 7231889370199221420052) (lf 1597579)) (node (lf 1368103) (lf 981863889644093456) (lf 9003074065242245660740) (lf 1368103)) (node (lf 860241) (lf 8043645202929371578414) (lf 860241) (lf 860241)) (node (lf 16644964585) (lf 1062954527366152242) (lf 16644964585) (lf 16644964585))) (node (node (lf 10537279629) (lf 3260747) (lf 9003056024455457079316) (lf 10537279629)) (node (lf 1071961176664260774) (lf 7084252369413516525592) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5436465169) (lf 8043708263219759530048) (lf 5436465169) (lf 5436465169)) (node (lf 132507057856721) (lf 1098999263142862940) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10182981046450943836164) (lf 3416479) (lf 945859281344233520) (lf 10182981046450943836164)) (node (lf 9076653869361651826838) (lf 9298275989428408090648) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653364884) (lf 8855419057754612645974) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775554793) (lf 1098953083654111240) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51129237020685) (lf 981891933633462330) (lf 7674737348549831868472) (lf 51129237020685)) (node (lf 532543) (lf 1080959575597105192) (lf 532543) (lf 532543)) (node (lf 16980353243) (lf 860285395295158292) (lf 16980353243) (lf 16980353243)) (node (lf 2105595) (lf 8117234002149041668108) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13355786375) (lf 3260715) (lf 7231925398996240449556) (lf 13355786375)) (node (lf 126456052375686) (lf 819734302119346192) (lf 9003056054142271029322) (lf 126456052375686)) (node (lf 981897982089117834) (lf 9298113871936450363438) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941613) (lf 909832140706365500) (lf 1941613) (lf 1941613))) (node (node (lf 13892968591) (lf 3277139) (lf 7305757421183091310630) (lf 13892968591)) (node (lf 11216124826914795094032) (lf 1134990677302902808) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 102157552558725185994768402) (lf 9298239982621621616704) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880275) (lf 7748263089678137262088) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838921751) (lf 963877532305375248) (lf 1062958370958917680) (lf 5838921751)) (node (lf 12416639129) (lf 7822203199355556839452) (lf 12416639129) (lf 12416639129)) (node (lf 712789) (lf 74773166424072) (lf 712789) (lf 712789)) (node (lf 16980599019) (lf 8560117987306438590472) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914654638221) (lf 1080977173353726030) (lf 9003074058645175894072) (lf 103914654638221)) (node (lf 1153027620231151800) (lf 1080966172666970152) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17181671584) (lf 860285396503117862) (lf 17181671584) (lf 17181671584)) (node (lf 8658034753) (lf 6936804511016068513804) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 83572548509830) (lf 3277113) (lf 7748479269057321205780) (lf 83572548509830)) (node (lf 10994736881380318601250) (lf 927820693310636048) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 51132727140365) (lf 981884780365316150) (lf 51132727140365) (lf 51132727140365)) (node (lf 138554573168874) (lf 945863680263340100) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 88520417976457) (lf 3318163) (lf 1098971775351783466) (lf 88520417976457)) (node (lf 12416606357) (lf 9150422813661565763608) (lf 12416606357) (lf 12416606357)) (node (lf 6241820755) (lf 1135024762163740748) (lf 6241820755) (lf 6241820755)) (node (lf 136905641320661) (lf 9002677715489687502856) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3825475609) (lf 878304192388087836) (lf 1099005860212703280) (lf 3825475609)) (node (lf 7010609527555859234970) (lf 8043645193033766928412) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 104576584825608357357961242) (lf 1044909887320743944) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419804) (lf 8117450172732132589576) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 778255) (lf 1135043458626453624) (lf 8707773033276978577468) (lf 778255)) (node (lf 14228693186) (lf 136347495530536) (lf 14228693186) (lf 14228693186)) (node (lf 7852597349) (lf 945860936517435434) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 7674728317161321299980) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13624369291) (lf 3522881) (lf 8117477200926966628372) (lf 13624369291)) (node (lf 1548429) (lf 9150539902853831098384) (lf 1548429) (lf 1548429)) (node (lf 131405666967755) (lf 1080966172667117626) (lf 131405666967755) (lf 131405666967755)) (node (lf 8855513644349823500462) (lf 945866978798223434) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013707411) (lf 3482023) (lf 1044932977064558640) (lf 12013707411)) (node (lf 2007189) (lf 1134990677303197720) (lf 2007189) (lf 2007189)) (node (lf 64327672045637) (lf 8855419053356566134862) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130791) (lf 7674611221371986198536) (lf 16712130791) (lf 16712130791))) (node (node (lf 6107144219) (lf 136352529055784) (lf 8560199075189475590194) (lf 6107144219)) (node (lf 1548475) (lf 8855392004271011168284) (lf 1548475) (lf 1548475)) (node (lf 1810525) (lf 891789698409218060) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131228) (lf 8117513223126915891208) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 2214797329) (lf 6420169578360718196752) (lf 8117477227315245695044) (lf 2214797329)) (node (lf 5436399685) (lf 1135026961187029032) (lf 5436399685) (lf 5436399685)) (node (lf 16577781927) (lf 114355585286192) (lf 16577781927) (lf 16577781927)) (node (lf 3178773) (lf 8117504218126684389388) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1409359877) (lf 3490079) (lf 7748398204264028389396) (lf 1409359877)) (node (lf 56628540203047) (lf 6862972500923845558288) (lf 8117504250012521594950) (lf 56628540203047)) (node (lf 1663051) (lf 927837185985052718) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 891817741928415288) (lf 7315742763) (lf 7315742763))) (node (node (lf 3154255887) (lf 3391821) (lf 846767993437683750) (lf 3154255887)) (node (lf 35737416622121) (lf 9297861658262689251352) (lf 35737416622121) (lf 35737416622121)) (node (lf 62127843418129) (lf 7896161332227578953792) (lf 62127843418129) (lf 62127843418129)) (node (lf 1153054011731837160) (lf 1099008064269221996) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 117108257235091) (lf 3359103) (lf 1098981670956531760) (lf 117108257235091)) (node (lf 35737953558553) (lf 864776894657396764) (lf 35737953558553) (lf 35737953558553)) (node (lf 5839151175) (lf 9298239994716249522262) (lf 5839151175) (lf 5839151175)) (node (lf 141303956185273) (lf 7674647250169005228040) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85837127663781805736280084) (lf 954870336271843392) (lf 8560199078488010473528) (lf 85837127663781805736280084)) (node (lf 1581247) (lf 864791188308672552) (lf 1581247) (lf 1581247)) (node (lf 16980353237) (lf 882786897200971796) (lf 16980353237) (lf 16980353237)) (node (lf 2056439) (lf 7231871351402665394188) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355901063) (lf 3457327) (lf 7748434233061047418900) (lf 13355901063)) (node (lf 57727649128487) (lf 837748700628860944) (lf 8707854110164899299410) (lf 57727649128487)) (node (lf 59928820162635) (lf 9298276001523035996206) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129722662989) (lf 990895278490615868) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 44531361882121) (lf 3293529) (lf 8560172046994641551398) (lf 44531361882121)) (node (lf 11289920815357025861650) (lf 8855220865286147522584) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 120410953392339) (lf 981897974504865868) (lf 120410953392339) (lf 120410953392339)) (node (lf 16309182643) (lf 9002641686692668473352) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429659287) (lf 878297595049787416) (lf 1062960569982206000) (lf 14429659287)) (node (lf 16711688377) (lf 7084369465202851627036) (lf 16711688377) (lf 16711688377)) (node (lf 712729) (lf 846751500964691976) (lf 712729) (lf 712729)) (node (lf 16846315707) (lf 7305757404690416893960) (lf 16846315707) (lf 16846315707))) (node (node (lf 6936696433977169445004) (lf 1080980466318344227) (lf 7748515319844572790844) (lf 6936696433977169445004)) (node (lf 1597507) (lf 927847081589604392) (lf 1597507) (lf 1597507)) (node (lf 942181) (lf 882796792805621798) (lf 942181) (lf 942181)) (node (lf 2105597) (lf 8117396131735627300876) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1138699) (lf 3440955) (lf 7305793440084505690132) (lf 1138699)) (node (lf 11745452171) (lf 1080943082922934288) (lf 11745452171) (lf 11745452171)) (node (lf 59928551661581) (lf 8855392018564662329398) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211023) (lf 1062957277017636932) (lf 7584211023) (lf 7584211023))) (node (node (lf 720655664502898824) (lf 3309923) (lf 7453367404769078444074) (lf 720655664502898824)) (node (lf 1466517) (lf 7822284261949826400280) (lf 1466517) (lf 1466517)) (node (lf 51132995625029) (lf 1117024657037197388) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662549) (lf 7231871349203642138632) (lf 16443662549) (lf 16443662549))) (node (node (lf 101715094462601) (lf 954870333855924252) (lf 7305757427780161077298) (lf 101715094462601)) (node (lf 9224227823600260169882) (lf 927827290380402716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733439131) (lf 1098953083654496264) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067245805) (lf 7453376393276635529224) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319055) (lf 6715299469142098378768) (lf 8560280145480326545468) (lf 1319055)) (node (lf 5839118407) (lf 1080977167783411752) (lf 5839118407) (lf 5839118407)) (node (lf 7852564549) (lf 1098971775352168490) (lf 7852564549) (lf 7852564549)) (node (lf 3178761) (lf 8707745985290935238668) (lf 3178761) (lf 3178761)))) (node (node (node (lf 15944059559947) (lf 3260741) (lf 7748569341049868779540) (lf 15944059559947)) (node (lf 1433647) (lf 9150548910053085855760) (lf 1433647) (lf 1433647)) (node (lf 131405532717255) (lf 8855392020763685584954) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722499121) (lf 1062960575552520266) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013756563) (lf 3228021) (lf 882806686598234160) (lf 12013756563)) (node (lf 31339772796951) (lf 9150512885654113337368) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510330785989) (lf 9298239990318203011150) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880247) (lf 8707628889501600137224) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550643867) (lf 954870335063883822) (lf 8117414170323392626744) (lf 12550643867)) (node (lf 16980091067) (lf 9150548916650155622428) (lf 16980091067) (lf 16980091067)) (node (lf 68725718605901) (lf 945860934504169484) (lf 68725718605901) (lf 68725718605901)) (node (lf 9335178535360133824700) (lf 8707854069482969071624) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10805813393) (lf 7822122127965194256400) (lf 8560226106682844512324) (lf 10805813393)) (node (lf 663623) (lf 6863008546213539004462) (lf 663623) (lf 663623)) (node (lf 66528037642343) (lf 120952655151152) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326229) (lf 8560280119092047478796) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 90119) (lf 3490073) (lf 6567788569145960087572) (lf 90119)) (node (lf 1319065) (lf 819734300642836496) (lf 8707809066472044118084) (lf 1319065)) (node (lf 7047012361) (lf 7822257252446690033710) (lf 7047012361) (lf 7047012361)) (node (lf 8121032745) (lf 134148203995184) (lf 8121032745) (lf 8121032745))) (node (node (lf 9887797105876965343236) (lf 3227975) (lf 8560235087493820203028) (lf 9887797105876965343236)) (node (lf 25841409253391) (lf 9150666003643397701648) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071971074416623758) (lf 927847081589702720) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 111225898279995991998988336) (lf 1044949469739343952) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 15944596496403) (lf 3424633) (lf 990893079265738800) (lf 15944596496403)) (node (lf 101717107859607) (lf 9150539907251877609496) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319253) (lf 9298122900026426048596) (lf 134704470319253) (lf 134704470319253)) (node (lf 2039929) (lf 882780298319101960) (lf 2039929) (lf 2039929))) (node (node (lf 14698111115) (lf 878307492667850806) (lf 7453367412465659838520) (lf 14698111115)) (node (lf 12953559197) (lf 837765192095219752) (lf 12953559197) (lf 12953559197)) (node (lf 68725718556701) (lf 1062926485121916940) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007727) (lf 6272559594774731063308) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1105927) (lf 3326247) (lf 882786895388868628) (lf 1105927)) (node (lf 100617059360903) (lf 7895990169053459496976) (lf 8560226109981379395658) (lf 100617059360903)) (node (lf 99740291233316286277107722) (lf 1135002771931103278) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906726059) (lf 1044940129259290680) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956871) (lf 3408207) (lf 7231925408891845099558) (lf 9731956871)) (node (lf 62125695688721) (lf 83567984312344) (lf 62125695688721) (lf 62125695688721)) (node (lf 16174948497) (lf 8855401031261475225664) (lf 16174948497) (lf 16174948497)) (node (lf 7852679251) (lf 6567671468958578475016) (lf 7852679251) (lf 7852679251))) (node (node (lf 117108525703317) (lf 878285499884830736) (lf 990899676335603760) (lf 117108525703317)) (node (lf 35737953443865) (lf 981870486713860124) (lf 35737953443865) (lf 35737953443865)) (node (lf 135804116164759) (lf 105014501302310) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153058410315186360) (lf 9002812823478508863496) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 103914386186389) (lf 1135014321366990912) (lf 9002947957855609290808) (lf 103914386186389)) (node (lf 35738222010417) (lf 1080963973643681832) (lf 35738222010417) (lf 35738222010417)) (node (lf 778331) (lf 990873288258060308) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 936825693676109836) (lf 1958079) (lf 1958079)))) (node (node (node (lf 22541666230281) (lf 3195187) (lf 7305739396888977145876) (lf 22541666230281)) (node (lf 57728186064937) (lf 7600923328666862616592) (lf 9003056064037875679324) (lf 57728186064937)) (node (lf 59929625469003) (lf 864791189114060854) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429788193594314408012) (lf 891820491177246788) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 82209907429028706310520840) (lf 3473755) (lf 9003056034351061729318) (lf 82209907429028706310520840)) (node (lf 16308986035) (lf 7822239225953552613400) (lf 16308986035) (lf 16308986035)) (node (lf 120410953375891) (lf 981901273039798348) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727329300565) (lf 7231790284410349322248) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14429905047) (lf 927848735823216664) (lf 1044950569250865200) (lf 14429905047)) (node (lf 33539064487979) (lf 837755297698627612) (lf 33539064487979) (lf 33539064487979)) (node (lf 991257) (lf 891817738707189768) (lf 991257) (lf 991257)) (node (lf 2072701) (lf 8560136001704948105224) (lf 2072701) (lf 2072701))) (node (node (lf 8117414157133615890572) (lf 981902379597906006) (lf 7453376421863937851452) (lf 8117414157133615890572)) (node (lf 1614019) (lf 1116998268757737512) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 105014769352746) (lf 1990887) (lf 1990887)) (node (lf 2105585) (lf 7305757406889440149516) (lf 2105585) (lf 2105585)))) (node (node (node (lf 9597722763) (lf 3326269) (lf 8560172037099036901396) (lf 9597722763)) (node (lf 1053944579064422538) (lf 8043708236831480463376) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 100344827939109294114897932) (lf 7600923351756606799930) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175194319) (lf 936857580520210502) (lf 16175194319) (lf 16175194319))) (node (node (lf 936836693155217544) (lf 3260781) (lf 8560199070791429079082) (lf 936836693155217544)) (node (lf 16443220153) (lf 9298023787849274884120) (lf 16443220153) (lf 16443220153)) (node (lf 64327135158293) (lf 8855392031758801862734) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982863572) (lf 765686706665242632) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 720660063086346376) (lf 107214597963816) (lf 7748515314347014651954) (lf 720660063086346376)) (node (lf 68723839311901) (lf 1116978477548535836) (lf 68723839311901) (lf 68723839311901)) (node (lf 120410684874907) (lf 105012756086796) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719085) (lf 8560199052099731406856) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1237135) (lf 7822104113566684741648) (lf 7674737355146901635140) (lf 1237135)) (node (lf 127008023109831) (lf 1135023662652096552) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040927463) (lf 107764957872176) (lf 16040927463) (lf 16040927463)) (node (lf 3326221) (lf 8707754992490189996044) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 9002758786880050085908) (lf 1204359)) (node (lf 319523) (lf 927820693310341136) (lf 9003002007648207601732) (lf 319523)) (node (lf 860229) (lf 7600923345159537033262) (lf 860229) (lf 860229)) (node (lf 136355549880550) (lf 882803389875388466) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 86321394720907) (lf 3162443) (lf 8707854076080038838292) (lf 86321394720907)) (node (lf 96218744414351) (lf 6420169582758764707864) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434573) (lf 1080969471202000960) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192107217) (lf 1062964968028889170) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 83418980732527781374738436) (lf 3219847) (lf 882808885621522480) (lf 83418980732527781374738436)) (node (lf 7010591510958326464662) (lf 9298122867041077215256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 9150666041026793046100) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131065) (lf 990866690986606600) (lf 8121131065) (lf 8121131065))) (node (node (lf 15944730714125) (lf 878307492936286266) (lf 8560172056890246201400) (lf 15944730714125)) (node (lf 2072765) (lf 954858784151683112) (lf 2072765) (lf 2072765)) (node (lf 12839492372788973043740) (lf 860280997248581652) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 909407) (lf 7231790286609372577804) (lf 909407) (lf 909407)))) (node (node (node (lf 9597689991) (lf 3162411) (lf 1044916484390125588) (lf 9597689991)) (node (lf 100067236438150) (lf 9297942718657935556624) (lf 8560280153176907939914) (lf 100067236438150)) (node (lf 129206509461643) (lf 8043735274921919152174) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250155) (lf 1098979471933562936) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892706443) (lf 3162451) (lf 8560118003799113007142) (lf 13892706443)) (node (lf 62126769446929) (lf 981868287690604568) (lf 62126769446929) (lf 62126769446929)) (node (lf 63228026200147) (lf 9150566950839874437184) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846332147) (lf 7305541231908302716936) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237015) (lf 878307490117713936) (lf 936857579513495600) (lf 1237015)) (node (lf 11511056563710617518104) (lf 6862972507520915324956) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 135254360342678) (lf 860278797419986952) (lf 135254360342678) (lf 135254360342678)) (node (lf 8389615675) (lf 7453313342881852227592) (lf 8389615675) (lf 8389615675))) (node (node (lf 88521223348365) (lf 138551552344140) (lf 9003002001051137835064) (lf 88521223348365)) (node (lf 96718788228421268288176160) (lf 102259682132008) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 14832771233) (lf 1062930883168428052) (lf 14832771233) (lf 14832771233)) (node (lf 8658067569) (lf 1062926485121531916) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 79790579942186610048679940) (lf 3359031) (lf 8560117993903508357140) (lf 79790579942186610048679940)) (node (lf 89464347826477860678582280) (lf 8855301925681393827856) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59928820162629) (lf 9298023804341949300790) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175177963) (lf 936856487451033668) (lf 16175177963) (lf 16175177963))) (node (node (lf 79724190736521) (lf 3244381) (lf 909820588183650346) (lf 79724190736521)) (node (lf 1089973376620322962) (lf 7084387477402337886232) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8929206032956583854226) (lf 981902372551442508) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13724936101522781798484) (lf 8117233999950018412552) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 31337759285257) (lf 1080971123154092056) (lf 1062970465587003440) (lf 31337759285257)) (node (lf 94905178124558541550600218) (lf 864776895462899740) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 50033349713947) (lf 945830694914506760) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727329366077) (lf 7453367386077380771848) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 221199) (lf 1080983770423492698) (lf 7748542341442337062972) (lf 221199)) (node (lf 1613893) (lf 117653516156968) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 882810541734133802) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 8707709956493916209164) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11476787339) (lf 3440961) (lf 8707754996888236507156) (lf 11476787339)) (node (lf 12684976269) (lf 7896161305839299887120) (lf 12684976269) (lf 12684976269)) (node (lf 100949364644900102929465358) (lf 9150449853951027707962) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 1062958370959122502) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570453523) (lf 3375473) (lf 882803388063301680) (lf 5570453523)) (node (lf 1548437) (lf 981868287690899480) (lf 1548437) (lf 1548437)) (node (lf 7852433477) (lf 8855401038958056620110) (lf 7852433477) (lf 7852433477)) (node (lf 7986798647) (lf 7231889363602151653384) (lf 7986798647) (lf 7986798647))) (node (node (lf 828750302635262088) (lf 116561319460904) (lf 9002893911361545863218) (lf 828750302635262088)) (node (lf 1423205656265465884) (lf 9150512887853136592924) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1126020867820241050) (lf 860290892316508172) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 139104664527069) (lf 8560226073697495678984) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 2214830105) (lf 9150269686876188377104) (lf 9002902928456405270596) (lf 2214830105)) (node (lf 1035941177349128326) (lf 1135024762163740712) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911047) (lf 111063492804656) (lf 16040911047) (lf 16040911047)) (node (lf 3457297) (lf 8560199054298754662412) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597587) (lf 3408159) (lf 7305676346494193844244) (lf 1597587)) (node (lf 30239724216359) (lf 1080943082922639376) (lf 8117477228414757322822) (lf 30239724216359)) (node (lf 663561) (lf 8855301942174068244526) (lf 663561) (lf 663561)) (node (lf 1925227) (lf 860290895269298232) (lf 1925227) (lf 1925227))) (node (node (lf 85771571798154) (lf 3293515) (lf 765703199339659302) (lf 85771571798154)) (node (lf 1071961176664260750) (lf 702645109854011416) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843434513) (lf 8855365002464456196160) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419347153) (lf 1062977068226936936) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10182981046451145187332) (lf 3473789) (lf 990895278289027120) (lf 10182981046451145187332)) (node (lf 9076653868811560468630) (lf 783712100156768284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098995421161226388) (lf 9150566962934502342742) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775456441) (lf 6936777487219280986120) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51131384569877) (lf 1116999922454822970) (lf 8560181064089500958776) (lf 51131384569877)) (node (lf 516155) (lf 1116988373152940072) (lf 516155) (lf 516155)) (node (lf 14832853149) (lf 860288693830090772) (lf 14832853149) (lf 14832853149)) (node (lf 2105591) (lf 8707529812508821061644) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11208351879) (lf 3309867) (lf 7305712375291212873748) (lf 11208351879)) (node (lf 1035927981531652230) (lf 7822239221555506102288) (lf 9003074068540780544074) (lf 1035927981531652230)) (node (lf 1053955576127045770) (lf 8855401021365870575662) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727060930667) (lf 936853738470637628) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7600842263877932630150) (lf 3342675) (lf 8560136018197622521894) (lf 7600842263877932630150)) (node (lf 1466419) (lf 7084333434206809341976) (lf 1466419) (lf 1466419)) (node (lf 102158438002440724053245970) (lf 9298276011418640646208) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880243) (lf 8117197971152999383048) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268893331) (lf 981891930814890000) (lf 936859778536783920) (lf 10268893331)) (node (lf 16711622839) (lf 8855220867485170778140) (lf 16711622839) (lf 16711622839)) (node (lf 8120885333) (lf 860285394489851912) (lf 8120885333) (lf 8120885333)) (node (lf 16980599003) (lf 8707691939896383438856) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506840682637) (lf 1135020368882270286) (lf 7305793462074738245692) (lf 121506840682637)) (node (lf 9445602264933595545760) (lf 1116994970222805032) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 140752254009504) (lf 860288695038050342) (lf 140752254009504) (lf 140752254009504)) (node (lf 8657969217) (lf 7231952416195958210572) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9664798854) (lf 3326265) (lf 8117414150532183326740) (lf 9664798854)) (node (lf 10994736874783047434250) (lf 954842291477512208) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 59928820162573) (lf 1080963973643862070) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 990899676537126980) (lf 1957999) (lf 1957999))) (node (node (lf 114908697043081) (lf 3514795) (lf 7231925411090868355114) (lf 114908697043081)) (node (lf 1548467) (lf 9297996766251510611992) (lf 1548467) (lf 1548467)) (node (lf 5704933445) (lf 1080983764853276748) (lf 5704933445) (lf 5704933445)) (node (lf 16712114419) (lf 747672308155727880) (lf 16712114419) (lf 16712114419))) (node (node (lf 3825410057) (lf 878307490923020316) (lf 1099008059235991600) (lf 3825410057)) (node (lf 9224227824150620029098) (lf 8855301932278463594524) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825608357357895706) (lf 1062954524547579912) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419772) (lf 8560172030501967134728) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86441664369572614215221262) (lf 5756068777307456864272) (lf 8560226102284798001212) (lf 86441664369572614215221262)) (node (lf 1614018) (lf 138546787221544) (lf 1614018) (lf 1614018)) (node (lf 7047258181) (lf 1044940128319766570) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 7748515293456293724172) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13624500363) (lf 3547567) (lf 8560199058696801173524) (lf 13624500363)) (node (lf 1941693) (lf 9298113855443775946768) (lf 1941693) (lf 1941693)) (node (lf 114912858300559) (lf 1116994970222952506) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 990902975072010314) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 3506545) (lf 1062947375842476080) (lf 14161191059)) (node (lf 1098981675520901268) (lf 7822347312344609701912) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 51132995510293) (lf 9150566958536455831630) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130775) (lf 7748398197666958622728) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107389979) (lf 878307492130979886) (lf 7231970454783723536440) (lf 6107389979)) (node (lf 12685107357) (lf 9150539909450900865052) (lf 12685107357) (lf 12685107357)) (node (lf 51133398294605) (lf 909832137485139980) (lf 51133398294605) (lf 51133398294605)) (node (lf 9445872513900345131196) (lf 8707809033486695284744) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 4362346521) (lf 6862891436130552741904) (lf 8560199085085080240196) (lf 4362346521)) (node (lf 581701) (lf 1117024657037197352) (lf 581701) (lf 581701)) (node (lf 15503777959) (lf 115461539381296) (lf 15503777959) (lf 15503777959)) (node (lf 3227925) (lf 8707800028486463782924) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 4630585349) (lf 3522847) (lf 8117333085738890510356) (lf 4630585349)) (node (lf 56628540137479) (lf 7084333429808762830864) (lf 8560226107782356140102) (lf 56628540137479)) (node (lf 50033081294923) (lf 954858784151928878) (lf 50033081294923) (lf 50033081294923)) (node (lf 7181262891) (lf 909832140437930040) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301739535) (lf 3457357) (lf 882796790993518630) (lf 5301739535)) (node (lf 26941189333009) (lf 783709901133512728) (lf 26941189333009) (lf 26941189333009)) (node (lf 7583965201) (lf 8855392024062220468288) (lf 7583965201) (lf 7583965201)) (node (lf 1085498367919587536) (lf 1099008059235991647) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10537312403) (lf 3383707) (lf 891820483057057840) (lf 10537312403)) (node (lf 66524816023607) (lf 85767007567900) (lf 66524816023607) (lf 66524816023607)) (node (lf 5839151127) (lf 9298276023513268551766) (lf 5839151127) (lf 5839151127)) (node (lf 1153058410315284712) (lf 7748434226463977652232) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 85837127663781805736280076) (lf 963877535526600768) (lf 8707773031077955321912) (lf 85837127663781805736280076)) (node (lf 1564859) (lf 100060658843688) (lf 1564859) (lf 1564859)) (node (lf 14832803997) (lf 891794096455729172) (lf 14832803997) (lf 14832803997)) (node (lf 2056431) (lf 8560036924712169029644) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13356032135) (lf 3506479) (lf 8117369114535909539860) (lf 13356032135)) (node (lf 31338833174537) (lf 7822257235954015617040) (lf 9003002015344788996178) (lf 31338833174537)) (node (lf 44535388921869) (lf 7084387493895012302902) (lf 44535388921869) (lf 44535388921869)) (node (lf 68727060930637) (lf 1044940129527726140) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 44533509398541) (lf 3342681) (lf 8707745999584586399782) (lf 44533509398541)) (node (lf 12550856883) (lf 9297942723055982067736) (lf 12550856883) (lf 12550856883)) (node (lf 133605092925651) (lf 1080977167783411788) (lf 133605092925651) (lf 133605092925651)) (node (lf 9224480056519836713138) (lf 666607514862911496) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159251) (lf 878301993096364056) (lf 1098989367538040880) (lf 12282159251)) (node (lf 16711622809) (lf 819740899189112860) (lf 16711622809) (lf 16711622809)) (node (lf 8120885273) (lf 860290892048072712) (lf 8120885273) (lf 8120885273)) (node (lf 16846250203) (lf 7453331357280361742344) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117288054694580748428) (lf 1080980466318344259) (lf 8117450201319434911804) (lf 8117288054694580748428)) (node (lf 565315) (lf 954868679756480552) (lf 565315) (lf 565315)) (node (lf 942183) (lf 990883183862710310) (lf 942183) (lf 942183)) (node (lf 17249050817) (lf 8560117989505461846028) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1006739467) (lf 3506491) (lf 7453367392674450538516) (lf 1006739467)) (node (lf 15772016811) (lf 1116971880478769168) (lf 15772016811) (lf 15772016811)) (node (lf 59929625468941) (lf 9150539923744552026166) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584210991) (lf 1062957271447494724) (lf 7584210991) (lf 7584210991))) (node (node (lf 7674566190327676371080) (lf 3342691) (lf 7674728333653995716650) (lf 7674566190327676371080)) (node (lf 2007219) (lf 7896071238244798824472) (lf 2007219) (lf 2007219)) (node (lf 64327672045651) (lf 1135039055815114828) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028053) (lf 7305658325498614562824) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 88520954912905) (lf 963877533110681628) (lf 8560136024794692288562) (lf 88520954912905)) (node (lf 1548349) (lf 954848888547278876) (lf 1548349) (lf 1548349)) (node (lf 138003542139083) (lf 860268902083624972) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245789) (lf 7674737322161552801800) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1564833) (lf 6862873421732043227152) (lf 8707854098070271393852) (lf 1564833)) (node (lf 6912860231) (lf 1117005965339246632) (lf 6912860231) (lf 6912860231)) (node (lf 1892455) (lf 105015306240048) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 9002893890470824935436) (lf 3178765) (lf 3178765)))) (node (node (node (lf 42333143932939) (lf 3293509) (lf 8117504222524730900500) (lf 42333143932939)) (node (lf 26941189349415) (lf 9298122862643030704144) (lf 26941189349415) (lf 26941189349415)) (node (lf 113813078204559) (lf 9150539925943575281722) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129454063665) (lf 1062960569982378058) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161240211) (lf 3277173) (lf 891813885987192880) (lf 14161240211)) (node (lf 65424767508531) (lf 9298086838244058185752) (lf 65424767508531) (lf 65424767508531)) (node (lf 134705007206611) (lf 9298276019115222040654) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577781975) (lf 9002776794681489833992) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698127515) (lf 963877534318641198) (lf 8560136028093227171896) (lf 14698127515)) (node (lf 139100906021021) (lf 9298140883638609985564) (lf 139100906021021) (lf 139100906021021)) (node (lf 51133398229021) (lf 990868890211549196) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445872510601273245884) (lf 9003001974662858768392) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12953329821) (lf 7895909104260166680592) (lf 8707800059272789360708) (lf 12953329821)) (node (lf 7047094343) (lf 7084369475098456277038) (lf 7047094343) (lf 7047094343)) (node (lf 8121032807) (lf 127556167467056) (lf 8121032807) (lf 8121032807)) (node (lf 3375385) (lf 8707854071681992327180) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 155659) (lf 3375389) (lf 6789149498030877360148) (lf 155659)) (node (lf 12953329809) (lf 837748699420753936) (lf 9002956971651933814852) (lf 12953329809)) (node (lf 663621) (lf 8855274920576303972398) (lf 663621) (lf 663621)) (node (lf 108807751488355205487820840) (lf 860288695843356722) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9887797112474236461066) (lf 3260743) (lf 8707809040083765051412) (lf 9887797112474236461066)) (node (lf 91277957943850287122169894) (lf 9298239956233342550032) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071970524325265550) (lf 954868679756578880) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 111225898279995991730552880) (lf 1062963868517261392) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 46731190509587) (lf 3449251) (lf 1044936275599491120) (lf 46731190509587)) (node (lf 135802102669479) (lf 9298113859841822457880) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206597) (lf 8855419056655101018196) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147509) (lf 891787497708060680) (lf 8121147509) (lf 8121147509))) (node (node (lf 14698373275) (lf 954870335600754742) (lf 7674728341350577111096) (lf 14698373275)) (node (lf 16980123837) (lf 864786790262095912) (lf 16980123837) (lf 16980123837)) (node (lf 68725718491165) (lf 1098983321835044876) (lf 68725718491165) (lf 68725718491165)) (node (lf 1007711) (lf 666609713886167052) (lf 1007711) (lf 1007711)))) (node (node (node (lf 2617319431) (lf 3375401) (lf 891794094777827348) (lf 2617319431)) (node (lf 127005875364007) (lf 8043564121643404345360) (lf 8707800062571324244042) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 7822347324439237607470) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 1044936275599810616) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745239183) (lf 3457359) (lf 7231952430489609371686) (lf 11745239183)) (node (lf 35737416572945) (lf 927825091356852248) (lf 35737416572945) (lf 35737416572945)) (node (lf 131955422773392) (lf 9150548936441364922432) (lf 131955422773392) (lf 131955422773392)) (node (lf 7852679219) (lf 6789032397843495747592) (lf 7852679219) (lf 7852679219))) (node (node (lf 14295441557) (lf 878287698908119056) (lf 1044942872669356080) (lf 14295441557)) (node (lf 66524816023593) (lf 1080949679992406044) (lf 66524816023593) (lf 66524816023593)) (node (lf 135804116066455) (lf 860264503768612872) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410180968632) (lf 6936804508817045258248) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 121506572230805) (lf 116561319460940) (lf 9002956965054864048184) (lf 121506572230805)) (node (lf 96716463925156082222497824) (lf 1116992771199516712) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 778327) (lf 1044940126843371540) (lf 778327) (lf 778327)) (node (lf 1153058960071049406) (lf 945832893065068556) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 1677860873) (lf 3227955) (lf 7674674278363839266836) (lf 1677860873)) (node (lf 57727649128457) (lf 7822284257551779889168) (lf 9003074085033454960744) (lf 57727649128457)) (node (lf 51132458688525) (lf 7822284278442500816950) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788191944845590604) (lf 891820484734795844) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 82209907429036952849072140) (lf 3490139) (lf 828755793683021866) (lf 82209907429036952849072140)) (node (lf 16308920467) (lf 8855256894083166552088) (lf 16308920467) (lf 16308920467)) (node (lf 8929206034056162730178) (lf 1080980466318344268) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13724936103172250681444) (lf 7305577260705321746440) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 7896026202252887867526) (lf 954870333587488792) (lf 1062964968028782640) (lf 7896026202252887867526)) (node (lf 32439015923739) (lf 7822257242551085383708) (lf 32439015923739) (lf 32439015923739)) (node (lf 1549304248285167640) (lf 891787499385962504) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 68727732084845) (lf 8707709954294892953608) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270363) (lf 1080981571400237142) (lf 7674737350748855124028) (lf 270363)) (node (lf 1630403) (lf 1135012667535654952) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 860285396771553322) (lf 1892547) (lf 1892547)) (node (lf 17248952513) (lf 7453331359479384997900) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10403029131) (lf 3350935) (lf 8707745989688981749780) (lf 10403029131)) (node (lf 1548459) (lf 8855364976076177129488) (lf 1548459) (lf 1548459)) (node (lf 1695823) (lf 7822284280641524072506) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 990900776048754758) (lf 16175194287) (lf 16175194287))) (node (node (lf 1204243) (lf 3309933) (lf 8707854088174666743850) (lf 1204243)) (node (lf 1515669) (lf 927825091357147160) (lf 1515669) (lf 1515669)) (node (lf 6241820741) (lf 9150539936938691559502) (lf 6241820741) (lf 6241820741)) (node (lf 2023543) (lf 6567806576947399835656) (lf 2023543) (lf 2023543))) (node (node (lf 828750302635278484) (lf 107215269134376) (lf 8117450195821876772914) (lf 828750302635278484)) (node (lf 1423172670715281436) (lf 1134992876326453276) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 138003407855771) (lf 76972189679628) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224719069) (lf 8707773004689676255240) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1564823) (lf 7895891089861657165840) (lf 8117459212916736180292) (lf 1564823)) (node (lf 118211393151111) (lf 981902372551442472) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577798375) (lf 107758515421232) (lf 16577798375) (lf 16577798375)) (node (lf 3375377) (lf 7674755338759085572108) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597575) (lf 3490077) (lf 765693303735009300) (lf 1597575)) (node (lf 352291) (lf 954842291477217296) (lf 8707908145663846449220) (lf 352291)) (node (lf 565257) (lf 7822284274044454305838) (lf 565257) (lf 565257)) (node (lf 16108036326) (lf 936846585403932722) (lf 16108036326) (lf 16108036326))) (node (node (lf 9731940491) (lf 3195211) (lf 9003001981259928535060) (lf 9731940491)) (node (lf 131403384971431) (lf 6715317487938654404632) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523155985) (lf 1116998268757835840) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192074449) (lf 1044956066809110620) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10182981046451145187346) (lf 3375485) (lf 891816085010481200) (lf 10182981046451145187346)) (node (lf 9076653869361651925158) (lf 9150666008041444212760) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364932) (lf 9298239993616737894484) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121032761) (lf 1044909887320358920) (lf 8121032761) (lf 8121032761))) (node (node (lf 18143888187405) (lf 954870335869190202) (lf 8707746009480191049784) (lf 18143888187405)) (node (lf 16980091037) (lf 963865983540641832) (lf 16980091037) (lf 16980091037)) (node (lf 12839492372788570325020) (lf 105013292957716) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 909375) (lf 7453151215494289850380) (lf 909375) (lf 909375)))) (node (node (node (lf 10134560903) (lf 3195179) (lf 1062930883168043028) (lf 10134560903)) (node (lf 126456052433063) (lf 6863008529720864587792) (lf 8707854105766852788298) (lf 126456052433063)) (node (lf 129207314768011) (lf 8855392014166615818286) (lf 129207314768011) (lf 129207314768011)) (node (lf 15772246187) (lf 882810542942093372) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222791) (lf 3195219) (lf 9002839861568947552294) (lf 11745222791)) (node (lf 11215908654132681310224) (lf 1080947480969150488) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 50033483997203) (lf 9298140903429819285568) (lf 50033483997203) (lf 50033483997203)) (node (lf 16443662547) (lf 7453115184498247565320) (lf 16443662547) (lf 16443662547))) (node (node (lf 3691192343) (lf 927848735286345744) (lf 990900775847247920) (lf 3691192343)) (node (lf 11511308769138242404392) (lf 7084333436405832597532) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 135254360244374) (lf 860280996443275272) (lf 135254360244374) (lf 135254360244374)) (node (lf 8255135803) (lf 7674674271766769500168) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914654638229) (lf 954876383787122766) (lf 8707908139066776682552) (lf 103914654638229)) (node (lf 96718788228421268019740704) (lf 954865381221548072) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 17181671632) (lf 860280998456541222) (lf 17181671632) (lf 17181671632)) (node (lf 8658067521) (lf 1098955282677366796) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 84122371432583) (lf 3424567) (lf 7231970434992514236436) (lf 84122371432583)) (node (lf 10920940896786848227336) (lf 9150449830861283524624) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 44535388872717) (lf 954863182198439990) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484331) (lf 936856481008582724) (lf 16980484331) (lf 16980484331))) (node (node (lf 114908697059469) (lf 3277149) (lf 990885382684278826) (lf 114908697059469)) (node (lf 12685090995) (lf 837753098675372056) (lf 12685090995) (lf 12685090995)) (node (lf 8929206034056095482002) (lf 1080981565829988428) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250566740) (lf 8559955857719852957704) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1677893641) (lf 1116999920173121560) (lf 1098999263142838320) (lf 1677893641)) (node (lf 138001260109995) (lf 7600923335263932383260) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608357357961290) (lf 990866691188293640) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329235005) (lf 7674728314962298044424) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 778267) (lf 1135026965952036954) (lf 8117477222917199183932) (lf 778267)) (node (lf 5704884293) (lf 119852807847976) (lf 5704884293) (lf 5704884293)) (node (lf 133056612319426) (lf 882798991828877354) (lf 133056612319426) (lf 133056612319426)) (node (lf 3219847) (lf 7305793435686459179020) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13624270987) (lf 3473729) (lf 9002902902068126203924) (lf 13624270987)) (node (lf 15906349227) (lf 8043735258429244735504) (lf 15906349227) (lf 15906349227)) (node (lf 100949364644900102929432590) (lf 9298023806540972556346) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911023) (lf 1098987168514957382) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 3408241) (lf 909824986230177840) (lf 10134659219)) (node (lf 2007229) (lf 1080947480969445400) (lf 2007229) (lf 2007229)) (node (lf 5704818709) (lf 9150548944137946316878) (lf 5704818709) (lf 5704818709)) (node (lf 7986667575) (lf 7305676339897124077576) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 117660831105064) (lf 8707755013380910923826) (lf 1269787)) (node (lf 12953559227) (lf 7896161312436369653788) (lf 12953559227) (lf 12953559227)) (node (lf 1126020867820175514) (lf 882810539720867852) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 139104664395965) (lf 8707800026287440527368) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2214830097) (lf 9297843639466133225488) (lf 7674755369545411149892) (lf 2214830097)) (node (lf 1035945575395639430) (lf 1080983764853276712) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 111057050353712) (lf 16040911015) (lf 16040911015)) (node (lf 3490065) (lf 8707773006888699510796) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 106662426919046) (lf 3440927) (lf 7453250299084138692628) (lf 106662426919046)) (node (lf 56628540153895) (lf 1116971880478474256) (lf 8560199086184591867974) (lf 56628540153895)) (node (lf 7047094281) (lf 9150449847353957941294) (lf 7047094281) (lf 7047094281)) (node (lf 7449976939) (lf 882810542673657912) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 3342667) (lf 801731996492890150) (lf 1171471)) (node (lf 1071961176664227982) (lf 7822122132363240767512) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965261) (lf 9150512907644345892928) (lf 7583965261) (lf 7583965261)) (node (lf 141303419314385) (lf 1062977062656868447) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 86321931657363) (lf 3506557) (lf 1044938474622779440) (lf 86321931657363)) (node (lf 1515577) (lf 819740897712603164) (lf 1515577) (lf 1515577)) (node (lf 1098999269653250196) (lf 9298140915524447191126) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141303956283625) (lf 7231925392399170682888) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51131384569869) (lf 107215269232704) (lf 7674755362948341383224) (lf 51131384569869)) (node (lf 516151) (lf 1135002771930857512) (lf 516151) (lf 516151)) (node (lf 139103053766869) (lf 860290892853379092) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105583) (lf 9002677717688710758412) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13355835527) (lf 3326251) (lf 7453286327881157722132) (lf 13355835527)) (node (lf 31339370061863) (lf 9150404794865009737744) (lf 8707854109065387671632) (lf 31339370061863)) (node (lf 1053962173196812426) (lf 9150666020136072118318) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722712141) (lf 936852082962071612) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1187857) (lf 3490135) (lf 7453367402570055188518) (lf 1187857)) (node (lf 63225878470707) (lf 783709903146827800) (lf 63225878470707) (lf 63225878470707)) (node (lf 102158438020455122562727954) (lf 954876376337989708) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315731) (lf 8559919828922833928200) (lf 16846315731) (lf 16846315731))) (node (node (lf 10268893319) (lf 1080971122617221136) (lf 990902974870536240) (lf 10268893319)) (node (lf 136901614297241) (lf 9150368772665060474908) (lf 136901614297241) (lf 136901614297241)) (node (lf 5839167513) (lf 860288693024784392) (lf 5839167513) (lf 5839167513)) (node (lf 16980598971) (lf 9002839845076273135624) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572181645) (lf 963886881576763476) (lf 7453367414664683094076) (lf 121506572181645)) (node (lf 1153027620231151776) (lf 1135009369000722472) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 17181573280) (lf 860290894061338662) (lf 17181573280) (lf 17181573280)) (node (lf 17249050873) (lf 7453313345080875483148) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10201669766) (lf 3359035) (lf 8560136008302017871892) (lf 10201669766)) (node (lf 10994736881380117200906) (lf 963849490866470928) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59929625468997) (lf 1116992771199696950) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584211051) (lf 1044942878508122180) (lf 7584211051) (lf 7584211051))) (node (node (lf 114909770817677) (lf 3162467) (lf 7231970447087142141994) (lf 114909770817677)) (node (lf 12685041813) (lf 864774696439644184) (lf 12685041813) (lf 12685041813)) (node (lf 7852433491) (lf 1117012562409111628) (lf 7852433491) (lf 7852433491)) (node (lf 139104664576213) (lf 6789149491433807593480) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84626873552489231146975240) (lf 107212853313564) (lf 7231952437086679138354) (lf 84626873552489231146975240)) (node (lf 9224227824150620029082) (lf 9150449837458353291292) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733439179) (lf 1062924286098661384) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658288700) (lf 8707745983091911983112) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319067) (lf 684626310882066448) (lf 8560235109484052758588) (lf 1319067)) (node (lf 14228693186) (lf 954876376337989672) (lf 14228693186) (lf 14228693186)) (node (lf 7852630117) (lf 1062954526829281322) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 8117450174931155845132) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7453250302387237781643) (lf 3178821) (lf 8707773011286746021908) (lf 7453250302387237781643)) (node (lf 1941645) (lf 8043744265628499492880) (lf 1941645) (lf 1941645)) (node (lf 131405666967751) (lf 1135009369000869946) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129722695761) (lf 1044946177043005514) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013723795) (lf 3539313) (lf 1098976173398310960) (lf 12013723795)) (node (lf 1499191) (lf 8043708241229526974488) (lf 1499191) (lf 1499191)) (node (lf 64327672045589) (lf 9298140911126400680014) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 8117333079141820743688) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361555) (lf 95662612267043) (lf 7305757431078695960632) (lf 10537361555)) (node (lf 16980091067) (lf 9298113862040845713436) (lf 16980091067) (lf 16980091067)) (node (lf 68725718605909) (lf 909804096918732812) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345000124) (lf 9002956938666584981512) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 4362346513) (lf 7084252365015470014480) (lf 8707773037675025088580) (lf 4362346513)) (node (lf 7047012421) (lf 1135039055815114792) (lf 7047012421) (lf 7047012421)) (node (lf 9076870068535266164902) (lf 115455096930352) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277077) (lf 8707809035685718540300) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1409392645) (lf 3211559) (lf 8560054943508725055508) (lf 1409392645)) (node (lf 88859811120685952419553314) (lf 783705505100316688) (lf 8707800060372300988486) (lf 88859811120685952419553314)) (node (lf 99740291233317385855918146) (lf 963865983540887598) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040960235) (lf 936853738202202168) (lf 16040960235) (lf 16040960235))) (node (node (lf 3154239495) (lf 3490125) (lf 909818389160394790) (lf 3154239495)) (node (lf 62125695688745) (lf 819738698689347608) (lf 62125695688745) (lf 62125695688745)) (node (lf 16174948559) (lf 9150539929242110165056) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011731837136) (lf 5460866824533992112136) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 117108525670547) (lf 3408255) (lf 909834881834975280) (lf 117108525670547)) (node (lf 31339772715033) (lf 927827290380107804) (lf 31339772715033) (lf 31339772715033)) (node (lf 103367511432038389123694614) (lf 9150666044325327929434) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445854497302812360888) (lf 8117369107938839773192) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85837127663780156267462668) (lf 981891934036115520) (lf 8117504242315940200504) (lf 85837127663780156267462668)) (node (lf 1564855) (lf 927841584031383592) (lf 1564855) (lf 1564855)) (node (lf 16980353181) (lf 909808494965243924) (lf 16980353181) (lf 16980353181)) (node (lf 2056383) (lf 828739301008605196) (lf 2056383) (lf 2056383)))) (node (node (node (lf 7305658333200028598407) (lf 3211569) (lf 8560090972305744085012) (lf 7305658333200028598407)) (node (lf 57728185999399) (lf 8855274904083629555728) (lf 9003056058540317540434) (lf 57728185999399)) (node (lf 51132458688581) (lf 837769591349788726) (lf 51132458688581) (lf 51132458688581)) (node (lf 68726792429645) (lf 1044938474623066172) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 44533509398537) (lf 3359067) (lf 9002893904764476096550) (lf 44533509398537)) (node (lf 12282388627) (lf 6863008534118911098904) (lf 12282388627) (lf 12282388627)) (node (lf 118211795902611) (lf 1117005965339246668) (lf 118211795902611) (lf 118211795902611)) (node (lf 2007157) (lf 6567707497755597504520) (lf 2007157) (lf 2007157))) (node (node (lf 14429642899) (lf 878304192119652376) (lf 1044949469739221040) (lf 14429642899)) (node (lf 136902151184537) (lf 7822239228152575868956) (lf 136902151184537) (lf 136902151184537)) (node (lf 991317) (lf 846751503112175624) (lf 991317) (lf 991317)) (node (lf 16846250171) (lf 7674692286165279014920) (lf 16846250171) (lf 16846250171))) (node (node (lf 8117414157133615939732) (lf 1080980471888609364) (lf 8560172059089269456956) (lf 8117414157133615939732)) (node (lf 581699) (lf 963875879145439272) (lf 581699) (lf 581699)) (node (lf 942187) (lf 1062954526560845862) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 8707691942095406694412) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2885787659) (lf 3178813) (lf 7674728321559367811092) (lf 2885787659)) (node (lf 12550758539) (lf 1134986279256686608) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947140) (lf 9150548930943806783542) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449731119) (lf 1098986074036666436) (lf 7449731119) (lf 7449731119))) (node (node (lf 936828446616682632) (lf 3211625) (lf 8560172049193664806954) (lf 936828446616682632)) (node (lf 16443138197) (lf 8043645190834743672856) (lf 16443138197) (lf 16443138197)) (node (lf 51132995624981) (lf 1135043453861691468) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980582645) (lf 7674593206973476683784) (lf 16980582645) (lf 16980582645))) (node (node (lf 101715094446217) (lf 981891931620196380) (lf 7305793456577180106802) (lf 101715094446217)) (node (lf 35738222026781) (lf 963856087936237596) (lf 35738222026781) (lf 35738222026781)) (node (lf 121510733373595) (lf 860278797688422412) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067180253) (lf 8560181037701221892104) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1269911) (lf 7084234350616960499728) (lf 8707908141265799938108) (lf 1269911)) (node (lf 5302181895) (lf 981901273039798312) (lf 5302181895) (lf 5302181895)) (node (lf 7047274535) (lf 105015708942384) (lf 7047274535) (lf 7047274535)) (node (lf 3244301) (lf 7453376395475658784780) (lf 3244301) (lf 3244301)))) (node (node (node (lf 15944059559941) (lf 3342661) (lf 8560226080294565445652) (lf 15944059559941)) (node (lf 26941189349391) (lf 8855419019271705673744) (lf 26941189349391) (lf 26941189349391)) (node (lf 1071971074416656582) (lf 9298113878533520130106) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 111225898279995991999184976) (lf 1098989367538212938) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14161436819) (lf 3309941) (lf 909828284765110320) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 7896161310237346398232) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330785941) (lf 8043744303011894837332) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781943) (lf 801715503818473480) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 981891932828155950) (lf 8707709980683172020280) (lf 12550627475)) (node (lf 1581245) (lf 9298239962830412316700) (lf 1581245) (lf 1581245)) (node (lf 68725718605853) (lf 1044940126306500620) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056891) (lf 8707908112678497615880) (lf 1056891) (lf 1056891))) (node (node (lf 1319069) (lf 8855139796094808195088) (lf 9002947964452679057476) (lf 1319069)) (node (lf 5436399625) (lf 7822239238048180518958) (lf 5436399625) (lf 5436399625)) (node (lf 8121098345) (lf 127550328922160) (lf 8121098345) (lf 8121098345)) (node (lf 3408153) (lf 8707908114877520871436) (lf 3408153) (lf 3408153)))))))
set_option maxRecDepth 524288 in
private def p38093 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e2e05780ab002d4e261cf86f702720c429c3c59b0b654e1626b84f109da4182265c3cb09954e0e27884ed20114e060f8835f26ff05c40cd537d89ca48029bdc4f909ca480a9bcc185014607aa408c87510214dde0ba872f0956154a9bac73706a94dce2f58610a6e3198c33085ce95830e7c09c830c920b241c4824a9f95824dc4551831d153d4dc6194832317352b061958321064e2b029b6cf451d6e06447674eb5a6da3ad40ca81971d3d3ad676681911d694dbe2f5860ca6db3b0c75481931e853fc6220845b1fe14dae83484d9240d2e9e847920d09c648f2265c6bb09952b265d38ac8a6d30f2c1e28514932b26544b0536782f202440dd53658f7219443ba5363a25640c42719148a6c308140b344cb81fe132a4cac9a306be26529afc3c90c5e173a9aec5c7001e08ca9adc2050f7616ca1abc39d06ad4d660eb81df02c54d5e0188050a6ab08142d94c4b8c36017c2e0825511ba20de4338836974f312c192831b174d312e5e2831f18952b265648ab106322b8a9a9c0f509994d469a6934f806208ca9a6c5f30bde1e9a9a5c25906a90ae610882b8a69307e40b15347854a305a63ecb7518fa0d7c64f5345879603d426553438e6e0d5a63acc8f16ca0d7c63a52c38f724b0a9a0c7bd07694cfe1e584caa67b193c2e7533b862604e40a08056a67317ac11753378736080c1c183b4a66b026c1454359873a0d62999c39d0e6e0d62998c17b03814cbe0fd809301c10a5e1d08296a65b0e6c0fe83b0a6570a4c994c66f0cd6173a993c20f00be095a992c155029e3e2a1dcc7c9077102fe05f93251fae11047fe5325817e4c9421f8fdaa64b111405fcfef1fd6115c7e840bb817e3c0405d8f9e817f02f405f8ea6a647408c0a78f00a6431e6c3c98724a63f04ec296531d888e110c905531b80424c5298cc1d703be059298bc20f00c6095a98ac5d907a121f6469887ca627075c0ef816a8ff3234c3fc531186561b2a987c87f0ff7219c3fd530d8b8617143a152638bea498a985c4a1261302a4241530787361f2410583b4a60b1f2410583b6a60719741cc82a501360a22980c7ad0e5618f42bd87590d0a4bfe488891311dd0e261c492fd8f7a0eda97dc7af07554be610383b68efb024c048877d006a005a97bc5d70e9a191a97ac0e50fe54bce96f87b70f4d4b5610492d4a5db1f2497652f18e2a1c6c3d3527d80c60952421c6a709e203a4366927d05750396485884281bf03940ed80dea5df0a7c1548a1ca5db082c2db40dd815203720b6c5cf0da2194a0b4c16903b205b2975c1270a2d4ba607f84ce85ff0e5c17f52e7803a00647e952e5878e00dc05983f08593005c93482c906214b8e03584329073247441c480992262022970c13b02d549de93b88a2a5bf1ccc39885cea5ab029c071522780d610d28f7d141088244d27facff523fa4b548f74ff5a44e110c2208ff4a44f489c22d8fe6a5bb18ac21887390b9d4b6e1cd83b8a5b3073406352d782e6155296ac44908823f4a969c65d053e1a1a93dc0b324f54b460358436a59f1ce4260856ca59b0e3c3bd52cb8c56173a964c397042a197414581d106014b1e397817506954b161ce873f258719843d352c18b3a16ca95fc6dd0eed0716053820701b5070e0e181d703894aa62e092a90c8d4af627c80e902254aee192831f18894ae6100816aa56f05fc00b52b581aa0152959c6670d3d4ac606a80948e4f1cdc3d347238e4e1e5439152af8f721dca956c74b08ba191a955c5c12553238448588d6a54f1d2c27b86cca54b186432152a38c36190a950c1f902cd4a7e323929d90f2238e48188e2a5371d3436647d38fa623f436652998e020514188488d911a242c43b52978cea129a94ac15d02b207aa949c5db004613e41e852918d221a2c3d3528f89ca03ac089528d8e02051429647f791d61fda945c88d12161f72944c7130e2e1e9a943c19308ba022a942c6650d3d4a0e33382968d471cd42b6464987924a0a182c5eb060a191601c82328b7319242dc86448d3b1a743cb86a2a50718bc03a8434a5031cfc1aa527f81e203bc0f5527d9086242c47c527b8ce2120a93cc3a10ce20a5a926c3a10529225633884868efb068c0d6809103d603bc44a477b8ef61e4c3be4895812a005c0d181ad2499209601d80168fb31f644124823904622264698888905b22544165277923a23b2440c90b11191f363e68880913b23cc44e43d7878a0f5a93ac90b105949be30d926ea4e7111489250db827607aa42ac7d910a9237e30d861921b522ce3e988b28f9f1f3c46f48838f9e220a938c891120622c2937c8e10c8d49b63eb8834912b242c470481f921a207a1ebc50d07ad0a461d0829087ab0f141ea47d78fae2252418c847120620c23f6c8f30fd949ae09f8143002d49a60a0813d002d499e09b8135002d0ede1cd83b6a4cb026c15080c8a4c700f4119526190ae247448743ad87260eb292fc1d903be070292ed25d2316110c8cc525d888e11648c2525b83f204e40b5525982f205f421b5257a4ae467422d9184a4af1124221918ea4a70f241e2925323a6495622d91b6a4a7112422191c0a4a3076c0f081c0926f24dc4d0892d054a25d249bd25113020a8449b51dfa3be19ec33b9116a3bf446433e91dea4a30a8c156892aa49f00d4926c03903d5492e15182ad1455492626a84e72105) (ReplayFast.packedGroup 6 0xf6423754778f2a1e6c3bc54758fca23a2a39c7bb0e6e1de2a38cfa91f4210fc7d1546f888644a2a36c6f90f4d51ae20e94698cbe11b235ac6b50f4d07f60fe94678f8e0edaa32d259090d518e3cb8296a8a705eca295461a8c21164223911ea8c344942219136a8bf1cd42c98778a637026c32e931aa8bb0964a0e81e12665516e0b8835f033951661b287af0759515e04d82a1018d515612c87930f2e0d640f0941ca8a70964a0e879d06b151460b8944f8e5a0d32a26c7c50b69512e3d79449875a511e3ac944591d621aaa21c117002d510602380c8a87f025c0e68688a87b0734a10543b90721f9aa1cc1e502c550de2c985b2a86b1cbc20e8554a86749a41895431814211baa17c4890b5d50b63a08570a857023c00b54298402036aa13c13906214f7632d93dca84b027423784050d0d508e150809b28430eb49f380c685971cec0bf82cb06b5506e32e82a32835507e053941d84b24932a0dd3ed283323dc34254178c7a1eb42c381730e5610743ac93f30aa950563ac941390222462a08c1750e5e0d32a07c1750aa950360ed81e502c9502e09c8312a81300c411852d9a5b20672a03c5eb046150169f383aca80707fc2cf85b4a80307fc2db53ff82fa15ba9fec65b08d94fee02480c8a7f317d41f753f782e615fc9fac72b0aa94fce4338916a7e304240cd53ef8f4214ba344c34d04a24932341c6890f021a0a9f6c1f127d71ed41d653e98f0a1a129f3c7ef10e14f96053924ca7c7167c9e653e1814e4f0a9efc13902cd4f7604e846ca7b723c434353d9889a3e829ebc7350add4f561ed846e91ef21cc47b53d3841216ca9e8c8090ffd4f3e10485b6a79b07fc2d953cba67601529e4c65b0d0d4f1e98a80c8a78b228c3f353c38cce49329e0c67124990a2e32f828aa77f228c23753bd8bd64d3a9ddc5e90c214d8e9c29362a7733c142768f12a76f032498a8686a76b1fb440653b3916621ea9d8c72b0aa54dde0f2816a87730e6c1dc536b906e20729a5c1fd25b54cee016802f03d54cd6004881aa657080c96d531d83aa236a98dc0c70d0a4c563f888f6a5f7199424252ef8016014234cc6650d314b7639588f2a5af027406452c98cce0a4a961c7570bae1d62625c20f18950b261cf82c8a57f0e7c99d52bd87424caa421c21110854ab614f92c8a54f4e149b55287803e4a1a93ec5d7254d49962eb92ac959316949bb492188924c7248fc45b2635247639992c292370e6499a491387424d2a488ca9f1591243615592ee92170e4c97d4903877a4c5247ec61d24f923ce2d292d691ab0f2496e48d380464af2463c7b7257d0ebe1c983ae85130e641444253841e094a12bc20f04ad09561078254884f0f04213487583ee4992180c3970601088e1068222843f083410f4221841a0882145c3990515108e1e08422850f0e6414342bb84220aea1d5c39307550ea61c983a8874f0e4c1d343d1877a0f4225ac3c309690f8e1df83e289630f0c25844b9878612e2259c3c3096515462d285508aab16942aa446d8b5211b22a7c5a50a9d205e43a881690e721d443947f190ea1fc20eac8d503a9203e46a880e913f235444f48a991aa22a2433c8d5118d1fbe46a87ee900b2354402486590ce21923f2c8670fc9212e433884a8013234c00448d191a6234245dc8d311751f8e46987e291e323cc47848a791e6229a41dc8f3107523ae48989109183244c460489b9226226a42cc91310b1236648e88d88fab24743ea48bf923a22fa451c91d1145215e48e8856909b247442648dd91d623f2467c8eb119d22e647588b890c723ac431485391d6214a466c90311992246481889090c3240c4304841920621023efc9030fbd20fe486883e91af242c46b47cb92161f2a456c90b11591e4648f879091b724843c848d992361e422e0c8d90b81235e46b85c0903b23742e0481b91b617020eac81b03a9206640c81d4902f20740ea4813902e07523eac81303a900263ea80088fa31f4400447cb8f9600229d7c50907a50d2e1ca834a869b0e541a645538b4a154a28fc5a70a3d11ae2d4846a88df16a4237442187821082212c3c10849107e1e0841e896f0f0c25b524989de49229bac39d26e94d061cd93408773082c1dc5343873a4d0a9a9c3cb26a54cde19c9336a62f187498b52e387924b8a974c6bb25d14b461e492d0a5270ef494952c183fe4b02963c395258d489e1e49226a5070e849415281873a4a02149c3a105250a661d0829887a70f141e94433879210ca218c3c908610c3e1cf830e86270e7c1894315873e0c52263c3cb098d0d6e1ce835a86ab0e741aa4353873a0d4a267c3cb099d13261e584c887df0f1c1f7430d873e0c32188c39f06210fc61e383f087db0f1c1f643e9878e0fa21f5c3c707d510d61e48434886f0f2421b44cd879613321d9c39b07650ed61cd83b487630e6c1d85259879249629c7c3c7271d4eb619b9388871307f41c45299873e4a629d5c6670d414ea607482b925ea044a483c035046120064838800852b08b411985ef05294e9e14880af014e014240ac81503a920a64838828916f235445b484f920e213a9d2c03503d54e8e884874d22154e86333869aa73f0114780539d8402038a9cdc17b03754e6643e88fea72f1fe447f5395806a4e2c11853938c96173a9c8c1850d454e3e01e85f507e14e3639b87310599)) (q (ReplayFast.packedGroup 6 0x4dae30e936b262d3516acd954d2ae63514acd954d1a8255cc2028e449a8b0fdc2088d44ab37395cab98e692a9a0fe46a855998b86194aacbc6e52b2b17243295593855a0a946074c5d86323172ac8c76d0dc9563e46e86caab1b155c263558b8d5e03d4282933eab130fd4734558780be0212ac2c39d0742560e317807504c9560630e8422aaff0ab41528c0aaafb290c50f82a314b555ee2e18434aaf316a405081d4aaef276c18e89deaaeb119c05b9296aae70e7c1d095718bea00f411a556f886210cc2e1800b046955b631192d0aad7014cab4c00b01294c46a49819a9b8311c43244dbf8aae4b426dcc03307dd36de031861d084936d63fc8db382a204426d8c6af0dc936be28383d29b170e741cf8d5f81fe1aec1664d2d8c46194a692c70d0d952d0e4718640872332c41918c4882171e7c1ce879907420e6c085826904ee09cc6d88daf1b7e36dc1c88db505d20b446e087751b661d341a28bb718120a6c6374391821609cc6db82691b5e36c413b839d0f4a1e641d0839b074a2d0c16e8db3068a30045d5829d053e090c51c839118d52d0e6db8db1074a36fc3cf87a50f320e841cd8dc10eea1d3460c8bc7053a0a7c1218a5119660e4669680d50d3d042e6af95691b16007c6d88b431b6a55ac6db838d05aa0bbc13a8267071636cc6e08dbf1b5e175c08584f104ff1a9c074818f0572212407287f911f2044419486ca831f0c7418d8db88217175c0748d5f003e34941ce8391073e0e841cd810b031a063c278931117562e6c5c38bc706920bec17e828104fe1d2498e53118d4e03a4ab682b9109203943fc88f926220442ab6c31f064236e608893970d95042e00f839f073636e458d8b3b0fc20c7c3fb810aaad736d46d88d8b1abe079c0ee81e3073e0e6c1ae8191074a06ec58d8b3b063e059c5494b439b6255a46c58d5f0f3e0e740ee81e307420e6c17082e905a236dc0dd8dc11b660644ab68b1b16862cbc1a2829f1b5e2d5413593652ad636faab6cdb7073a0e84ab6826b1b5e0d1458c829b165955b66e08db70f3e1e641d08dbf0eea1d3459c829b165555ae3a68b58aad336c41768db705b636cc1738db505e60e743cc839f0f460e6c1d295692ad609ac6d78345187a0c843908c6caad736dc6da8dc10f3e1e641cf87a3073636fc3ba874d189a0c843908cb4aad30bb46db82db1b660bcc6e0879f073a1e641cd8bab068a36bc1358dbf2acf1dd43a68bc6aacb174433c86429b73558c22d83d51b71558e02f8088aac30d14993c61b264d557e3cc87a30e4955762f483eeaab71aa407684b4aab31e643d18720aaaf1a9c36555558d5e4d4aaa9c7990f461c72aa8c33d2a9f049c0b3554d873e0e84aa5c0310459537e32e94dea91b127ca4652fb89464bea35cc7b503ee0ab4a1046b58d721ad2aa4c72d0eb152ee00b938b2975551e04081ef033955163e28209094a16d2aa1c205027655062d987950a5d54fe3cb85b6aa7b0824252948caa7716dc0ed8482a8d30284a34553982760592a9bc7950f421a6aa9ac1cd0aa954ce10183b0904b07aca848824aa63061c3a0856caa5f1edc36e8720aa5b1f04390552b8146029400b55298b3a549e3e093cc82f305e40bb9525809e005aa91d3e7075d0d2e0b8872d069554861bd9332a98f082ca63551f8dfe0c52a8ec7c1094e16daa81c6ef02660c020e2c207014e0714a81924caa37161ca0a55198c7a2a920e2c2690389543e103950eaa2f0cec3e192daa82b0d8ca0a54db86c6536aa8ad269002e0afc18855038f2e540aa89d26b0a5d54463758300aa1f0dfc1d8550d8bfe2fe29e4c601279154160a28530838b0714a8280a70f2e0a5c018820706fe0ec419c8056aa1702fc49091f308b648baa84c0fd01f207aaa28cbb317ee514459342d7a84e04e416b8166aa0f2f545d6945116395416103950386fe0edaa80c00b00ad4bf61c192fca9ff05ec1ba81baa9fb07fc2ce85b0a9f71ebc395857b289153e61ce817b03d553de0bd8358a9eb19c4059848485ff04cc17f54f390b221aaa07c72f281d53c62cf81ff266153be0f787ad0102523aa3fc8d928fd4b660f787ef101e4b62a76c89d118953ae0578225052d046e08d8016a907520c06354e9897614b2a73c4a7299f19c4a6754e583ca0c52a71c7c90b6553863958758a9bf0a9434254dda97e066aa6dc63d282953663cd86fb0e024d142b654d786f24cc2a6ac1450a5d534e9c58296a9a30f2c1e4856aa99f02cc14b54cd82f606fa17fc6ef05fd532e40b88aaa99306040f554c78f9216d2a62d3c50191530e3c987970ade078424154c1a8260672a5fc80f10b950560b8872d282a0672a5ed4130ead52ee12d924ca97305cc2a954b784b24f0605993c0a96b084c12654b38fca21faa58c009106952be13892b2a89b07fca2654ad87b21202a55c73f04c20d62a54d33b002d529e99d8050a94b17c41f754a38ca21a7aa50c8090339527e0be85950381527605180e0a3df47bc890549b84121eec2db549982120662a4bc3ad292b0674a49c80f10e1524604e80c6a91f18f498d54038f76500aa46c7c50b6d522e3dc8651256552263ce941ca7c71eec9f1544f82e2513aa43c17702f2005aa42c13b0a5d513e1b1944ea5fb081c97e54838fda2062a40c8c1114951fe4768684a8fb180c02493b6a8f705dc08f81bea8f3) (q (ReplayFast.packedGroup 6 0x5304a705667acca3d841fa8f56accb103c20191eaaa7f103c8e041a1841254fa0cfc19f038e0682b31c4890b6d59862b994e2a5cb4e3c9728290acbf0c84624565d97860c745d2565b8a7a2efa856c32b15c13b5e8568f3304763b5a856c247047242b2b2ccaaf17860c6c5d256578a7214fc57f51afa35e3cd4208918eacab1644a715653807a08c2b21c79d0f2e590ab28c67923f9593e832908b212558262539608ac9b1e5c3d08724ac971bac097931cac93015c018802f0629312e13e8c4aac8f08142db564583ca036ab21c59b0ee5590610392daac7f5424267408b8f2e1e8438e4087ac0e029c339400181160004043563d806656eab1dc0a705213f1e7e384411f853f362218fcca46b075c0f080daa003484c91a8443200158e60fd81baac6f11cc913563580660fb2b19c6a701d20aeab18c0e92be158be0bb8100a84b1274a1255e78786579a947c4e5251d4dae1e0936aa6370a9498d542183ee5082164c5cd059120762eb881cab571104ad542d786660b5aa77c49b29dd506e3da941aa84707dca115351aa9a4d42b16c5e52c21577601095dc8e4f0e7439355db8042576a6dac5d91b6955e61cc9578a8d70284a35545386f2514aa1ac1752869515e0fb9456ac571f1c96d434b86c60d2aa2cc1f128b1527e0ff949eac53081497056278f764e1a48fc3bd123d23f610788fca55b0c8437592acaaab1414aaa52fb81524bea99bc7bd266d58960eb81e101c1588e02f861b04a958862ab8436a9ab1c04a6a561f8bca179c3d3561d84b2572ab0dc06900ca4932b0cc01101ae06d404a561783fe16c2b0ac5c70c15584e01d83eaac23187c2e7560f8bda0fb2b06c7a50f42050c297960b806e07aa845c4f309f2422ab04d60f2c125834202960aac13583cb048f4f07fa3d52b07d6112c1a583cb055611ac123d2ab07d60d082e4792b05d60b23f55836205960c8443177c110560d88220fe490e560b882e0ffc8f45609ac123db41fb8f5cac1310241f98f5ea74b4d3411981372749581e05481ea929325242e7560583e207dc0fa89d4a39f581422b8441239d58168de8445236d509632d809d10e221bc3f788a911e2509406456038cd2173ab00c79d090557fe04e84950cb611baa71c20b29c557f6039855f086d57ee3cb879d0ee557e63db871ca6f308049bc94c92a49571e3e195c6abef082425280e0abeb1b84391468982de078434455f3867a059aa2dc1f128b557c635382b8abdf0ba439255ed89a20f4a958c069256136ce0758db2abd7083c13e88fcabd3135c68155e781da1aa46c355e581da0aeaa59c3d129660222a65d4cb08d9578e0af95e18062015aaefc345262d4a3e35295d7251d1f4e3e9887aabbb110c1e84e3987aa145243fce3910fd043600f80eb0786138c086891eabab0ab4aea4755a88a1d52aedc45907a1576608895d7a72e1b32086d30f021957563da865b03ee1254ae9c3af27b74f6c43755d1a88a1d5aae7c27d04414ba61e592e8ab9b188c218549780660faaa1ec587093602040f787ad06ca0ab4a1e9496ab971d040c38358ab930d941b18acca8931ebc3959448ab571864a38c5d92b555186a309470ab8f080c19f92daa7f300f49fc534386ee4d0aae2c7bf0e491c9e3dc8726ab8703a4353811125eb4bd415d55c180560882adfc60f0c22199497855bd857620c499355bb8bd20fb2adcc1130fee1f82adbc8ad0fe556d639a8568ab67188c21a55b18b8608c2ad7c62f086d55d630c8449084653c4aba8642aa0b02e4a78c06108920212721c6792051108e030861908452076ad3819111fe1fe494747d98fb22072211c449084538e63fd81109c571c04a82437d86fa53c2710c25f03060d4a70ec55726a5360e2208d829c3707c4a4b4dd981aa55aa6ebc0ed0d5212da6e9d57911b536d622086190c8d001e00382ba921321cc4844d9791ba23926c3c2bb109620726bdc0e510bd358e3d983ae9abb17243724d25967a31141af8c3e896b23e4692418f9ac60b6cad78d8b0216083416a82d11b0e063c70b8d951c4235ac70a83bd09f21a9407582692b4e372447c88ff0c3622b446b887d096a17742f192930a32386c226844107d2387c2388e1c831f361c16a8d6305ba0b6cad78d8b031e35bc71782691b9a56946f2418f831e35746cb82691b1a56946c7418f8f3218cc3cf87751af6063c07584f9004636d46b6418f82160e6c134818f1b9637143a68237074a2f1a0c7c0eb0d4a13e4011810b07420e6c6e98de1046e09f46eb818f170d375e1cf83a11705374e07584f9004636d6ad38db511fd35ee6bd8e3904d237d4ad28dd29b0f0b4416a82dd1b0e390c71582691bb256947014d639ac6360c1688e2905aa39041348dd71c0256961d2810b046e0e841cd95a49ac709dc6b182d11ad5358e16a826b1ac6042c1d0839b1ada359411b827d074a2e1aad7d5af0bb6175c6b782771cb556bead785d905ba361c13b8e9aab5f0b7472f4db389b236caad6c011012956ae1e8929d0c8556a630d864706c64c5aad3c4e525371a9494d42b184fa0ac2365c4e10d95569613e8b86ab4711c425355a18c364992693cd27003a00646b74d279a820084693559f91ce1f8cac3559d854a0ab455a4d458d5e4cfa085c10b073e0e8499c8d44ab3706dc04a557380be01846e695851c9135161ea8d450215) (ReplayFast.packedGroup 6 0x102420b8f04af6b3c3c2059126af671e743cb87752f631b649b8578586be5e12bd7d65d17e95eb62cd85b4af571b7cafc560d87d2583cb7b97a50ab65832bd4c6050c06336a8ead1d51e8a3ce42048f3ea3ab475420b8411237147568df840b23a95e9e3cb87a12db54906920921309ae4812920c4d509da4902bd2d60f2dee003426657598d765d62898d7a522620fd489357a58802103488e57a3af463c3c2079126af4710642068f04af4310ec226911eaf335e84bcc912707e644c2bd0d121225a0fdc89f53db8f6a4f6c9f6578582e2386a1fed19308120ff48c14a8f951e5e12bcfc7a52f3b54242644a8f86522a3abcdc5ff0d0d5bde3d085ed2d865c8a4d1d6f71345420e84184e120c55be63ce87a12df15cfe3da83aeadef5cfc19496f68d0b1ed4342579987fa102488e57979d6e3f641fc8fe2a93307b4a4c57958f6a1a02bc9c14f20815e463cb87a10dbe1c7abc7c8f727d55e3612c817b2f170de41ac5789871a09641629374af0f1cac0b9857f0aa55e165a0831b15315e0e07a86bc99070e343ce87970eea310e36c932897032b4c18d8c429347268c4a74b4b97020d841b28b4a97032e041af8c82af031db42d95749840a1e5c3d09748aeff110c8cb577d93ea2942bb5c1df03ca01dc933575b8c4e11cc2185755aed60ab4baa550b8b2e1dca490d75b13fd02fe05f950b1242117422c91f6aef716549e657798f5e0d84a1a93f32a915dde7dc80b91e5d5dd620e8fe6844700ac11157738252070a9f8c58527e15d6ebad89f693eb27d44fb836314715dc631e9548a4c34984a27576f83b216cabb4c59b0eed4ffe2ca93feadff5bfc6484d0b8b0e15f42c18d0a8daf166c36b937093eb0d841b289f4ab27564cbb48c9cae5f1e743cb859b2e5d5db60fa81ed13ed5daebaa82a118715da61508c2eaecf291c53882a314455d9630f8652aec70dcc1ac574dae9a2942bb0c79d0f2e09dc139877481f703ec00b571d8f3a5c749b8575fa76a030abaed26702d55d6e15189f2aeb303fc26657578b261dcabaaccb3054a3062b42c02b2d0955debaa957706520c8c5185755949e27b418d8a36aea7075c2da5751aad20fb2ba7cc2105423232ba6ca2d05462a1aba5c7ad29b55d26a4284770b6d4d1e34596ce986b30d49a38a24986b30d415282a1194930d660882ad18694d1e52482a314f1492eba4924b19620a8461b524ba4964d1aba4d74915095676ba5959d13be0a8c4ec574b95c227ac1508abaae93492c527574781ea143aba2c2c10d79579635395e48daf1e743cb86d6ae870e2c08e81baad571e743d096aa951f2a4c18e8a8eae832b3418e8abeae7f5bdc18e893c9347268c18d898aae7b0dcc15e8e20ab2f1db4acb40fb8f4a03de07b80faae77097c03b5739841202a425080e0ae6f1ed41d557358f660eaab99c36116895cc607a812aae5f1b8c3bb572d8886419ab95c0a909015ca6052803ead332b1c18e8ae087235a641c85657acae103420c8f38acaf46fc2078f4496172c2c29d85450a82340a585d657160a14cc58557278c520992b92c1fb0126036ab91c5ed07d159160ec9644ae43327c1518c30ae3f32cc5aa836318d55c761c686d926c9544eb609512ae3726642458996adcb0764b7257058d625c12b86c53f0a7230ac1518d00ae175c2c29c970cae3309e41ab8264adb3171cb6c57178c4e10d2b8ac06700ca07aab89c03707d95c463028bc2ae1f1abc2b4570d8a66327ab85cca70a7e326ab84d34d04695bbe93396ef002d5c1e56c848b15ad4b1e15a92c6ae0b5afc28a5703802204aab80c209270d5b8e0ec96e2a4c34984aa456ff8afe322ab7ec38326095bee2cd94e2adf31b6435e56f792820c8c4c256f586760ee2b79c5e50c1d5bc619c83b8addf04640b156b786665adab76c5c50b9219cab75c38126095b4e2d494350e5e5b4ab74c1d90a594b3e2cb92ce9af735ec1b556e786220c3c0a08230adcb079407156e383ca0382b70c4bd0a595b7e0918168adbb1b84a9656db8dbe1c82b6cc5cb0ce5579e10895e68daf1b5c3b956d78b2216cab6ac2bd06ad590e3719642ada723043c856d185aa1dd2b67c5e50c155b363708720ac0719b4b014fcda3a63f348e05087a10e135483356cb85d21dd2b64d49507555b1e0938168ad8b0b0418756c38a5a14a40a183ecad830f2c1e38528ad7f0f2c35d85cead7b0ccca1356bb85820c42b5cc33d0e415ade1609426ad6b1cbc0ba8552ad671b0c3ab56b1a90a2efab4ac52f2d2a14a2b57d4352d5b5204a3556ab8ae2077c29854138e5605cc3ab94130335464e8d0919307ee461ab54c581079e11929e8d3d102ad5a9e9e280c2ad4b004400680b4ad470af494c56a1828a0c520fec38103f95a7e19c932aa98f1dc4a63569d83ae15b2b4dc5450a823432b4cc32906363182b4bc59b0a2d5a5609f84ccad270f3c2c18fd6ad230f3c2c18464ad1f164c2b75679acf23dbab46d27f028d5a2e25093ce81f703ec0f55689880247aab43d2571f7e3ed42208fb6a35b1d443a691ac9ebb0fd47ae56858bc60f8ab41c4ed2d031104481567f830e05fc266567d9ec210047bf567b828a0c4ab3cd1fd07f2487aae0c5e32b8159de8c38f2f07f2464ab3ad2311ffe110c907567383e20d9448556718412036ab37c8c110d559b6a8484ccacd70fd47b0566982e6)))) (q (q (ReplayFast.packedGroup 6 0x2eaa4b2c36116fd03ee8a5912f07ee449206ec6030d05021e07d879d071a021cb97820104f25b443148973094a03ec043838d04f25b44b24972f04021e5c3ce877505e6059c0ef934330460374027862912e660a409d97e526a21b8c1e997c12f224d044b2913119065c2cb8683a52e8a08dc12290b4990744c4b43970b2e1a5d141548cda92cb03ec043838d04f25b44b24972f04021e5c3ce877505e6059c0ef934330460374027862912e660a409d97e526a21b8c1e997c12f224d0464191312dc646844b256e3ad0e5eec4d5497381c2589405380a32e3103ee3cb80dd01aa4f3a043d649071a5f04bc8972f01ba013c10093410f2e1e8432883d5010e0344c1494850b664e1c3b685932f3e5b8c07d980722624684b85970d2e8903ee1ea838d2f825e4407d932912e644c2b71c38d2f825e44b7198312e165c34ba282a9053630daba2cbe30a662faab71c38d2f825e4407d9329306225cebdd970b13a20aa44b940fb8b9a5be4ba280fb04b60a428d0c237048a430685d83f5218144e68938fab088644e2043c64f0ca25cbc100964904ee5b8c04385c73059464e8c3840d23410ff68c983fd231a0fcc8ca56d9972a0a8c5e255a78bae569a40ec01f103953be15294ee84bf097cb6c5833836e5f0abd6c7bb2f595db60f9976cadc31be4b70568f8e6a5a3ab5dc6fb2d754e1e1029386a863197ca1856b78df65adab3dc7012cf5594e2fa9652ac6f189cb1b4825878e2092a65c5a92995361e1088d86a8fb1274a3e548f8936523ab97c38d2f820374a8096492f221e5c3d0968b2e5e603ca898b0aaf831e743cb85e5304e5f043ba5831a20e43ec1fb90fcb05b0804b7180e102ce0464a9557e58f3a1e5c3d0942702720b5c0b382df0ee9315ebf28c57305a323a62bc319064e315ac17c319189d60b61908c44810f1e94b12808701c160aeb71954eb05311dcb0758278d165bcabe6c325064e2c127fac2a905462e227f7cff51fde113422a843b1fa15b2ebe698272d96323ac13c32706562b5ac12d825304e113422a8fb4b04f3ee422d9186b04b468c8c7844f1f7d608e1e48c832b05608621d9184b03f08242da581d88b2112c7dc581b8e1a1c3c8a956cb864a2bc2b24d6492d9560660068056ac931944b2496cab02f156c0c45031af8a13b42779030b02b0934414886cb023604458e5813991a31cc1af8b62b0232eb41af8bb8ae43189c2184fef9fde10f422791f69fdf3f6c21c8feeac931e5cb4580dd301e0f541c692fd0f425bccbd5879d0f2e0824b9793cf27a603443b685932c92057c199948526a25c2cbcf92a704d658ec898970d2e42343290ed21d23ca10048fd521d881a0fd490e56498f420d041689648af135e24994580f8066583ac06c15b03d5602e1fa840d080e4872bcac1f52f294a9e953938509de1354844580985363082c03c0312f9560160ef856cb0071624bffc8cd10f15fee039856503115fd62728fd4af4f3014607835f16655e965c28b1506be2e1a91fd23f09c6424ab6cc1832ec55836b06903109e64092b06c4f709ea44aa9d2c29b055230ba614c29b185103763ce960d01ba198433393a5246a0e34b8e96d100265c629d2c68d01bd17be1c6936481bb58343cb838d04125cbcbfc80dd2dda5b649d285ef27a6164cbd297fb0f42583410497f901ba5bb41c6972f0f2e4f4c2c997a52d2a4e94bd38b0aac230c745d045ef8bde5844bfa53a5ac1a0824bfc80dd2db25bb41c6972f0f2e5ffc19993a527a6164cbd297fab00314fc29c8d00aff7591406d81652e52028cbfd57ffad96583406e879704125fe4b7696f30f425eac97e83412db21e943ce9611269a5914bfec2d10629037610484a101b95fee08c8016aff3029c06d53a584021e943ce8797246a4e92bfac79d0f2e0e343ba8c832f965fdc01c97f4afef17bc11757f58f420b7418857f384b25d8abcad7952e7d5fc6624831f15c15fbe27d83d2afdb2abc55182a315395f4ebe9973eafd70af49ba57e993022f0a120cf01220e090484c57e7954a2ee418d8b9cafcb2f4c5dc831d17395b463ce879705ba5b42b65c79d0f2e0b84b6557e3ac8a4ae2339c5ed08ee19cabf0d64502c95e5647b9794afbf5f4c9f557dd9d4e10447da57dba20e43ec2088f00afb33aac75683f71d6d5f5e30286031a195f563028603161d5f4e47b8684ab03018cac057d189b213ac91e5391a72256ca9a0c20707064d02be7cb8d177a0a8c5f057cd954a2f4c1948bb8ae8b1e743d085ef04665f2cba2932892cb25cc4b2831d12cd5f2e2f78230af931a943538f1caf8f5f1c7628ecb09c23b4abe3d7c709f2138c7bb57c79eb213947a857c5a25613c481257c389fe5cc2bdfc6a50d995836b0697bf0bca1e741c693652f831b7c30857bfade65832bdccf0b082a101c7824f0b9e16103c890560d84ee5834252869cac1b09dcb2181a101ae5834047879d0f2e4bf41c687750dbe1b8c36c87a12f7219ac33785cf2d825ef6bdd89c10a662722bddc5390a7e26dabdcc79d0f2e0e343ba86df0dc61b643bc87a112e2164cb4a8b0b24ce5d741758164ac870f54bd1560d8f3a1e5c1e385ed08ee590c1c68c830ef25bb4b0657b7853e2ad24c0cbb306be2c9a4b8c9711302268414f897493030aa414d898092e325c44b182a312cd5ed6bda8f0b227e104489057b5af6a) (q (ReplayFast.packedGroup 6 0x645e5328489150614b40ec85b70f8a1e5c0f296c10b4a120cc889917085a49aac8bd2d12e71644e2d28d07092e3312532d39309124bb43ca87a10dea16bc9e794010b6e15cc0ed82053226120c5325913950612243ca85b703b214ac1e393cf0dfa1be43d085a50b9e188c34f991094cb16a42d281cf03961e0c6498b6b14ca32ec57b8cf519ee0ca41b2990faa8e6436a4983aab1ff2bb424c89e8b1f7335c24c8a80a727122454198b70b4a61bc3dd93cf0b6e0764c7d92cb0a5a0f1c3d086f90dfa4e4cc884d098a8a34229c9d3930d3d63ee2d285a730e729dc24c8cccb0df1eecc3952cb8b52169496581d903b60814297985b0f4212146718cf50a862bda965d3410b6e1e543cb87bb0a5e61bcc874a83950664342d2848925961e5c3e087c5322208242d884fb0b5216942448d210c1617a42428cbb092e33ca690c4131a414b2ec868489079616942d393cf0b6e64440ee99130cca1acc241848531f612649658cccb1f71acc1e585a50b4e29dc965c52107ca4b2c3d34a83b21a62dc2d2848931f62a0ca0098ff322b168c2d758ff8b4a1224c5b990d31f6644454185b703ba63fcc89c5a90b4a32ec24c8a64b1ff0f2c33286b3090a131c29083e531fd6446c888a7f092e2962c88c499093a3352c7dd3cf04121e5c3cc87c10f7616c4a84990f0b461324266930b090a1724291925903d534862038e5895071f043e287bb150663ec24e8d20b21b12240ed85b70f8a6432690cd1f0d863482c87c5a90b4a63b46714a8394de2a043618a82b21b64342d485a5092e127465d80a914b164362d485a519e63354054849914fd642e1e984f11b3564262768e58b1d71344c75590783c215c2a16c187285964161c183b4b1eb16a42d398f4aea71eecba9590394da126c680590199a2334c3618cc2b1db16a42d298ecaea7164cba9968eb1ff4b7c3d358fd88763972739c44b09c2113c21c84f91cea35dc6cf98331ce563ee537849d1a0d1ce639c873d0b9d63e63328482b1ef02a424258f599c233bc3618cf0b1e729f43618a7ab1e3126453658ef80e610da660c5e70df2173a65fccc10d8632fac76ccf50d8633dac75ce8b07a6138472c58e980d602526d1c4f109ae4ebc6d158e785a23862c72c4e91ca9638e21081931126233c2c558e18f8216bac6fc6230b9d63762d485a500c6187421358db9c1a0b4c70c58d98f7616bac5fc41f317e1622c38c7bf30e1635e3e09870b1ab00cc02b58d3801a04aac68c5952c2d10862d485a50841633e27f9352b19b13fc70e45898b4a1622c65c5a50b4e1a9425858c981a6581ac63c06b002d4ece2d285a709c21a949d989028b131d2c2c453b3a76612c220fc5a90b4a186420f442180c21082c62c1930b15630e2d285a701d612cac60c421317f220446558bd81ea005ac5dc7c50b5d62e637a931eb16f101cc5ac3d51cc162ce13b8d88b1631aa415c58af8f7a0ecac56c55b099a132437c9484a573013c95c44258c321092c55c7c126a962a63a685d70c81629e0188054b14b0e7c37b87a6b1471b9c3d083013143084c14b589f8c9a173ac4ec2a70f6a615aad7c0752b5d17d601e85f4b13708142d858998c12173a11ad24f0469436686c90df080a3bb22fac5f507d9625e37e852eb12b170c3084f0787ea3c1aa5fc171289e52fcaa354dd82e25374a27508da11a419c21f9076b127002c055823325056246324988d08691ace35b86b30f4d623e37c87a70d6e14c2c46c0ab2499622e65b83db19856226add85e92e2600f49415887806a62162f58232b1071ab435587a686b34b4439f862f06b14fee15381f709264feaafbc11d271552be3df92b28517028414553e1a7c21f1425294af2bed620637986f10b9d61b60fb986cb0ff0d74982587d8272081437b93ad066e059c16f952cb0f707dc04e87b50cb612549db58798e025214b2983332cf561de19e8612b0eb0cdca0558738b3616bac38c6f50e3961be0f28484a51753c49458422b0db548c064586b855a5cfac34c49f0cca619e3e286a0b0cb1f0cb205863975a0aa463955f98dba57e2215c42b090d387e70f8d6b089e385ac30c6d12bf1617e291985d80760fbac2dc6f50a5d61662ed88d30d4e575aafbc0a72bed615e32e809b28f961562e185c9099a00341f65853b0962e4c50a82a117855d9e8a784e72255564eac99766b0a30fa4b91984f8be21e9ac26d61f0c15612ec2582ad0546280ac25cb87054a2822c24d3f9052e19c4b9158478f8216cac22c017271600c414b5843978a285c1568bf4806f00dc1f5584183ee0eb2bcdc7b12f3560fea9180c6b07b1e84189540583ee5014060583b8b8a182a91fd23f242160e629989c0b06f07dc06193e7075560d62e29712ac1b5834892914f09f240aac16c4950d71608e0198054afcb2f8c2ff8be0af7744948a184e320555e7e0ed81e101265d0ca9557918c5610c2b97c2a90cb6124434357198f3a1e4c34d570d8f261e6c38e56e38dbe5b461c6877aac931e743c9869ea833182496f5351840a4d063e085b6822b1ed4a0c83a8821f1efc3504003822a000c08751a18bd2183a897c41d0cb61eb431e857b0e5619fc47a88671152155485ac1cd08d9326658a8b2705462c6a641c0eb01d24592632c2450476429a58cc36116312dfe1bf9304969f2d3c6328363193125ce58d8bc706c6) (ReplayFast.packedGroup 6 0x4dc4350466daf3e4cba283c2d9253114062f483e889871eec2c985ae830b164c3514181830a06020e7c3d5039e4e4c690963d2dd111ee16e8356889753043ab41cf898611ec3e487bb0f8a1f0453681cf0b4e141c336844b199e322466985010b221b92280c1cf0d7e1e1c0e587830b4e1224c4d961715d62d7c19483650cee1d54b9a444b898611ec3dd87c50f26073c2448a6f0b22530c2d8842903ae194c2b68501089529be23d87bb0f8229ba336c507098611ec3dd87c50f8229b43cb81cf0b4e122468c8d1d19a2126c31e8a7b04124c2c2d885570b2256443368d028a0f130c23d87bb0f8229b43ca81cf091233c437244c388f61e540e7848909861c143e28a791506141c3098d2094f311ec3dd84c30e0a29be53686e5039d1e2e10383b08a0f14042838aff0a5919de0e786bf0f16072c3c186770cf629e2261c47b0b4a1f043e284c31a3d29b623d87c50f8217143058a6d07a63482536c6db039d29a6a2283ac93fb020470d466d93fa3a341eb84d91b5911eea17866d08f61644541447b8cda11ec2d3848914d24f3c5364a698b4e11ec3368cc3016e63c2336c4890b6e076c336820503ba29bca17847b0932127453e8a81134e331c3328a68950350bc53784890b6e081453e849908f616946624a7d816e073c2d2848909fa16445b598ff0a8a63ea537d42f039e16942448a6f09fa16445b585b7279e0814540854513d129be23d85a5091216dc9e781d903b6077453e8a6e997f0cc49834c598a862baa5b6c1870e820d5a19fc33f04060ed223dc47b09a20f4cb7496011a412bee2f48db888f711ec0ed966294f30ebc484c9090e2129ae47092a28897112c72a844d1d21298e2c294bd27e1112e22584511cb919b633683e50909130e24b8cd688f7073c244847b0f42130c357852d03b216da23dc47b039e1224241848514c60f9426883d314d618cc2d28489279e4a14c884a6b8792637c2688e5d09de13546d693531d1929961e498de94c7620c3578a6488f711ec244848507ca120c21483c9039e298c2e78a6914cb1aac0f3852c94c70f2435785ce93fb397426a84e71d1a155c748447b839e122423d86af09871e84b60960288f71e8467a852d08f64b2a0e7c489316e29944fe8a630b6e07640ed81cf14d629e424184810f4219b433483c70a5a130c2e74a6b839e122453185b703ba076c0ec8a650b5e16449e789fd14fa12644d38a6a94fb24c4535ca7d14d21e84b0184c30a5929a639c87a709061be467b41cf94ca122453185af0b224f3c2d481cf14c2126465b41cf8912298c2db820503b229942d785930ae650049e789fd25da62dc2d48a6b29aa616c5348cbf039e33f42a18afc839f16a40e781cb0f061b0c64b8b6d15f631641b2831b321d29ae53598b714ca122453185af0b264f3c4fe85a9078e33ec676849914d133b62448a630b6e077453285af0b2227f437a8b6b30e215641e9929119d933ee2db81dd0b5e164c2d48cbf0dea2dac2ac84c326e21e9a535c48914c616dc0ec8a650b5e16442c993cf13fa62dc2d48a6b0dea616c38e963d07a64e4a676d8b714ca122453185af19f616dc1028cec94d729a465f849b14d533ee2ab8da331d929ae67d86c319f129a653586c314d1298e2448a6513fa1e546788a630f8a104cc5b85a91a0a346cc8496e92c7a4e4a68dcce5092e32da682c48914ca27f43ca83d319e31644a748aff83b216c2531c3d5091229944fe87952d8229f43e287c114c529f62e283e530e5298e3058d2093fb2994c5b85a90b4e12244fe8a630f2e1f043e287bb19de347468c8cd1093618f453d8209261616c42ab8d2d0b2257a47464a63891216a42d393cf14fa298c24c8cb894fb299424485af0b224f3c2d38a7d31e2330a53ec4890b6e08140ed8a650b5e16442c99401279e4bb4c5b85a714fa0f4cc76927b090619a43328653186a2bfc676ce7331fa392a57fc1cf0396169c6448b5f15d60d94a2c949327e129f62448a650b5e164c9e785a714fa126466949fd94ca62dc2d485a7091263cc4fe86c315fe16bc2db859303b633c453c848295ff62dc4fe86c331e629942d485a70f8a1eec6788cd31a364c2c53cd5ed31d927f62448a650b52169c4fe8ce10b2216bc2d887c5041233b4531849b197127f653285a709122bfc2c8986f0b5e585c2d894c30f8a082469689fd14ae127466749fd8932169c53e8a7913fa18f42c38e9095ff299424485a719862bfc3e284971a012bfe2d392ed1936073c0e587830b5e4f3ca0085b70ae6164c5368b6f040a34140408aff06ca0ca4b6458f38e0a2994c5b85a709121e5c2d793cf0b261644c8098f50cca640c68dc7050d8663cc24d8d1a8303060400b58ed89da13a426b8e550aae394ac75c33d02d15ae63db96b8b0e7580c23f848508520794c4b85ceadd30fec2038e46ac0317a46dc9393882a101c6a152cb83be0794b00857099ef10a42e74cf58a5614a40f287a1090933ce0818e3894cb2994541c5a70b4a2a0c3e28d13092e3332541c5a50b4e12249e7987294cb4e4c5418413316e122453284d125962dacc7683e531d6182ca4687c503fe64525b5d3410dea5ba2532d39309124bb454187870b5216940e5878314ca14b498f81d90b624d042db85730f8a644c2ce991719262dac57b8cf519ee33cc65d832906ca18f4a23d4470755))) (q (ReplayFast.packedGroup 6 0x2f422a91630bd64dcc30786970d1e312c315862f314a4e261199339006a4932625c68f0d2e17ac1e498810f4e127c46a44b188b611541ea916308ba459c224916109a2142c27f916d22ca175c35296411e2e34748af851b27120f5422d844922c211548b18d1d22be17742f590a521da0f0c224845b07aa458425884670c92312c86a538987aa116c22e916709fe4594224916108aa458cb208f171a3a457c28d850b22da1a94268966308ce4e2485284b121d94e2601895e3277a015c9c486108963112422d83d522c2178c01583e31116221c41b88b32aca12c486a85492b5d598e1ea845b0892458422a9163017a192446a90d521da184430786970d1e1e9cc5292f10dea4ef48ab90a5052608dc13e8b8eac83116c1ea845d22ce13fc8b2850b22da1a94268845522c611248b0840322be370423885e921aa56ec2fa83e90016429428c84330a9212c445a9625a1da20dcab2561788e20fb2b00c6af2bff155c26655f18dee61d29f3d3e7018957a639287230f3255540c081eaabb70c6c15197d2ab47191c4169316ab2305c41b1819caae715fcb34433f8f860cfaab3d56714320ab45e3556785520aac528556584fa588aab1c6930ca5545e27995da843b039410686a701d2235c3e5821d2be154162e484cca9e3171430854c58d6a0b32a61c7c52801530628b96210a294c2e86390e9068a43e20d0c06b03424c2a0e4c3732c39032e1c88b0e818b03140e480caa97b077c1ab54b98f5e05cc2bf8e1aa88b0274c16542f813a5314aff53938df60b0418a5273888249ca997c37f07654b2e0248ea2a52f1f1c1d95291870e62ba103c2072a2d49de3d69770a48f1f1cb2050ad814e58ec92681eb0cde191284cc1df0375421e93b946a9feb02cc7dcc6b32cd939ce15582150136197448d943b0191397e36f87229cb71bdc3924e57932e005a4a1c943002d3946300824c9c9b0e2c3514e4981da62c2722c623086d2a0e14d8a829c5f5a340f54e179c2e3ed47dc84391f6d385e70b9187087a461270bc44f2efd382e7058bb918160a7c6464e0b9fea60245e845d58bb217542ed92469bcb13542768ff89b9b34843294dad864e42b26d1cb0f064a32c2668d5af04f131666d18c5919a214dc5784c598a6a31626d1cae9198614f46644d41812635026ccc5cb0ca535be6618539199135060ff80e12c4a02941c58057024658e2693c38b04f134862e1860a9a3f0fac1f7930b0b8610da68dd4d52ca659ea682c3a10f8a199c3d34cfd8dee0c4267dc2bf061933dea4381ba85674dc434d4219893e513205ec2b3017a063c7058d6f1bca086467d8dcd073a0e841398e2f068a2e12159c0bd031e382c6b78de5043233ec6e68cfd1cb6042c3cf839d0f320e8411b8e1704e638bc17483451cbe1dd43a68c08817b086467e8de5021601e413c80bd046e0b8470b40bd8432373467e8e5b1bca33ecb11882f107e207c03c810b03d20774ae08e451a0a392467b84551c9a11c405e8d4101b602e494b82b2817b08646e68cfd1cb6379467d9623105e207c08595c11c8a34147248cf708aa3934238883f0f4a1e64b1e8e570d3619e405e82b299ef341472482191b9a33f472d8de519f6588c93a88e10c361e94ab28e571a3633dc68ec4712c79346e10c8dcd19fa396c6f28cfb2c4620d43f1957300f235046938d1981720212682c2191b9a33f472d8de519f6588c93a88e1106a1f5c3f180790c361124211956508ce395cb1e8d411a4e541210cccfd1cb61e7c3cc83a104d2086468282671c5e34641798e5f0eea1d345cb4d1986ba0e740ee81e307420e6c0dd97a49a0b08641348d6f19fa396c6f2810b0f3e1e640ee81e3074208dc70b826705ce38bc6cc81bb05d2064472f87750e9a2ce210cc3a1073a560c7248cfd1cb609a46b784491bca042c1cf839b04320a6c10dc215188908661d0839d2b06392467e8e5b04d235bc22495731bca1e7c3cc839b04320a9415082671c5e086c47387e30c86366417995671cbd190e00f81910111086e67e8e5b04d235bc1d0839d2b06392430c844904ce38bc0ee81e307364bdc2dc8e5f0e8a0bcc0dd8972843333f472d82691ade099c717821b0432382a10dc39d073e357c16e82db1ca2397c40e8d98843334141338e2f07420e74ac18e4919fa396c1348d6f089218641e0810b041a1e7c3cc839f04320bcc72f87750d4e1d34954821b1751086671783a1073a560c7248cfd1cb609a46b784492ae618641e08de5021608340ee81e3073e0e6c6cc81bb003e03a40c894f10fba1f943e588e90432190c1518b3a9a0b099c71782691ade33f472d8de503ba078c1cd85d71cbe0bcc1748d990376385c0c883a51635340e1b18c6299fb33f41ae8de503ba078c1d0839b04d609dc6e68cfb1ade340c70582db1b3206ec0c88b2f074a0b4470b4d039ade0d74085839d03ba078c1cf83a1068a2fec17c8e1705ce36640dd8191165902f605b80bd2b46393267ec2751c5d33ee085827d1b9933de2f4860f0c221efc34f4cf5a10e13bc26c920499e30ccca054ceda67a1dd257fc6df2d712a0e18c821521312a0630d864694fb51d4ab14567841e017c3e544b781d6139435284b68ac3159c2b0851094f705f40ff8595037d29e62bc94b894df026ca414a6d8dea14a23aac33b32091b4e36985ce8d4707ec04981c08cef) (q (ReplayFast.packedGroup 6 0x5424b3485b6aeff076c3cb924ca32f11048cb57718c920a4aba7c7c128015c464f582a715c15ba64eb8aa3055a2abab64c13f107d5ae635784ccad4301b40378630aca31b442e7467dad4219f4b2856a1a3f619ec907568d8232059ab34c7950a59598e10480e0ac83610cb2082ab0552293ab20ca85054e32c2b12c1db02cd56c653895b117c14166b12904f09da4162b12c4ef09e2470ab00d4cf0c9156c61538c9ca9bf0aac1568bbca7070b8413c5157972a0a9450b50c585462e32857d18909ae4642849d06909d2418a806d74f14b50fc62f886f507e1402e2a48dd6a00f113421d91f498cb401c2769007201642ec9c182e718c9402e11b823b231a0b9c2789064a00f401c8058237047646341749210a01742ec85f82e918c9401e84984ef2016091480390af05ce4032803c2f305d2401a849c2370476413686284ed21260ba4277904ca12713bc84950c585ce0bcc8ab500ba0160bcc86253a5a74a303c14f8c9ca71f4e3c14e829b148d4e3e60782a71445459e2ab8514841b17241065165921a459c8b252fb8556323293cc2a70536287a8d8c1db052d459e14e829b1499459651482a718290e061c0932ca2c302a40518434a2af13b48d8512f8d5e299286ac0912e054296504831d14092b6e5bf8ada9c3b1e543d086a0800f0d1400382569907594c93193c125324e3a625c76d0ca50b5e198820305ae54ca5c9c7c10dea1c92444c0a7052d20fe37a852c844317ac110482f891a44ba3e7d48d093e076c241862325091a063e0968a8c0f126ca6f44b18ea64bfc34042358bfe5c42110c1390c89087e38096a0841b097495e400987aa116c22e916708aa458c2d683d508b611248b0820d00ea4354004821f1e2e08d4852802704410ac627e9600846b0f5422d8009043e3c5c224916108aa458c2598234843f112422d83d522c20834039806f017a07ac03a800b056204e410f82952149087e00483d508b611248b0820d00e601bc05e81eb0562056c8ab807521aa087c87642b1aa02083211ac40522bd088611090ec841b0f5422d820d214a002422a91630892458487682351e2e009c202822122be370486a421f847619e42ef85d12aca09f4417881f0f9e20fc10f8607063a0ac211ac00907aa116c10690a521da08ec33c844922c20f2422a91630962005c02a8057026a08d2258c3d508b643b4852844922c211748b388b3004a00b411090d50c5e222432442218476559413e882f103e088211ad0ed079202f406893792b5e10cc1e190d508e24bec13e8b92841b0024224845b07aa45841e4845522c602f4259915f080a3c5c018820d314e578411a80d126f108d693395e0841b10dc1e195b080130f5422d844922c211548b18009214a11748b39169096208342f58235001601d4118924d0d1e5bca11ac45b07aa0024852844922c211548b184b322be08d40189668916718ac2ae8436846b116c1ea916909620024852844922c211548b1845d22ce08342f58079046208cc1e1855f046a0f2405e88b301b249a40f548b38b5a036a259c4710be90f0ead793c1086508d622d83d50892458422e916708aa458c8b484b10012429410680bd0aba157c11a84730bd602f42d585ad0f4e07ac1858644846b157c2ae85eb0c925c5c253924d0d2e16b411a87a7061607aa106c3c903c2079401a806f1116155c080801680130f5422d84b12066007c22a916308ba459c2249161041a12cc0378475111610d432485570b86435464191652e26017c1e1915f0056002441a968c8967116c1ea8213116612cc86a844922c211748b3862f2b5e1574444d5fd24f2560c13383568967116c22a83d522c611248b088b308e6119c259915f0056178c1df820d096240cc00f9169017a11748b3805f1c3a1a5c8769565106a222400483e301ce320c28c85571895387602f845b08aa0f548b1844922c222cc23984670966457c01585e3077e08342589033003e45a405e845d22ce43b4ab2827d106a20bc4448009103e0f8c0738c832b8214642ab8237099e184c8ab871b0d65312e35984ce9167116c22a83d522c612cc8af88b30892458432490d500be00ac1df820d096240cc00f9169017a11748b390ed2aca09f441a882f0c26002440f8c832b82155c11b975b2f224bc48ab48b387aa116c22491610c92435402f802b077e08342589033003e45a422a9163017a11748b3868f21da559413e8835105e002440f8c832b82155c11b84312f22455c9789894896708341ea845b096240cc00f916908aa458c05e845d22ce11248b08dc108e217a41f495bb21aa235428c80250016017c21997170a92155c6419165078600243e88611106a22cc94495652f8a12ca258c45b07aa45a422a91630892458462596410962457c23895bb001610ca445c06f08ea10ca258c3d508b6429422e845b07aa459c22a9163017a11248b084b10b565904bad8e1d22ca146cad790d5111610c42e19662911700ac2f1845b07aa119c1f1962511155a36ab290ecac830f5422d845522c611748b385ad0b5612c405e844922c2155c2ae855f0b2a590423884752d19590622d83d5017a587c8b2964122be146cb31d6632cd15a368af927f025602f494a966988063c5ab20d61f30a256ecb89814303d538763598e1c9897116c1ea8c4b22d1578e2ae979098970f5422d844922c2) (ReplayFast.packedGroup 6 0x205e1e283c707923f7c1fa8fd08d13265c1e583c9285a267c20e892d091e1a2440b920b1fcd205e0098d1f01291a2603c808112aa07fca6b4219925626648d488170d1226944968997091e3dcc7f589550f8a0e3c9608218a4170f141e383c9017e3f7c7e8869307ee3fb27f5c7c5132e24b40078013078a0f1c1e4818b01020254b4980bf13361a4c9c3894100a6011cbec4689902e24b44958999132e46a400983c90e5a347c4aa809503de02042c38363243e3fac403841d10ae1a24a68899e902f24b44958999132e0f141e383c90796259c4d2881703de07cc4aa89410a9a16744cf899b083a0f3c8f183db0d4626724b3c92d132e004c1e283c90b3e164c2cd8955012a267c4cd8081083a0f3c7e848178ae624ac4cc848f013a205c4aa8081243e20343f680c30092259a40bc573072a24ac4cc848f013a16a41e383cb0a9a267c20e943502ea23144648817114e04b4235852b2415487e0409590a4170f6c4ce51e7878a0f1c91083f9241546a64958997125a26644d08495001e0f142e383c7094e3dcc4d28d990c7a59e490f91fd00a60fdc9a8860b24713dce4cb892d00260f24a01975312aa02544cf80812ee915362ca854c9d9b23d43f780c49d970d8caa4492b8ce224aa4b1c98d0e5650b44cf492b878e0f240598486925324a4153829b125524a649482a112c5261e37a96c092f746a42088f30924f0f1c1e586a3827614aa10cc219002a003c1e283c72a8a347c493897b12ba550c02989390256011c35189871ea6138c766498789be136c762497baa8a1f1400983c5078e0f244bd82050b6a127c4ab809512b20f3c1ed8fcf23ce111c8f1497baa8a249c3e28015001e014c49c812b008e1a8c255895f29a225b60eb85b28d470f141e58ecb1ee613d47a8454d82fa534210cc95b0a9a075c0bd817d131e26e4351896d12f6519c4cd8651043125ee35193e31b3225b61e283c9017e269a351c0930a9a01e40bd898f03c2075c4989305133625ec244984713821ecc351836127c6270a351c6a328420a9c4b6497b8d460f1c1e49403289a12044e189bf135e0d84c1646a3878e0f2404d809d31bd15362a69305133515364d394d1137263fc9f1977913861ebcc80894703ea0e4c4c380790b4a0f241e5857b0d4624c468f89bf0c7a126c156931b247648bc4bd854d083a520c4d7867132095de668f8d98843318cc4e189a71b3215ecbbc8219135d261e1e383cb025e04c44c35905878e0f2404b8487135e10744d3489581662252c80c1f9024606fac7fc1ff038163b615e8cfc930f261c71589b6b1bf26bc44a897ab0e7171430482b2b08705dc08e81bead470cac1938ae489f70cd4b5141a189f60682af9c13b2be55b66c218bd089f700cc1e3982300ae029cc24813b2c1e13ec2fa560fa99e583c14b44fba78219c493196d909f614b22b1c7a70ac64adac33c7690ebe1e9ab9dc36324c15b661d0820103d654240389844acd311c4ad95279a4f2302c14e8a42834300cc0d08054abd31f1cb4f52b78d661332862d873141535069dd86a09a3f1f149e64c65a91a58d20d0c0330342015a3b1c2bd062913ee2f887011b710fc62a28a9c8343068401983c71a3d08d60c1973a834300cc1e3949707da17c40d080d12a560804c4d8d41263e16dc26284bf0f76168a0d0c03307da17c4b07949718ca57a4b2983c70342170c10087631c160f5427d98fe834300cc1f685f1292e583c63281a104020fc41ec83c7046a1d8e1cd82010f924c142d990c50ec61e9a11acbc3170e5b645dd82350f6219742489431114623b433f853f177a589c5e3863d1c1531962528c64a18b04ec10087a721b64de498698ed256d3196c6f95e930cd0686af481a131be1294c3341a187460804af4965300660f1c86281a1305212841ea949707da382c2e185f109f76404329962718ca4e920d0d0c507460aa41f8829b186e080401983c70342525c1f685c30be2626c98f853f274a13ecc7f8e0a834300cc1e381a0a18b00cc1e390c51a3f12840d0d739034250ac1e39267094202a410080332d161e5c3cc966926f2347a862c3a31c160804af48033078e525c1f6960f0b8617c41ea98ff3202194cb1387bb0b661d7c3d380bd079e43145f0590181aa034498f85c502760804c82950926f26404b1384ccb20b02f420699039d2a116c6bf590181aa034498f85c302760804a849379002e10c4c7685ab017d63fe2db87990f76194cc7f80e12cd250aac7fc0cd22c23fbac7ec3612a915b66b6c8bf4abd34eec1f8c3f1234257a273dc45b088639eaaf4c03300ae0cf401995e900ad57beaf7871cb1f71f0439255e9b1e662c406880d900660f1caf498f58942525aaf4d8b9027657a40b358f38be21bd46dc58f1881a02f2251c5590e850fc601998b1094658f41f898d5067a5712c76d0db0f4e060c98658df8cca603ac5bc75b0f4d62c61049340b0eb0bbc13c461f8c3e18843d3587397720a845c451b1953a0a944eb43b7a3620edac21c67525f60ab450556e9add20aac15489dea5b72f145da836117f10b5e54382a71965080e19982d704061e5496d58098552291ab88d711155d5f163c986bcaf4b1bdca97571f8f6e1c925a4c61f0c4a4f924b2d71f12ca2d241b28c8092cb0d7c4b25771a99e5c5cbb8579185520a9c52d52fb94864bec5dc5669827e))))) (q (q (q (ReplayFast.packedGroup 6 0x3f0a4d2c92b2d1612bc4be893329de271a4d0c4d1031600541e285c707960d7c1b2899113961cdc36f85ef254e04ac19e899f8c1e1c8a4cec3c50796266e6f28fd509ae3f724ccc4d909de46ea4cbd1f10a36478a4c6c3c5078e0f2c8dd851b2369262e1e383cb1f8a146c7e44985a62261024bac3c707920f2c8e2851b2399259e00a800f0026250a4b1c41d25b924f61e383cb124e261c715893d0a8a262a4aac53f129d25064e08545128d24dea16898e925b07c40b9819a92471cac3d7875692332464439967292031bdca964845a9e60d2a365c5db0d4e392442589010d95207e37b830e84470be47248845103e088a418c0ed05770d1415d8831262d205e09385148c7705ec1a9463791fa11042dad27514d512e62d385a5097116861e583c5095b049c28844a58f864be223fc08727c911a63e183b288cb0af4187830d0f3652f21eec79b0f261c821ddc7b72db5088e2f18222871f1e6c3ba415387f23f8203ec153134a020c4cf8465132e08241e383c907ba0eec0a989a50106267c2328997043225d41e383c90912129425089a113321974050841d28d62294451889b11da0e3c4aa857d00fa1a24319877f08be19fc1e783f71336166c90a438f8776054c4d28083133e265c10c89750b3e0df44c696af071e16821ddc46500f2024c0a989a50106267c4cb89550afa054c4d28083133e11944cb8209078e0f241dd83ddae565eb44cc83dd13350eee0a989a50106267c23289970f7608644ba848909422664a35841d114a226c23184610c660f3c1dd859b133511960a989a508ca004c9f1809488cb24b40a989a508fe11942cf846888cb08642328937078a0f2425645a18aea5dcc4cd447f82a62694041899f0432119449b83c9079611fc7d1854b1f4d12b6a30899688ff11fc10c8465126e3ea223fc153134a020c4cf85a50432119449b89a112ea24b404d83990ae6167c2cd899712aa266c24d81ef02e6031ca4187e70fd212b441c88bf10122674981819d159204cc128835d131a5fac4c24469932e02044aa446588ca054c4d284af12ce2662232c46502a6269432893c688cb054c4d28013012a0e3c32885b5133616841efc6e30ef5054e0a983df12aa15344cf84650e8a08644ba83c5078e0f2c4cb84690af616744cd8637134236643d6865d0c7a11fc31d84a1248224dc35f84b1079e5a2231dc9a10f5a08644ba83c5078e0f247f7972b00f224b449b948e88ff11fc4cb463787be2554234859d133616d64cb854d0b6a267a0a9c3df12aa15344cf899708d216744cd81530b6b12bc23fc99907bb10741ee415387be2554234859d132e1d144d08d990c7a266c1ef8955078a0f241e58cf5248206dc17581232d0e054c4a04469932e0f7c4aa874508d2347c4d08d990c7a4f1c03c848907be25542a6899f0af608644ba83c9245e10744cc84af0942268449689370f5a181c8f38ecc88d30f7c4aa854d133e265c2bd81ff0e8a0f1c1e485b5289a1e5c4d08d9908fe18f49108999246e11a491744ad825a48ea232c3c907961cb44b143df8e8a0f7c6cc84652a7a24b2232c3cb07921d141ef8d99095e266431b942d131a08644ba80a10c66265c2c381ef0102123c90f8807101a228c3f6889d2862030c1fc846487bf265c10c8975078e0f241e583df06c62634a168637133212bc4d094ef095a24b231bc99f132e161c10c897508ce107496e88c5114e5c6ca3543df932e062c00983c507920f7c4d086371fde54f404a4637843225d425789990142265c2c3818b00260f141e383c907961224252892d012a07bc04080bf102e10744cf942d0b2226344cd921f079e20347e787ed0806030a257c3c70792199424f847e87bf08644ba83c7079253bc49683df133212b6250972a87bf08644ba863d0cba1eb42c383c90796505c246899f285a263493b8917122a22a44789431080219fa10cc3c5078e0f241e5892b04324ff41ef81c5133225544d293e113421eb425784ad131a265c6cc85870c7a505c930899f04a246a49f285912d56266c4ce83cf07b647aa256c4af07be08649fe81c5134a4f844d0892b1332255400a800f00260f241e5942d095a267a257c21927fa0f7c0e289a512aa029c1ae8363131a507c12c82910f3a0d5415e935c895b505c72b43df8432071410c87bb041216cc4958999132e020c4cf841d0b36266c1eec99713320f141e383c907960f3c8f183db133a1504295813b12810eee1e283c707924f1cc0f91f3242a03541fc8f628107164c7b9407d92460eec1e283c707920f2c9e3859b0b26266c4cf83cf083a478c8fb91f11fa20f7c1ee86370c7612b4257808300fa4cd29fed3e327c2366410c81c50a9a267c4d293e1134224ac4cc83c5078e0f244cb863d083a20bc90c83f723ed4f869f08218a78f0f141e480bf132d4c6e155809d0cb651f210ccb7f043148ee1e383cb0a5548e61e283cb02521442905c3c507961b8428751a987920f2ca68856903c21e749264feb81ba01249e34fe78fde03227b9c3c9079656d210cc2190cce46a2344d3fd290223ca10cc92b133224b41e483cb132e08644c6942d133e10743448817010225540ff837902f60964a7f82db06a51a264958999235208644c68689132e0f2c1e4942d133e107400983c5078e0254a0e859d2f1a07944cd879b0a62267425583cf23e1) (ReplayFast.packedGroup 6 0xfd441789af127644ca40bc817001e08647f48533131a269a40bc9ab001e14e410c400f801e062c4b0400f85c6205cb6087950026025497c83c7079614ac0ec89271c56261c0f287a10b9a005400783c50b6e54f406a9615124a50741669657132a151449c893d128524964c39615078a25c4bd1481784e60b8a10cc929102e08644be807d05c615cc00992ed0f9226a404a84892a7a4bf497c89c71b32272c1ae83710f5a18f432e8991126a552497f867e902f17342e585c7124a252440b892f12b624ca497c817124a00541e283cb125e272c2cd89b70256259a497c95d06ca1ebc2e585c70b9a24944a481f505c624bc499c541136d24be4ae8079002616444d48095138a54f484c9572902f172c2e385cd124a25244e48543136e166c2ce881713952496492895d125316744aa89b6924b0b8c0c58925139208141e283cb12de0c9c49483330272059c09382f3136e24ae85784ed09aa469a494c27304d225bc00785c707920f2c4c48233125225f4541829b042a0b4484d90972142427c84a88318d5220c2494c0132c760252492c00f0026171c19e935130fa262404a8269019e25bc1198291150625f248cc1f91d99146e0ef8166876b02a424342e385c616742cd8591076a146c48c8927131625744e589a9138a01f41b28fd114d624ca48cc51b076a16442cd859d0b9a172c1e285c707920f2c48c851505ce4c1c03e89251252261c3e08721129225744d489c5134a1bdc1b289b11312107418d91789253166c1da83cb078a246428a82e70a364c1c492807d0b3a172c1e383c9102e38ac295897f13460794b43865304d654f44b093c306ca24a487c4925939625444c3854513a524662cd86bf0dc20b74174891913a615144a849198a364c1c03e83b50b2216742b983c5078e0f241e587af102e38acb60852b13461e6c0ef835712fe5a1c31989931232258240bc5cd0b96171c4a4895d1f92272228dc3c507960bbc1768514876b24941da83c507960bbc40b43b5924a16442cd83b512ea263429c89aa876b254c49282050a3626b41b2807d0f920ce41da451b92a6249410285cb0a36194c257892f28ce24ac03e836513690b8e1718925128226744c189a70a3625d449b876d0b8e14e44e0833d133f19444cf493783160f241e589c30b460d8c49b49839282260c171499d92820b8c4a98983934e09d428d49418a660b8e4a08927136e14fc4e4895512ba0b8c493835d1342260a4aac00f078a0f1c1e4854d133a27144d484af2a7a0f3c4d8841d23c6100c02a8f4c928317342e585c71282261c7b989b69283250429f895513912b263d7986c93271d4c396872b1325265e20991e893070cfc03e494d8f6a0a8c343493b855a0a9410c807d1276571c4c1451b878a0f1c1e5851b129a256422489971fa9146e1e383cb1296395c2218ff70a363f924d9c533134d26be498968b135d265e28d8fce92bf26d431e89b292b30f141e383c90796265a4a6c45b08823e9a4a5c3c5078e0f2c902851b23d524d61e283c7081a5a22497c925040a172c1e283c7079212bc3e2953d0b6e24bc29983db1262166c2c88935083a3e9c8f1845b081a395cab19216928b26bc2ce8958927f257c2ce89b89257123c1e283c7031602047d3841d1372166c1ed893f1f9e3f84220840d1fca1a4c7f14925878e0f2449584af2a7a251c2ce85911fd214ec49c894b128a24941ed841d01023f7a495c53915921f044a3859d0b3616446cc8fe90a76253449c8951129618f472b841d128a24acb45893b29de24924a3c53b0a66251a7f4c015001e004c29d89429f4f0f1c1e483cb1fbe146c7f4493f92be273c49f89cc959314ec4a7497f924e005400780131286261c2a289aa927f53bca1e821912fd24f60c583c72d821e841e483cb0a56079424381df0f3615c449e83970dce249c4c38573002a0f144a7894b128a25343d8865b2da624fc1ab835d282e25442cd876f128e04ac9534961924e261c4aa89610a8a24e42ce894692c327042ce896092ab1504493898712a926769f189cb135217342e583c50b8e0f2c4e38d990c7a3e9c67a42e385c654f449989a901020f3c4ce42e3935226dc29f89c926a21f042e583cf23525a2c4d8899d05c6494c5648653083a020c4e242e3936e14fc4e483c50b8e0f2c8db92a705c6267a8dbc9c7136e0f141e582f10ede272c6cc863d19e926761e283cb133a3f0c7ea82f109b23e328d4c3cf0a7e27243e083c51266129c04089a5133a3f0c3b789caa13318f44e34fd19352272c1e283c92a7a271c6cc94171fde12844d84fc986ca07c43d98573065259cc2c8887110d626a44e2880f10ce23ac0b9819d25ba1124a704fa782463dce2a089489ec7476426a91c295930f141e483cb239a13548db49678dbe4a9a4adc1290dc24da24a9cac912a64f8c4abc53312b5254e56489530a66270a4a9c5390a76254c4b389ab12ae081419e81231d9b42649b04953959214ec2e683c50796254c4b089c10dca253c09192a692a725d4564853b07920f2c76689390b460cfca16807d06c2254a766c97503fe14cc4a3833f00fa0d844c7812329fd26e629989b89caf0f1c1e483cb1cad2b262ce8ac90a7624e272bd2290a364862564c98d0a7225824c6c3c507961b8440b498b86724c1a4bac9751316110c4c64a6b81020f141e38fc507ea)) (q (ReplayFast.packedGroup 6 0x59bcb395249abf21b7497890b72bf548eeb29927b0be948e62f585e9007e005a91bc95d0e720622917c7350ee948a63d6863d29c1488e3d087970e3d48862c885b303b253a238bc5eb0e2e4a24c41862d0b9d48662f5860e904717b4c27402b8bc600ac13e83e310465702007c00f2ca1485e0079872a42b003ca694c43801e310a106c00f0419482e00798bc8da7003c3695205801e631a676c00f19d91ce600787389983003c66042b3801e0aca0c0c00f030133de0078cf68cef003c33b5201801e61128fcc00f290d47ce007979ea3e3003ca0c51e7801e62028ecc00f2bed474e0079432a39f003cc4c51cd801e627a8dbc00f2eb946a600797b0a34f003cbd95189801e5daa36bc00f0dad45e6007971ca26f003cb775133801e580a871c00f26f142de007962ca16b003ca924179801e05e2857c00f2975427e007952aa133003ca8a5097801e510a08dc00f023542560079328a10f003ca545081801e50aa824c00f2729400600793709fef003c95e4ff1801e4cf23bec00f0ef93fa600792f282db003c0b64fe5801e4b7a7f0c00f24d13f5600792669fa3003c9354017801e005a2e7c00f0b9d08662bd865b0c7a1eb43958219122e1d4a7e4c59529c53e9e32483c32e4262327bbc6b70ab2133a7b9c74b0b711f86943874b0fc21f9446e88e90d9a3d862df92649ebb112422d90b6938f1eb44e3493f855a24fa4aac4e912a9258e2bd89629d9b1ebcc7e494d8cba2532744c37b28b93a1e1b294b89d0b1cd4a854e83855a61ea740c1f7313939c604e93fa921b2434c254e65866a63b272bc5db2a2d1f0e09b92b88eab1f0c3aa4e4f83ee61aa67dc13d19f538de37898609b43073c6d04df3839e37ca707c1cf1c9d352e0e78d4a9ba7073c7424dd1839e3a0a6ccc1cf1c1d35e60e78dd0951f073c6bc4a83839e3a1a535c1cf1ce1274e0e78e8093a3073c74449cf839e39924e6c00f2715272e1cb964a93931714b8249c7854a523a4e2c3a3151d270e0f693f09383083c9b542c98df60b224dfc1772e8526e69e092e4936f00247d849b383ee1f9c3f6883910de246c3c089b2936b011406049b385420eba4d8c6f52bf126be3dd945e935b1f14b2349ab8f8a4b02428c1cf1c6d0a0e375812f073216940ba81d52c9621441418300935311147a949a789a213324d2c8a92861268e09d985a93430274c36499d8c0626560fa8325128924fe0fb87b5127d264e193860112891a2620e8688932315cc68f498f8e6a1dda4c6c1f3008a055a4c4c1ed27a201f24c3c2092c4d260e4c184d509b2410a4c1d04909de46224bfc7b330d925f6007820112ea013ca92942b293925d600780df273a0294a15497183fe16740de496f801e5e224b3d6012c7519b6007866c92c319c4b8b495f836e63a24acc6f30bed0ea63d795d10751255e4ac8957080e3d724aec00f0e761cfcc4c495baf923c943548f7692b3255c7a583fb1e9d255e2018415081e47924aac4ed09ae4802269c4e909ce134c9034953893e4d424a8d16530a5253e7d1911f08b644ea4a5d5b11293537cc048a0e928f4becbc896d8928b1ed4ae94943add25c424a0c49b091a278a49fd42530d524f6023986c927710148c149398f7e4e8249bcf2b07ee3cca49ac3f908224652342c65d210e1a12499c7c3265d24c643a943b123524be3ce87769253104487149278dee0c4a492c21308c9205e39b837b26c9173692e8fba8b97453493991368b8f1e6c3bb45a1a65a1e2c04a4569a0023fc48fc84491fb914c61ca87b10a61004e2d480128a9b473c8e991c1087e4772298c65b2da512be3d08530895b025413c43cba102138482f43c9810e22221e3c7bb270d0f1645688f92f7d0dd60fd80932ff10b8e155947c843322a4433848d083a42d49fa408386ea533203ec36326fd004e32f8dd2801f0f1c1e580130a56076400796c1002b1e542d94013801e004cc5580150026249400785a0802b004c00783c50796005425689b6802b00544ae8013001e17341e483cb09a2538c10285b300fa611c3d487930f7607c44e4856913961b944e283650b0a1b0cbe89412802b003ca9380132f7a003c1e283cb024a1442009c00f0b9a172c2e3801312920054a9392391392150c4db4015801e0f141e580150a1e0bcc2884015802625742e585c70b9a25240078015078a0f2c4db812b0212492483184d320c1004e00780132416251a009c53b0a72253a007c2e3010654f400984af001d004e009859d0129003e00789b3043112be00782190a66020ca9e87c5095e0b8c03c8013012a062c0dc81b50b3a1534a009467127e2514498848900fa107404e83db03ee2564235840f2d4d020e0078219078e205c0419615124a166c6cc853913a2274c31e894b126a0fd491149258a7260e2041c817001e08641718013078a0f1c3e080830b3616442ce8d99012a62c4b4580d5124e24944e789cd07b618f4b328f60924f36641e283c712be252cb32966a924b0f1c1e4841d12b20f6c49440838f82205c007821905c601e42b98013078e0f244a39351124a02544ab80b701aa571c03e81f1124e26fc4d787b507b6020c4dc841d12b224a62078f5a81070f241e5942d0106263ca6d89c2924f003c2998218924b003c10c8533102e4f8c6cc800f043215340c5893f0a761f0438283c7137e270c31e894b126a) (q (ReplayFast.packedGroup 6 0x59a859c029004e42cabdec4351fdd52f6a5e9500a4ab44342078f029f8f49547e357b3a42e54dc34d871f0cc24d62bd8c701028a0c4c168821ea4ab112492a57ada2fe3ecc22d9174af43087cbcfc5f529a95e5e09383d297532ea45e3831d17f15e4e88b8f0308224432bc8c1450e021d8a7bbcf770a292a6e5488a9aaf1b0f54bdc57898f721dd2bbcd5372b89003e007808a9f4710f422784391f455dd62099126aee705440aa8ebcaed70cac1918a04ac4b570418855d183ca589274fce9f2ba15d760f28305052d5d4e02389f0ae87011c50b54e5a9ca4a0a43fc4f910fd148629087a6ae5b18c42e7572badca0592847d5c9211d5c76035848698d305cc634571bb1061acc28a57118f824f4ab82c6af29395bbe3d087970e4157ee2f49896a58b0e743d392c52bf55ba63d181e70a5d5b663188cc082f305e47ab84071edd05e6207841523f9034e3cd96d8819b03340698179011a56e2b6dd1e70e395b6631895c0adab3f440f556d38f721a6ab60c1dd03d2036ab59d2bd07dd5ab6927822cad57035c06781eaad4f57043d3569987420a4c92680352c595a2601a8232aa17002ca85567d82360592b3cd2bd07d559ae18982cf062959962e2933eacbf4d64045565d8f6e6292b28c3a10f4e0a5cae085f3046558feb1f89d6ac97199c1d087bf23ce1e9a75bceab081a3adab1fc31b140958e618d8ba8ac5b4d34119561594321b0c50b560b89ea420ab01d08309f22e9a2aac57d0aa957ee39d85cea64b51b437e85ce9fc73f8c7e784011fb13f8e2068fe29d3f4c940a88e9eabef424483384111da13fe627184f91ff1575ea84933eaba73e347cb84e11f2157469928ea6a0ef5cb483b4f959f1a3e542208f8eab9313bc27884eb241941ae41183ec9d8f3b1c8328ecf07f241aa763d5c908220fdc76355c99d8a101482d55c18dfe1bec2e755b99faa07aa8e3c66f0cd61b4c0454ead8c561e9a3b5d7970832100475647618ec21dac3d343ffa38e0ffc79d83f31e710ffe1ff840b2369058e0ed81e527e6058aa97cfe52a2d45de0aa952e8a4f3c9c8ba83f922ed00ee01d8526aa935524387870d23c156d60fc81baab631e643d2869aa1b343648df8401236943661fa840d23913bbeaeb811292534364ad889291ddd56c61fb83f91df1568eb32967cab1f479c38f5587afba3ef2a31c3b10766076ca315549a3021c248be5545a46a58e2a9dd5170f365c7a8ecc1e103b647640dd55318f72469c34d552f82a23b0aa95d7931e4d5496109810b0d6a0c2430f85ceaa2f1b7c3db8774aa2b08cc8fc8fe103d5542e0069200a9e70784a70c1db037d537e3cd87930e3d536e0da81ab03d5535e52e8a550d86297a0a3c14703d5534e0fc90daa38f471c79f83f923713fa68f38fe8876f1ef41db54d18eca620aa66c16102b65c52a5ec20101c152ee8f395c4a9731d2c3a8911aa9533f943b952a19faa4a82923d865248e184aa52c2610c610e463ca87a10d3d032e1c896990195528e49383130bce182a075c0e901d5527637a96c2a91f1b4c9fd548785520a7c60c54818c26571c4a84b8f85422e3a075d5870ace1f72000c0eb0322007cadc8000a8fb502caf885e70c2148de006800b0c1248daa2fc61b2b455176c0a83ae936726cc738456f8e7215ba608c29d054e3042952c6190782175c35292ab2549513630898952c3e0e74132495d873a25743d35443830650ee0bf80168a4f149ca52542b82b20574b8a942b012a068c99d443d9f42448421e911ea8735e64c0797b4a3df47bca1bd7a1227610e489454358cba0a94bcd49b3863208544d9543383b650e2a16c39f027207aa9f9c11913991cf66609512885310a439e9907090d4ec6a7093f3276150aeb8a9097012900562c8801529d150963dd9436a84314842ac855b28331e9c95e9828a8071614a015413acba0c9cb2f498b840a04ec0b3436f86de262a844c1a303d5420e8419413211213cc830541389b613748345083a106423a984d30907d91ab637294130d561ab434786970f4d504ec1d86e4a8071eacb59444b82e21cb4225538183e20d7cc86938094930a6c14e8a48a7fb1accb1f53fba3ce1c829f8d2bd07d94f8616085cea7bf194434d4d158062501a677cd15083a33ba9e8c5c50c1d4f1e2f188d6a73b2b6c583836115a104360c8810ca72b4a4c43b80e501d21a9cb1885db252621fc43d83232b1d4e2e11b83a512e54e1e2e1940890ff4a4c011887e98bb0c9c62e537f801601529bcc4cd0d5e1cc43bb4899873a1eec39b88228aab05cc20e84611132228c45f846d0f0a15527fac67107423fd29b8c7b929454dae9ac87209523572454883611525141e1728506a6d3002c038805102c2603223dc2ef08f54d7609398eaa6b31b542e7533d8f7219448bc869ea65f594ca6a532d8d4e175c3a6861b0d9a23e493a80e5000d1f4e2ed84f308ae1d2c3e98902a653237427686cca6230814a4646078f5a18f430352ff8dea1c8297dc63d2fa54be63e0953aa43f07bc2c3921ea4df36dc440926ea5e702049654fe387ea3f8a972d6ad12c54b7e32e8944a5bb3f540b252bd8076582a95cc08125b14a1e0c3874106e65b52935c1870e8254c42658356a4d307e49ac81baa4cf1bdc1dd52658162005a483c33327bd0d6e1ad81eb051a241a930c0911fa14926924952ea4a7) (ReplayFast.packedGroup 6 0xc7c56d40019f3e408c87c8001220560c6c9b859704ea0bd4af08c5900ae00bc493803312660164bcc983132ba4d8c6c58d5f0d7659fc06c59378b2e09d4af08c5900ae00bc493803304d6616cc9b596b891265a695d996797122ee45e88aa52bb62e722cbc2e930323e9402b8033005e0f5417391310c1e170c2e295fb2062165c574853b1985659688683f5221d165e28a8517099e165c3295963975e2ef41b08be4b2c32ef45f283651641657e4448e0aa1431b5491144e3a006427427190a0afcf4aecbf3595d990e2b145e55767b2ba5d9aca9c26b32a562763db989cb2bb13b42749124968f2d1c5bb836116a1656e0ee81baa2af30746638c87189e576c5744c5996fe3162542ca8522ad606ec0d91070e12442a61bc2a517052a1e543829f055628b2543ca87053a30e2542ca85053e0aac5154a85986e0a745425157a2ae2fd2cacd1330909655e84a8296b2ab3e8400f9024b2a7382c5a4cb4927ca65460438652b07b60647f095e1307a4802ca7c32917e96536a7590aeb297180c2ff8bc4b293326414d8b34b27b326414f8b2e8ec7484427b920886af0af41ab879b0ec564866648bcb0c02331a62ccfa50c260f5402c993d1f4a09ac62c8911257e58ec705954da1f6103488352bfaa9a00c4aa580a705293166b65827504d60164c9e8fa52bc259ecb1d846518b2382c88390f9257e6484ca3c7952581651611385ceb28757048e959419fc20c32c9fd28d2eb24cbac9ec34100b20b9cc9f82e907aa64f2c9fc209073e1eecb13808727a631643809866b27b3e9416886530b922d24997981932773164c9cc5170a2a1644267592198ea604c3009810b213187c32944cb89a2132a7d1c6b51f4549b647e926d1b6d1bfe37d86ff239a54dac56c2bd06a961660ec81ba92bb1efc4ae49b3854e26ca342c48d0d093fae1558feaabb707d4aed5435893a50d2914c57b24511f3e33087cea9bb1ed4a6e51358b0e44d269bc4f930b127262e489c88e77648469b46698e766422214c66908514f7624a93dcb0af192c2e7534d84264d32b97c5f30f4d0a0e3978282930b07bc4c244b18f5a12c2531c1ed14c51a16151868480270e640094feb893a3faa856c3a12159576e32e95daa7931ec49e44931854224c231bc5d90c6d1f3e3e287cead7f03f4c5654dd8c065cbaa5fc2ab30ad49e61b194dca26b0d8ca5f4fa5aa7a01627d1d1cd200217da10dcc0b04362ee221ecfa3087a44d42218fa4a18b49e486251a38656293a8cbd299044e5afa21cc439089a465a21cd19d0872468aae4c1290129423e273908ea127572484952a183f24d9c95059378a2a0bd46af95cb25d1317662e8c470642327a9b4d2a101291f1e3e3932a80db01b49b4508f89da423ac9ad3f32ba164c69c79930b267145428b8599099d64c65de8a0f05422e32c8ed37f012962de35898b6a7b32f045c38bab27b22eeab05c7390b454aee95d991ca40f3f841884d978f7e1a3c91b87a68c83365c32044df89be582c90353d989165aba8a0d1411f5a4f647d25141b262448422d9140b26311542279128b25f0ca458d592d801608c2c95cbe3177a0ca455459299e86445412391daac73100c8c14453a33e58e42298fb4b24f1acc296561197c658445de5925a3e2648e1c69516a33311048cc5921821608f411b8d309a6f042c6ef82391a6d647e34f866126d52e865d08aa8a6d718243df936aa97b52f47f7591d95ae0c64561591b9c02116c6b24ac5864a0c6456259198f7e1c82a5ed161297a10d2c8bc55d2b99645630486910c9a4dae8f3936a8e3f1efc38f59138c9a52ea76bcb5706422cea5dbcf2908b63cd2120ced704812c6609d8b1929092cb65db8b2cb223440487d844f1f3d2c663d1980c92e725cc58c590f97562e6418e8bb4ac73467c8c54c4d989a2b92604d63915652ede14d836506be3022596c29b165a0d8459c497392e60d941af8bb696332cac58c8b1ab21b0b0c1a95909858a0d52a23c3610f5e511ac76d8ed2fc1641e789840f225539a60d08e68b20b3f44296572da0025cb29b2d1f10e324d92c7fd8fd1d5e110475c58fd88b6110c7b3560386c630029bec2012852591405180a52cf92e9e5d3960326fa420ac77d509210163b604782e725b963ae05e840d1bf93dde7bb8516afc30804bf0565f8f7e597a8f9d1f32e49597eb2f869ab1bf0ad41a558c78e7240043d3579faf3e59ea06cc0d901a207aa992d3250f4d62f68f892f0a42f1efc90b57e185ce5f82c5bc6af0201627e33397f6b13b479cc5b96dab0136024896589980e610cac47d24f046162360f883aeb103047400b559fab3e4a8ab6cc79b2db161ee08c8016b0e73d142008f3ab0d705fc85a565f8cc2198cb2f58618d624002c29c84b11d1613ec0c812ab097084c117934d82164d32a8fd6132ca6547c1f4532fa65e087ac22cfe90c2161060ef80771fc1132e26592a6b0730604c774c4d978e0c7c6264ba1977a0c6c5d0582da4fe04aa0a3d33b028d607610a828ab0170af4b5e521d8f665e124cbd8830dc90fee90e980b07f6265ac06d88f312e173a8cfd81d233e113c7dd58078cce601a896d12d07ea4482c04c40707f64472bfecb29162e0c7458d57ebaffa0c4abeed27f2a121452beccfe11faa0d02be8c5c50dc93ac6195832516ad054e7e981531d615f267ea801724fe)))) (q (q (ReplayFast.packedGroup 6 0x25943008b4a98ff2d1c1b2835f18fd60366448ad70a7a323a71bce370bda6272bf6d1c3237713b426b91baa0a713bc26a9052af6f2d2c5ab57a9832e06448315799a61a208abbad5af24f515460b9855080af077cc2c400180ae000402c80d5316146c628b91b10a29015e1ea8059000254f43098057006603541fd564f862e249c56255e18dc2145aa80c1b3035207aa069c7a101a52aee1c0809490835fb44208abb05362b8292ec7390f4d420e33185f6974f471c44444df974e420c27b84de9cb71f0472d4fb78a8214cc555484185525eda157c841055d173692e85cd307a10fc7db5077b28a63527cacf9520ee112422d905ca97b259c21852bfa57e58ea9f7d7a917a217fc5e951b18ab6133a8b3c967086d44fe5778ccf0a7a336a890c649129d32662ca9526929f32644a746278c4e18ac9788d20a1175bbcb674eada3622aba3b1d64f21161d8a62cd0fb09de408a56ed1670a2d259e3138eac898b131441f47e189ee1f82264c557099110f6caa802300423e1a186c30d2eea4482186c407081a44fa045d3ef301900061ea80011f4a0164a809819087a068404580572bc2427c017830d12ce316456e99372de6479ca5e87c12f3261d4a9655639ad6116c71454bdb1ee52f256ecfa5011601641869865087a5404c0c95e1213e259c02b802f03421c8cc2d82ef05e61b5456e51958cf2596262ccfa501160164186843d2a026064af0909f12ce015c01781a12ac609d4c328c590ca617248ca583da4ba3ed28cac72330b60bcc56ec6e122a64cfc4c190d90a8214cc1d28adc98b31b7c3db864f2b1d259e90096f318b10c364b38fa50c26015c017981900b25784045843d0342543c18689112307460c8c683f523290c36a8797b1061a5aec16d82dd3275259eaf0808b2a02016400081c5307a259cb1d891104d65a1aca4c54122a551860b68722a7272eac1518b84a30710042069182811710f40d098192a023e9417482e700ae00bc9c9833b01161f04c2d993b0b8a172430796da81174804b79808aa727015c01798192bc20ba49c98b7f06814e4e17397b1272651827cdcf5d1f356516302994b196164eec9c933f254e454ac6ad94b1785422eb27908b09ea4912a30d939161510f6a80805900023e9421e94611932253cabd8c99129e44c4c9b84a10869512e3c2944aa8c364eca308fa531aa558c898593d8f6e563aab1d93728de194aa30d461000232644a7950105c20b44af08fad2705518602c843d2a02518425095b2a8c3635402c843d00023e94a30993b22621c54c9b95632cc6359405e84431bd964eec6a8fa50c2644c2abdc4712af658d2c79c7c10e3910f6a80805900023e948a0843d2b66188cc6a995131ed5ba6b749324ad4f0e7cb534acb864a0c6456553a7a74e5962a37c6df274b1edc9fd4fadaee22db264ccc9928de3eb271bce371fe1326622093a4967f2cfc5a88a9716e6576c5994933926664f41548c98acc7021cc33554da67e4a9a974c5a325d214529d2c4491f414e569d28c869813302462652bb9b1e3774850c4f9272936b612e99449b471bdc84c4c59a4024284cab4ba1975a2ee41b08bd492032404557994f178524066d68da280030f545d0966317423e9400096f32c9a3164b26954c800363cc7d280011742240495d59378b86183a480c0591c160e849f28889277a1c5c48052bbb1e64aec02c80d11f4a00045d0932100b2382c9f2950b04ba1f04b2858f3800231667d28c590a8a323c66d82a917a55f3e32493e480035f3c0008ba1257663ccc9b8fa50c26015caf0802f0c1e616c49386f32a5a1b8456285410a662baac9bcfa5234163ce02c80b71f3e43ec01098f307ea43f2c79cf9f221258f468e846730634a2c87f57cf974244c4aa698f331f55536b65954ca79f4d64b7752bba5761e5c9e78058a5774aec5d09663aa1e016295dcfa52a02606495d8057006660229d2c2a9198d2e861748ba098b32bbc56b82a915492e867d28c590676598c02c95e117425bcccaf5153a74a5f3a879cfab205a454c879912703221d3469b566380020b8413c8c59066a3e94b3187150e364ef48d083d530120164a8080572de6183c01788890b865e66132839d0f4e0d4406c566387aa63548984b6dab5e2db4ac14c5987aa015c01798192bc20b9c1748b7f06825ec49c9993a926765245aa40858a5e14a409f82b080033e9462c8059000202144999952a74f0a8c5c1831b15392e7e5538b9f06362eea2cbc597178d4aee9008e0a988f2a841b08ab29743382c04588888b2f0a8c5cb40eb977e14ec551408598b20cec00080591f4a654a000c059016e31647d28597126609ac02b95e1274e0094019802f124e000436f86e105e60b741e9808501d619b6acc860e81d718cccb59798810b3e7c87e90c7204643ec8748021077e03aa000c3d52bc2165c62c8057005e249c13593a700b224cc3828fa500020b6c5d0984f0cda0214244863332d1021605b8ddf221643ec04280d909e6069c8824ba180020b6caf0859718b2015c017892704d64e9c02c9819213e24cc05b87050c663e9426880852576598c2449966810b3e7c863910b21f643a402f85db0042555c04287df11f50006af0859718b2015c017892704d609d44998059016e60647d282f5326e60c430785c5059a572cbac936300022b165d08ac5188e) (q (ReplayFast.packedGroup 6 0x387c50551a3a3465dca8d6c5410a7e2bc28d5d53d2189467629c8bcca333400434f518fab0609e255fd1ad23661d3c8d5462d8c5a0c9418f8c3c8c5b2b3418c8abe869f0d3c316509b8de665aa82ad055029a3d0a76fd63f14113b7688d91190e96445276dd09b047a3c0a1f9d7b91db6090c11b8edf07e63b728c2c4df158916d62da9564a26f3eac2088ea2a1570194b8e5047a1f6411c7804f99af323e6422790aa9f333a9c11c8f989f5b01d47d65101941227c41b28a18a08f102c8804b3b976e3a9a4e2c9c516762a4c1918b569277463449d8f289f7f186ca384fb783ca610262fc6b531060bd22b7c56f18be116422d91aa98bf3efc22b8fba924f317c49384572331047e08f81a3257a005a62fd18f235610fc8ce422184425c64a9b8c5f0426042c7db9313208d3ede7db82212a6e5714b8c8c5f0f8a0ee4682869b269a244433093e12dcd411e3e282051a0a65da62fc2212a7a54dcae2904702d24ddc3e3940b25063edc09397a318be64c284ec2a1063a2e0a62fc53f0a6658a45f58c5f194d411e11095372b8a1f141dc8fb712220c3c16082b29f6f08846044c5f98ba0c64193853318bd0f7e2cd83de989b02448e94c0998124634623c4191e5130262068a9b881e3cca493d18b088a46123e7d715012915be8c7918b08ba3ed2217cc47154508861ea82210c12427460482210f8a54f41dc856f085e16ccc5581d903b6249cb2792832fce5b8c1e78acb1db6160489285410c63661c4eb442f8ade08843e7931302d24ddc102935102d61a3c09b82f32a5a0f748f38123226e17bc2d182630c6210bc03b47cf8f9e15bc60482210f8a66241dc8ac52fce0f3c76d8fb68f9f15bc1dc8c09044218243e286f5318e59eca968ac52e0a4dac36a868f093e16b492e97e7153652741e780bd284115be11086090f8a523c2e487cf2d9a140462685b303ae07640ed803f0dc2578428780f5002e133c217856e989b1f1411086092a7a523c10696cd0cc21a7c3e785c90b5a164482395592d4a049c3e282210c1230241dc953d291e0834b6685c90b22411caac86610d3e16b43e796a52a5a1bdc2cd850125823134bf38acb2cce65ac13180950ad21d341768fc6a08f1b841104c0987aa088430487c5208e084ca57810b0d1e606438b988327123024c3081e505ba33f2823c221181208349b54c09877254f482399071812127c110991f0a0258e2c8fc49f0d1e18243e2953d0dea5274a9686af239e497454d991f0e7216cc0ee9288a4bb1bd4c2d969503ce4972c8fc3ed1536002c2ab8595012a5a1ac83c7c52582302424f83b904421824a9e90472c720fa41f686f52442002cab484332d0d302611087c5323d08861ea8220971f2e3c5df4221b31a30241d08667320e4c4c9bb820503d608849415907a6e60ee4488829719f62732604d98d077254f46049629262605a49bb996d040a50b4c4e8c57024e0bccc2e97450e1a14fcc989906b0bb3b6c1e78c5c98134dcc1dc998d12221f14c2e868f331e625430896a72b820c3c18982bd03b230242d9598f9222346c5854c09ac4e3022cc6c6110bd258e2cc5c5e90bce57ecb4a85292dd207642ac85b2a08f4314823592b96ba321c1af8c70b24f57ec2e78cc1324d4876040921caf9b64acbe68adb0656327acbfc6b3098d468ecbf8325234565fe4ef832713d96536333994cb0c336b49e1585584c25d8a84ec213295e042c347981932de1c4c9c482dd30aa5b9a76dd09d046e090c76d509d9e0a08f484e54afa42e1efca5783910d3e4ce4b7398610e4160663df83dd0e4262948f3997f045d5c1690b87bf0d3e4a14b829000ac736064b1c8f28b3131bdc40f82dd0e41661e55182a115396176b3d839112ae0c4c2f4985cb30b0f544ab5983823a1df2cc0cbc505422e52318c06b04c618c2c2ac66729d66152cbfc25d27111b26a6a86c8b0ab426400890aeb043199c90a44bd897a1452855cf2f047242aabccd0fb1e5208e48534a9b87d26154a4e44398872463cc10918695232a4454d8ae506be2b525a5cb4b2f31493e006924ea08f3c0420790fa9c5f3cbc0a79046989b222cc4c8433001638ba604c59126192b2e6268acb181165f6577997b93c212545735979887e44eab52c51532725a949fe462d8c5a1d0acbbd34d311d65d629e8b6eb2e754f4309595d8bea65727a5c4191e9565c601d8486b2df18a49ac596d83ba079c0b558c78f7e05a409d92e10dea20fc97f81dd0d5e631caaa596b8f361bc4b96537783b64dda852d0a5142d5dde0589406817702ecbbb9100ad9b1bd4b665969ac3e173acafd5c106256576b3d83e92c2617c418959538ce2654acaac3cf2125654e0598298aee7275c50b832914114c8ebb99322a71317ac9c4581780160034c0b92bca49f002c0c4924eb2a35704187594fa2564094ae190ecb2975b9c99c46298c5218b49445945aa2e1e6c1dd593b83124af2367c6f30c1d1b26322852e8b771b3c2dd86c8b1ab07d4b9f589da49e501ac2cc04b1e0160f694692630a5214ac2f98644b033103c1fa8f2aa33f346c1169653045e050cc4b445388a6467c8c357b792e62594c0c86012f335edc636836319695c36b9e943b06a5423e36f970d324531fe847909298cf31dc648835f16cd2d1e63f8b4719420d8c6334c49af320fba60acc491786085460a581992e6) (ReplayFast.packedGroup 6 0x24cc0c88ec6862b167c92842d38c9e38da045c08b06fe4c14045c27504ee28d40458165840259140b28119295d022e0458a3505a60d5c1388093011e035c06783411082382cbec839f2cae523c94382bd09060d547b6932f0f361e4c3ce93fd062a55c424385450a7633bc59f84191693103c8fa435781160b4c51a834123e648d4b229657291e54341ab42d384ee5a9451a408b871a28d483c82011eb6595c3278d5116925f841388093011e033c7ea92dd24fe4204b94833305a6049c0459375180e5c2a5a4ca3504025fe41388b48a0f33d6c51a834129aa261c5854f5b9e0e28d4b298f5b04ee5f827adc64f0682570413b96452fd53c1e13595cc9a6334c42078f06946b09d451a4d319e0a100c88e4b3f9eb63d941fb8f4c950f2a1c5cb8bf7054a286210fc21f2a3d28d6baa94712eaa19b4baa86130c1e5ff48d09827094e1f0438a93052432593c4a88d3130ce16cc0ed84872ada1c64bb393e327a264dc2448633062e61dc19a93913316131c83c9157146a4bcc59f4d31817a103c69844cf8a1e5d1c2675755b0924c144a897a2a0f32544cb39079079e448aba6d7552e996126c568a3c87d7612405780b307d50b2e7fb82cb2fd162b6253989784d64f02c30c3611765617682f907f08223b22c20d513099d60d627e8db0b033413c0a78f388ff71fec001507992a22e345f08bcb1642283c5de865d093607bcbe94f9789da13bc83c84431f2d5ff63dd94250e6a0774b0f57fb83ba16ca660ccc129095fd60ed85b2823f06b408f5773aee60a5abf6c75b0eca6132ba3d7470a2d5806b009582afd327341485799ab9a594a61bcb1501022e225d2cc3717495e0e26392a6acfb5f74c9951bb9652020450b4f63a3763d8a61ac2052cf914d69258c350a6a564a290c6b30a415dce9f9940cae3b5814b9a5705960627941568adaad9b0834329550d8412036c052950cad8b1f04b6d56a584125fe2b3fc5ab3211448e891912b09ba4492b31d0d50129135626a97ecac9f533c44484a692df25bc744563fa78256bc44a56158912526a7eed6630ed23f72b08c7090d8d06c60d898d2ac07024400b55e18426042ccc15571a7f24a34ab84c0792660d7caf097e90536301aaf0c2a92725576e2709112aba725944b99567055627d2ae6d3c10bea3fdcc1a8290a0a7414c886550dab3208c2079c2931fee0a443d0879d139a03ccbc154d7939a4932a57d09f28513db6ae58e21086d28f651e8f6d081a10647a74f6d947a47ec2078f6ca93b151429c89e6a91f2a442a28b4aa8e346844ab53e1aca608b4bfb8035090d46961a981df23493ede7db8314a4cb02b493246738c3e19cc3d3492f8f2e24ba9c8c59b0f76589cb4b850f2ed24b4c0ec81210e6a1cc4267989707ca4a2a9bdc7090b75171e3ca85c6a10b42144f8528ba7a6129a915d3912b99354605e840f081a354208ac65d022937967ee852c89ab379426a84ed088648aa51ec415080e104c7aa41b18362069c0f544a38ebe1adc25145598bce619a290d8cf0ab214849454a3593ca291c5388a352bb6288a4fdca4713f60d7c51e5157998e295424e9156a68b572c5a3407780ee3f421d4c36107514b4e7f2877692db0d541a9879312d94a2e3599344a4d354345fb495592aa16142c18bd492ab2cac2c08b1c89a7134c4aa4b7d8b02160c2ba8b7ca47b2a44025897291ef23dcb9f5231827614b43ca92308117084c931810b0a5e1e54045520dab965d64934495592aa483426a923ca4d30d541a986b72cfd49763008682a47f180496952318f361e8499251b381fa5fea537c39914dd421650c8363140d411e04080c491ef23dc3414b75b2ea2dd27fcc33d00013f763cd87a10f464c927d1c33300013e66ca9926311293916221845b24612a661938a9889071cfcc5642219c8a49a205dc4830176644c1104c5da47e4dec84284e120c9120e05d87bf09061824110868b0c9a47348f38c5d0e413b5e1e790c498bb65b4c4145718e7215c205dc4832dbe02ea604d5d31ff25fd47ee4b4196825ff23e3cc5d2c211bfe58d8081141102ee24180bb0dfe1f1c6048c57236654f476b90a52ffa020475b4ed78176120c3e386ff1812315cb63985c981302ec60446ff8dfe502a5a0ced7064e0c645a04c499892002c006993a9db708143e285b29c3f02e494540bb81761a4c1104e179fca1dd21f9c0e910fd054e3dc91a70d3d02ee24187c7236602ec92e8edb18ae1844a9e85e907e64294bfe84990102054a49bcb6d04f102ee8d9822104d64b2413a86510176120c3e3953d1c2e049c1798e1f218a3e64c989615126d387ec8894d72215385ea9e8e1f0d221a2c3e3943318be47342f4961f208e656470b90c49db70e2c7d14ed99db6090c11b8ed8a693580c60c525da8161bec2f391cd072148e6ae0940a9c2f114cc8b8e16a34b38841a981e124713e8e09192689c8b024470ecfd52691120e24182210c9a52ec11084830c9a39143e28e1d093e1a341dc8911073e5704187995d1f4538762418e450f8a0ee470e86772d8a24428c8c32318793ade75b840f08323f627e0c0bd1f7139162418c0892f711644bd493ba1f63e7c22c9104926f46947e0844f232124d649d8935126d120e11099151a8102c628083ef001602c472284829a83088434586930f8a35044ab51b384ee088270fc0bb0e76))) (q (ReplayFast.packedGroup 6 0x13c7e04f7787d658fa77cc201014604949be808d25b939a67e393ef1ffd028e05182012a7a39a4309808f1faa5542734c3d501463be406a80a48bab5cbc78845d18baa174490885d7241d17462e88e689df3028c0478201024e4b72734c5d3242527264e4840d081e3be47bf8f81265a3c824e4d6ff08325ca47ac44bfa5025dd2186c44128bd097e81684111d7903f62eb8647253a4a4a070ca3d2aba255a06ccd312aba5e8a052c30d03420fea051c20101b203840f280a3014a4e1a070c0d9040239a406c80fd07aa0804a9e812702ce04d409d8fd504be1b8c070826b22ad0386a9e942901b203f4a9983d5024e08040b3813502763f5412f86e10c261b8c16e8e2101c209e4128825b00ea552c4e48b410942315c25f91211f2a3f1c11b824503223e724e4c0b72306584c0d0846722123e7c21e983084bf3ddc17a825f13920b32734c1392a9d1296ad28e24821b40b48938fab22a24514086911681fb4df407e80d1094903f606c80fd1753049c4c540fd84020384b9c80fd285a03641ea953d024e059c0f3813504ce0bbc856993925d65bb42d5971a897f2d045d497af18ae643c3d6863d2a1a5cea252c0d9040260aa07ec1df01b20804aa740d9a6fa056c07e82e105d2057c1ea82012a7a0b44c3b81af01b202f420683f51cd243ca06cc51503d6036484f84bf094a0fea07ed37d02be0f54174851501fa42d4038953d07aa61dc0d793829f9b253c9f790f28abf157cc4c4e459c8a11248fa4299a7f20a64ca997229f8f3f1c7e64fffa0ae46fc8f0915d23ae03b443f4ffbaefa3f647ff84571ff55df6bbe920f08b2490abbec45d08b648229c3c11b02cd034e06996bc95832b049c39624aeeb19a42e747e18bae1f822c7c1930b1d5c361ce8de12f6e37f28ced19d17a5060e0c1986aa39361cc20c8403239100fe1a981e103be4a04b86911d007d5dbe5058a150c7a2862bb4d12b219643b49969128aeab44548a7914d21e24cb486750f3a2a243cc88b57478aca10cab97cee51e063c4c9968efeadff5bfc8df5121a24209e2b94cf571e2e3ce49968eecae273e0c22b8f7c9e3f3c8c22b8f1eadff48448b490df265a483a4d4cf5713523d32839c457088241ca8a4cf571e9a112475544db89e6136c8a456e9a7865a2414956d982be0002b66c3bd077e478ab02d605152559e60f296baaca30a7460b564f83e6030a115c22b21310406c1a81008ae35f446d88570aa4707dca9180c0a8770d4c710943aac8b29245125627a69a4732b03c22f2fee4c34b9755db85422e0a9b6d36d165d17de3d385f70e71562608b877c965b2cb488d5143a28613848a75571a1aa566a38fd1e70e3d55b60258a90aacf193c3b4958e9b470cd46d1551f8f765da2632c20518c9128e31084a2898b1cfcc2a413f827e1312a86c573017d0c8ec13984485070c8c141435b873a0d6aa57c7a12db1365e0f18d968caf195c32c88d6a937576c886547187665dfc1d853e186463ab203bc1df03ca01da820c0ff0d764d227c5cfb3032e06547c54fb3a08245ec0c98fb2a7235dd4ca94ec982a20554764498f8f76164c4c746fb8b8a1becb735349939a4c2684a924ca5e7440c87c90c721fe20c4874477d8426042c3be527fa6de60ec7fb5251953a2e541948b86a46b1e54bb75197aaee02044e2452189fe14828abcd2d23112906193832114612806bd89197251927d6bbe89f514820d7c5004de9adfe2d325a9cde916a62d624a0c94132f526061568980a26f498c44a93e0a23b19a4b86822b0b9d41e6b208545128537a62be8587195d2d4e2bd8b5285af559c16b8bf68af315e466c4cf787aa022a596d0f72292434c418913c8ed702f41fa8de88117022c0d78535b0ee000218ac7bb2c8d06be04580012de209d40458001035e013c199816102be1dac18a9599269e09dc13582d10ca658ec9408cf7226224cc86c8973165a259414f9348835f022c0008333062a56649a796cd0ed614d20d2c1af034a4cea533c497091612645334fc181263d6e1c58cf69c6f5bc4000476b8ed60c54bb24d5184b65fa2677c03330511dae18a808b19de3544019876a9aa333bc0458033062a566425083ec8ed756646969308862b1dac04383148ed70c5497e864f01161eec104949b27a6589ca1280d10eda1d7c6a8815f009e59443b5913122a6382c95383cf1f811dae0d098eb0ed528d62069588862b193c0458d5102c24cdc18a87a50f2e591c2d984a7146a19c429ac95122610c560458d5102c2193c18a8d51266e022c0b0815f0c9e3d6c1fd9131094e1eec1e394250b6658fc58c85350eda38dcac94f5b9aa24cdc045816102be193c3dd83c72c8e16cc3b68a35074202f42068dfd1b4e3a6427895929c6f65fc953453587421e7cb7485349aa300040454cefb046022a51ac03330521dae3af8769264a208c6dc408b811634c48d0808b2f451296b03967886af44dc7d0408b811651c41ab44838f76607a1abca3d0117022c336808b30ee28d4045921906ae09c4b1d80d725fa2104b13994886af022c1ab87150e3628d4b60982730ce4f4a1abc61301150b4e3dd93d2811728d404582d304ea1292169c27504ee0b4a18ac7b72f025b6a169ca3505a6082425096a501b65664b8996570ed60b9caa2835685a728d4b60808b2d4a082406d82d32cae1dac18a82e706af) (q (ReplayFast.packedGroup 6 0x28642a78a13244214fc507454f8f560e642d48489083a15eca35872b114a22a446d88c10dd64fd44b1854f140a05bc4f884a91c5607fca0c437daa7a34145018a0b141a0df4a358f5b14250df6a9e8a0b0dae283c1e786631a0a280c50688a5113623047ad8a130aea1074b578461140e01e41be89f10aa212a4b614f5b8b2646a495746d39eb654f43df869b0cc2485ca9b85330e3a1b4c5074f5baa7a14e450b4ef980160156000804f00a93b5e09d99269bd33fa43054c518bd2585a38dc71b0d2e184a51ac591097648842d9879b2d39128e1ea81bb0d26022a0ddc27707aa022c3268c51043e02f417382e905c209ac0ee81e303761e641d0839b2db6128cc118a349adf0e841cd8306843f087c3498cf698f305840ad805530464f2c3e7802d28c93166006805498a3194404540b5805a02d210fc2e9043d2d4e56b8b198a8a323a10fc21f07aa022c5bf868d0d2a0004102815f0b661934c53826b00aa608c9e592c9001a2c645a996bf254e301ec98913096a75c6c8d845f787ca14ba19cc40d081e301a10fc2e9043d0c1e76b9930843f09dc10f429596a637a210fc21f066617dc1739319281a0ce419e8cf70ca21a5434683d5052a56d413593c309450a56931864d16325034137837327860a54183822f001a171499f92a732625e8a2fbc2e1043e0ce467b82e7281a4a0c3289319067a56d413584a385a20f541a99657169625cc4fa86052f460a74153804926d9087e170821e860f5c6cb1385170946145210fc26b19ee194434a868d0c9a0f5410f82d12db62dfc24f83412f42447418392c11615087e16896db05262dfc24f8341043e57042fb94bd1f6d307e2a28a8a980f0fd47af4b71812a566c9e6430383de02040cc403f807e024c1c5954482cb0594868913b2bbe43d20b2c441227a43bc99690cc807f0b84982803f05c20f5418182d12a7a4e0c5b681651f9900fe5bf82e107aa0c0c027834105a24cbc134804f0942087c01f8b712d2e2c2a5b8c04f060f523cb2b4303809e07141a096a5014e035c134963b27ca0c1c3ce830282cb013ca9e8e0b02ca210210fd653043d0c0e1819094958315145fa49838f2a5f124bec59b0ef525d6a9f8f4692b31eec70b47c3809e1f0c4ac8c230a7a2ada4acc7c3183d208630c80fc855f573c13e82af10411f0e027953d227e0a8cc0646b5999215145744531841202a425080e289c715ec6858b7089ab18f4861827d21cd132e28b94db1fa259f21a7c74f29724552131d14d0e9a453a12fc6b5069e1e9a10dc25f204908060c88fda82cb1af40a78f9481a33a940048f22809f01c4091804f03c601c406880932b690436279907c81a30e2c03840cd8c2664dcc13866d23ce619a027c07101a20334038812301a2013c03882011eb503460b2809300e1028e3cb879d0ee901c60388201014625f409a968c8147028ca9e98768147028c1e980d100e20292068c07101a204644ba40d180e20804b95407180e2079c100953d01a2184c086871905e6059a086d53d0c261e643d198770e41034603881e7073e0e841cd80a3040254f406881672abe3f04179810d07a602f2086c4ed081a3a62068c31700e21e7c3cc83a10736028ca9e82e907a606bcaa980bd05c21dd4b869153081a4132038c53101a2080408687c32a7a01c4be49247326e4f4430980a307a60354b7992192342183c91c995723ce268c1dd95d704c60bcc17782dd25123884986842b099662acb3f95e3129e135410d8b473116443a10dcc5909c6086c299831918a113564b990531795132e05182010a6254f403893d101a2184c8d089a32bae64dc8f3921932ae043492383d301aa454cc55967f1c16260caf18cf5079e3f1c9c58f9a84c754f40388613021a64dc383407181460f4c29884cb021a080409d816701a2436c07887c304c633bc8578d1b0146543c0d080d52a7a0bb417997c921c61c8c0388fc104f25d9c2d1864f1fb9132e13198f50a61098e29880d104c604eca4286a30df23be2131c53101a2080408687c32f92004405183d301aa543c6b7826302b24a5417982db21c601cc038979d09965adc9a48ac089971c8c06a953d21023f04495913118ae31e426a4263821a14c406a80d101460f4c6b7950f04021f0cbe4953d02ce241c840954b09960b747108c072c9a1b544ac85cf04c646243118278980f54f4898970b180e4362265c72305ea132c7e0508184b64afa6b7d50f04021f0cbe48011014654f417682ef04ce059c4838723257e46247e092a7099265546b74e698e6e33863dd877498f30e94b85476385e61c1e8f3952c8a6304343e1820102d604d484097e2821b028c1e9810c87df550cb5f86a28307208c1f7410daa7a61dc84f80d1040254f404580d502b607ac9c18071216a54241688339067a060c871815f0146052417082e9254e3e04086825d24621284c4c8e690ec664ac63e85730ad2600429c870719fe33842988c78a13f0804c7647638ef61d8a82bc2a916991af6c7f914886070c0c11298ef0d7940b66ef92bb1c053ffe9c98bb29f83184c7c087c722a6441a62ec76d2acd1b2e7a086cb1e71043662e915302191d8ebdb8763168d3eae27c932c9f3f186c07e4d6f8c264fbc3b18d6e9f3b456478a83f922b53e06beb97e49df3028c10090e32cd9049601e80168147080405181251df2) (ReplayFast.packedGroup 6 0xbb4857852d12be09a41d0839b04ee25443e1cde11c0637746e28e011bda176c1a2874d061914b685782f303ce1e8c02798330a5a45ec84f452d87aa0bb4179879f04ee3384857804f306645fc05e81e7073a1e643d183a1073616448bd968b0a5a4b8ca478e411c66378422087c2a2ff07743cc81b70b6545ee1739558a15f1e64bfd4b7185ce1e641ea953d0216084c05d8ef916e12afe55f918122f61d2c8bf5099804252ca27ac19509ea421e0118113261e0f42325c64b2fd93f7e05380e29bcb000c681d3972aad31d627784e7205531c684391b698cf0faca7a4b458bb61b32569cde503ce4c92100c20120cd260e30d92ab2545244ea2193328ec71d8c192832b18d91d8e5698327159915462c09276895b161c93b402585821bea002c005004a095413d82308593013c26684c726a63164a9c40f392a20bcc079825904520b9c106894305da1d8cb208543129604a409095d3242a422caa44229928600044a882db05da0b9c17993e30aa212b4164822904d609a4a67864907a6251c35e81552d0d0b2617382f312a20bb416d855104525c0cc6980012e620b24489838f2132252c4a198852a76150cb2044ad85ce0bcc4a882ed05b61544114970331a60004b9882c9095a244e4a882f304d60f4c7f893c101e657342f5960885931cc416489830eea09acb4c422985b60bb4090921529ae42bc135825d04521dec70b85cf09fe260a2a8d095125e5f0cb7c421fa912244a0a9c153168a0d7c10f8ad71a06319c2a88c7118e9349629c8c8898e30f1c6924b45843e340c633835d159e31c463a8b45067a65125a2c21f159e340c6338c7118ea0cf45a24c71843e2b3c6818c670a7e0f1c6384d258a7e64aa10fcd0318ce087c6928ed78ca233da692c35d1a06319c1ef8ed6843f4afc6818c67043e2d16327946e843f340c633835d3289054e0a989f9009e2a5476b8d0318ce054c4c389f882a748bc0a980b71a06319c10f864f094651ba10fc0b702a62d146818c6706ba604410f9944968b340c63386df06ba2d141c798f2968b1edc36f864f0946563a0a9cd0318ce0d745a2865102a52d16c088b4d1a06319c5a28317064e0c646924b45969a604c5a28d0318ce0d747ef922fa5f631d27efc603093a393c15695d516b61edc36f886f11e221c4433894d0d062cc4319927b2dc648bc20d8573281e2d8210fcb4d054e07dc2fc831709123f7cc0989450cba2cc497d821f16c93f7e05b84a3169a340c633835d1fbd0c8e02581f50f6a180cc0a8e7a843f02dc6818c670dbe0d743db83a106462a542a0853b32562d7c1ef986f043e4bfa191c6df07420cf457f99450e461bcc3278322a5f7340c63385450a7e2a541e3992aa57f151463a45519a06319c36f835d0aa225f41c7992b15fe150456b45519a06319c36f864f2d8a340c63386510f6e1b7c2a88c8919ee4bfa2a8cd0318ce1b7c1ae97c10a762b5c19e99452ab215428bcc7b70dbe19448bc85ef23e21a6a7efc2a7062e122424f8b5b009202744bf8b6526ca423a76bc541325534965b292671a49340e68197331699340e1b28d0295f70fecb1a8a3c8d2354f402c83d5147902c67ef864d07aa1a4c348868b2a7a02c4bdc980900b23b5c57d40b187aa4afc0d080b0a57f0f54349953d12ae26b402c4fdf8d261a440ee85b6897b0e847ef83eb0d6660f2058c5e90d261a44345953d0c224afc05d8fdf05c20b9c38c91cd0c9a12f497d839b28ce4bc40ec8739324e02c225ec5e90a2a12f426080b0a5f70c1cc9880bd0d664a9a95fc26b2f314aee3109288a55f13ac0ca80029a833504309529d9f464d3a94ac03100a9497e1ea80baa48f096c1648daca2db64d414b50f78aae56ba792d0f71e4a0f54207916ca46306d4a6d815b294d4886c808000a427533497751719f4608b287bd0f7034245c41fa83d522d9478ea9e8cf6a3c3119c25351d7aac20d14419886306d546a615693e71c9d3136626925f0625462693a885ea2bb14b48add26100ad455e05196d2822f045cb17438f8f2a0e3a0f1c1e332b545463b3875d310665a28a7c25d2d314526b4a9782a28b4b4413c51438ca244fe304952ea27754f40da81ab0122623c05d94a7016a56e2891d53d26e6448602c80baa21f47c4b8c5107808e282a879d7f726721a6a846c299112941ce846907320c6111482e50e7a06e11048194ccd8b4e169466650e381aa4f2a868d7ff07a1136e89184db228503be07796aaa1873c8c78a874d1e4942d60f29970a13f14b4585508189a24cfc269507daa7a128a829c5ad0a2d192e3dc875b0c961a2ca689968a09b226cc114fdfa99e62227eec49f25093f3e8f398fa9f9b0cf437083dc9f83599c35e8403081e478c2248fce9f6f16c42d987c5094d3e6e4d584a69ebf0c0410994ce9eb710749ee41bb83761a6a777c6a701d23bba73dc2a9064a0eba34cc49f0d31360e25098f69aeb196c24692fa932f000406f40e3809e000407148c187360e7c48842578c36095a452d289132d211642294589137013c00046d39cf6360c6ba469d8a7632222fdc45b08823f7a2a8c6130c1e179c3db87a70eb61c821dbc5fb0d8d0e1e1c383b68a9f0e34a98437daa7a1b4c50887c50d36198c330837d142e4d64c6b437d8f8a1a6c32a953d2a6e5c646828a030d3a282c24f8a0d0da6284424495b106fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42ec9ab954b2a66241c4a8872303f254c43868b4a80a3449c1d2874d04d220cc93a88dd10a6218c47095a706da0da4c54920303160d0c33a95691abe014417b8203208205248b2832c96930ba48df826921be484415d82d122d10aee07486a7057504de22084491fb210ec8fd827301aa3d54134813705d2449c0278b49237d04de89380d51eaa013c8df8633026e2d268c6878b029a376209bd21109e20b44b7f40f18c6603c47f683d51c8903c6803922507aa47d422b922d01e22d2409b91f520ea09a487282731eca474284fc1ab21c504de078909f02ce04dc02a8168a13f03c40b4804f03f264727d5c13b2e2a01c27b2c2e905a248cc7d5917296932d241ea91f508ae48b473b840f06223d926ecc243074a2a8a5a4d007244a03547b283d5169103c60db88bd081e37647b240ef81e203bcad648bd809e03ca3fdc7fb1179401e1ea9006a13b02c4a5d508d809e520273dc1f51cf53f76059908c9dff1eec77f41358f8a3f7208bc135022d422e3d090b48dfb00c48b8442b8dfa17da056c0ad085505fe0bf990c80e701ccba3508987825b32837c2330b8a4c241165069835a14b4844504b864e4272038c07101293eee2e996109edb4a047b64485893e199424281db29193ece0c387412ec53e7624692e49f1708242c898469dff1cd4bab4ee589124b92350c6a10d3f02c434f41bb83761a8276fc651071a26ba76ec2052dad3b4e0f681ef03e2277a67dcf8b1f663eec0c8904a9907531c9834997809e265a637cecf08123b12596cb2d0f6a1ebc66e4b2d991a1eb46484abf89a2553254fd87b00a5257e4a8808b07611e9626892a70d9736fc2ab85c911161334b0c95088bab116c2ec959e8a4f0f542938ed3081e41a22acd50b00a9149e1ea9069209a0fd483744dd8c46155cb10975b00224adc3b486951a590ece0f487a5090d0d3e9a3860b0ab25662188c0532ad600b401794da806b084c0859569006a00e4a6d430f8a72295a17ec6a10cca50e214cc1e506225a2201bd3f932a600dc14c42639dba0d3c13142fb88ae65e2114d11521e20d1486740f3a13e09a413b827305e6422c00082e705b60bec17e83b308ca149c18780f30452574c2ea8c8309b90c3e293827304d20b9c16d82fb08ca0ecc84582fd00020bcc13b90f91e02442c884874d061e48f2293c27304d20b9c16d82fb08ca0ecc84582fd00020bcc84f82770a4e1754365830f152225ccab683251dfe3b941a28c6e861f09cc13b8269213e0bcc84582e705b60bec17e85d5000214b4b68838f2ec24ebc1878311240e586c0ef81d9313a5e8a365c46507660bdc875911922361a9c2eb895f09a21b2c36696d111f260cc0728e492225257e000807921aa04acc698cfb1b464dbc8bf46cba23644642eb90eb0d4e432426886cd11f223ec07288e31c922a0488998330a0646022eac22905ad149e139826905ce0b6c17d84650766422c17e82f3213e09dc3a285270dee481cb8184d10baa1b2c4a8961b2de6488a365c7450002477c9d792548bab0004ae9914c8a4f1d14139826905ce0b6c17d84650766422c17e8001213e149c2ea95d312e65edcab68f0e8bab427c17382db05f6149c139826921160bf400082f304ee01e48bf95492c81149e9b78d2132a112fec978b2888cb4a0488e846487670244af0994085fb0ecc1d885c303b2589217dc273260a0b6c173908b00020bcc84f826904ee09cc85784bf01e608a44a8894324c64f048bd95d305ae137417d81551e910bee4a182fb05fa3d0c8ee82432cb218f44a342fd8e9605547a342fb820615cc9d798331f3a2a7c4a1976d0a4e3b7cb2c8b9f055a1eb42d4865b013a2e6c5d58b1b072e0bec17e872d263a0d1c93c452784860c7c36544dd957e4ebc29344bfa15e0b6c173908b05e6427c134827704e612fcb6893af12be60cc59685d509ba43e22eac27705e609cc134909f21160b9c16d90af097e651448844dda18e442487490fb2206138499644bf800212fc56590f91e02442c863910921d24cb4268812b01e2643491e44bf800201e426e943b097e0d5400691a529be24449d1917e89bb477c9d7895f30662cb426e92f3000217540aa8a9124a9137626e874d2935477e8ef84d12cc5477e00085d52eaa52e491e9118a303000404a98e92e061534268914d92e655b42ea50af85b60b9c84582f3213e09a413b8273036e578431d8129259a0f4c07990af157e2b14bf3858104c64452857cacb221243ec985910508ae31da5d2cba514090ece1d9947105b61e54b73508b85ce0b6c139909f1c6642bc093953304d20bcc08c908b12a20f4c8a3c60f0bd234c2845d08b29ad42be1798723215d13768a384e109ba44a49d7914ca2ff3c0c87c9117223609243858bf5178a285c8ef87b5284651145ca93c117b945eea1d80af043d42be71982732a660bcc84f826904ee4c4c9bb8353215e2544b208291249a5524ac480a32ba542bebcb97a2a13f0b9c16d909f04ee42bca9b94272e3209a4296942b2f2e02ecac4852d285655a49bb93c30f8a5c22857d09f04d2048c08c90af0bd641249e19569280d42be84f812705ce0f4c71980baa13f427c1738001025257841e980baa13f0004173826904ee0254ab4806524be4f0ca0397cb201b1f1434d4e338a5a50aa5b8d57d2afe4032296c07905e62dc41ea80bd031e) (ReplayFast.packedGroup 6 0x370482d8fad080a41942f587392b7d039e05e874d01c6404c22e91d7068a4cb4831818b2b7a13449c280e70aae57fcbad85a30f761aca14fc2e705a20a7a12ac0a905d20b9c29389a70e9a175c16885bf0d4e3e24004864711ce21f412a891f053f0f54819425585d20b9c29382d10d4e134412a83d3206502d605482e905ce149c4d3874d0bae18cc16883d51f2a02d42df86a70c8e3e2481b903311ce008443e9682816b0b9c31980a907aa3e541748527134e1d342eb80b50d9a23fc47d887d11c6191c30c8f8f123e417205ac2e707aa0ba429380b509da417205ac2e70c6602a41ea8f9505d2149c4d3874d0bae0b441e086190c8e238447387e304aa3e34819902500c2084405a92a91d8a17740d0929d20b6214c804425585d20b9c63540e3a0660cb480940b580323462054c3d501520ba41738527134e1d3417082d1016a09a40718255206e40cc80890211b6a238493a88fd2bd609ec80286fd2ca63afc1fc903484ab1d342eb86a7065a405c8098db526522392071d0e701c6186c99684d1068a1a9c3a685d7053e217c47088f906d262a436383a30cea1c1493f860d0bba2704af3902920e20aa4906939281c7405c2209012816b02a417482e70a4e269c16880b501e2439c13486a70e9a175c071905d2026237c1a2829f1382238447c83b73151038e22090170c360a7c4708e43315102d607180a905d20b9c29389a70e9a175c168826904aa0e24540832d11c2364c81992751102104475f903711fa560444d83cb04f6119c04a80b5035648c21e5c89b24250e26808901720260ef435382110e9a175c30c8db52552239446e85fd0d8d0cb63a685d70c362a04470829fa4ea03940864255a07e41d480f834528bd0436353800681c70b8417480a905ce269c16883d50c661dec293874d0bae41cc1348bd501c604340fe960d065907f614f82a90556309464881c514bd043680890372042186c0318a81053e20b412a40e38a4e1d3431990730ef62f5466e953d14be038c8199011206e408414e863681c7149c3a685b911ca23742eb86a70d9a13446ec40a985d20b9c29389a70e9a18cc170806b15ba0f4c13486270f4a02a43bd8b4b09be4834b06810d0cf6038ca9e8095212653cc22693c32a7a07f4862410d821a417a071ccdd19020d1432040a995ba1e941e585570152189c170826905d20b9c29389a70e9a175c319806b0aae0f0c6df85c9099a0034ac68fd125c6170c30a88b30a4e1a9c1e982310126038c23e8389201e40948019027068a178c2e04389871212145434389af120e244a840e3a9b6363c6b780bc81534b8c03580950152082407143cb85a20b84134806b11660d543d2862715ba0f4c17482e70a4e269c3a684e10c364cb41a293630c660f2c83d9061089a19ec63b978918e50f2e29385d70796579433d8b43108d13861e985270e9a18cc8099019203611342708ccb08125e24a8b87751b62407c93f87bd22a51e9617482e70a4e189c353821105c209a456e83d30836269c3a685d7062e37642b987a5265a1b348098d8d11f20ef407288ad0d96406caf28e491bae556c2a4940f25c64b4446184710c2a213c80a88d70bc6540a3d2c2e705d2149c27682e705d20b844d38add04d2189c6ec83d3017a1e926ecc3d30a4e18cc3bd8c7f16971d349968ccb0c83407422b90128c4f2b741e982e905ce149c4d3874d0c660b84168903318d6189c3bd903d08ae332a313c2e705d20b4456e83d320660b8429389a70e9a2d2c63590212c6e09a4808861b041e0ef46c9806b1166189c365903a8c4f0b441738d9305d2149c4d3874d0bae1a94bdf864111f219d433c88d7207e177431392f13076173a635c4ed0a4d2d2e134901107a640cc29385d72072113454088e511ba13b41e990332072113429386331696332c2dd903f01461c149b88612969740cc204903895bb13444d382e905ce149c1348c6b1bb24cb45a58d8d15ba407a6ecc2e705a20ba429389a709a209a4635874d202240fc30d8dd93152239446e85bb0e0a01ac17482e707aa6254a604dd99b262b7633a862725a20f5456e4c6b85a209a426889a705d20b9c2938c6b1b630cb48104c6b85a209a426882e905ce149c4d3874d0cf22d2c808861b3152239446e937a969713443a685d70d4e4cb4366864111f223ec30a88ad11c64b442dc85491bae406c2ab901d08ae0f5480946418bae190436649a785ce0b8441982e705c2269c2078ec2969319d44a349a785ce0b841ea904f10c7015401983f520a1214e1df93c690670f5482745c184220ef42e08d8711ba039c4d38b448b7b23b441c884d255910ee1c6827887c75adc2e7432da65a403a037c06f24ca10d209bc3e30b7a49f2078c0f10882111409b83d52411080e07486a72bb104de0788449087611041ea8fd923f609cc8df805120ca03cc02780d501ae0b9c7aa83b1224e463412183a502aa2a8a028c0f1088211247ec8273237e18cc13490df1692463402881370e8a18f416e916910620d1490184fd241a36c489384692ef20e946354137a31a09a486f9127074a04dc1a282dd22d104de98b918906d10146078844108923f64139813716924634081912700a23d540a682432422463439181690e1a2ac2028d127237e09a486f9211057645a48c6806302061864319805104ae0954af5834304f6)) (q (ReplayFast.packedGroup 6 0x2a41ea8f5709f2176c0688d5505c23d1c1738345014a58cc75c884901ca1fe447c88d32aae062c38282bb1ece01ac04a953d0c263dfc01f84091edd12160c882691d71099687b86bd04ca3d3221ec345076d105e068805101523d4c27b932d04d23bb2208cd59089a11047b886cb1ed1101600f81911ddd034602882d1090a34d417480e705c2430c78a843d082e3c9405482e707aa3c5c06882691dce3e7c226840508823c6c2088f192a7a023cb1b861311664bc2242c41505a20ba421e82e10152039c20b83d51e4a053c207840322b2458c8af874d0e3617a470b86110c1e0cec19e953d15ca27bc55982a721d911f601485e30472573a21ec0e705a210f41ea916a887b014407382d1081e3c8a20bc3d505a2014420b8f21081e45a220bc2d100a210642068f1688233c5c0118d351e4a1d342eb82691dce3e7c2208f1900d602540c5840b251e3c72205c1b500d6155c6df86cb1116172426540d189f21d3475280d102c9101678f8f1687e74b8c035853101290f0e278814f0036080a1dbcd7b2c650ece0a78de484cb186403092f728ea190a12bc5d309e260641324063868a018c12b436989ee0da43a58eef1f623c5c3f0804916550e468ed92450e9a490a1c4c6a727510da600f801b00463aaa1a8d773068109562eb85db23810806153898083fb30645e3829d14a1056e7e981912371045e0f88d6280eb252cc10993080a30f5407380a905c20b4417482e700a201d444d98e900d63fe471b815b022e06ac8fc817d24b2145c01983c3312a301a08bc89b31d200040fc922103fa045c28a920500664cec05e8d6f0ed507f6000889b31d207e403596210aae17240fe982318b261020fec7a32795056e035889b31d21344953903102b606840fe92212c42155c36585c9078645241c8895083fb05dc2b2950524b101d6028807501ce4e0a0adc4ef017901d617082d1000256bc324807516da56140ad816112c202cca64920082cb02d42df80fc814b064400f80e90d4e0d1497a811280db4cb415d91f680a30ba4000816103fa02f444d81650342014426882e721264a9cb5f93ca80a307f405e8165000205840ad8e37014a226c17082e905ce014413487cf00da145ca799931314e0a42036c00102c2427a028c1fd02ca38dc7fc80a51136039c05482e105a20ba4173806d0a6a251cb208569017e1c24028920e80db09e4000816102920cb444d80bd00da068486299310ad202fc7e3851500aa31649e5802d0ab609541a882010ba216aca264255ae4e06242438f9a84030d0c1a885ab289a0954100920f22d609963848de484ab1d3442189b683fb05940d08001029238dc7fc889b01ce02a417082d105d20b9c011825504f20e240fe83690da615a405f82650686570c1fa85fb22dd099644d8265129616744be95d284cb01b40d0800102c20cb4c9882650b92625462c93cb2a6e544c8d843899f2e0da68628947065b199c2ac4255815213bc12a429f854e28ea12ac165000205840ad8e3711360ba412a895112960e84975859d0f9d09560b281a10002056c71b80a511360ba402a8c59314e00b4ab4982132624bac7cd83b329b507f601181fd04aa56ac2208b4884ab0fd48e541fd87ea47120b2c00102c2056c0a4889b01ce02a417082d105d20b9c81881fd129e09a412a80230f861f3c0c580030fe61fdc93a887b02ca4464b40911084ab5da488641fd85d20b9c8188001029238dc05280e701520b8416881fd087a095414f834302a6062c00187f30fea1fdc44087df11c621ec196912b22523e8488f85d72ae90cb6481929322a90a7e21e994f053e3ebc89e9155032201842ec9098853f570c87a90ef0e9a208212ad11b21d60fcc88641fd800205840ad8e3711360b8412a87cf073a07f212ac00102c2056c7fc889b00aa00b401991310ed6184cc4a868f29b631e47db40a581ce0ba41738ff9014907f63e781531bc10296000804f1c6e0154c11937f18b2629c01681fd1fde47bc134809505220294c4a94f119822afcc99993083fb013cc0481afa18a4a0c4a3410fb0464362073c0e723c6128a073c3d50116039c04587c50d41039e34586630cca2bea071c0b1021d02a61ea82e701ce02a40d780e32bed06be8f180e701c60b9c25183d5035e419483f840b1d9d06bec2e841718dd039e1ea80e301520b9c0739091081a419a073c0e3035e54f4251982307f5038e07180b119ed038e17380a901c641b41ea83f520cd038e17380a9209a3b4420783d520cd02a617482e70a4e269c3a6825501c602a427680b58bae1b349cc891e81530b9c16880a91f12038c1748527134e02d47c284ed265902d617382d101523e2407183cd04aa02d41748527134e1d3417095af1f0e039c60484f30aae3e4a073c5490a4e175c31986cd11f223ec45688e31bae3e442ab8f930ef6115c7b981fd17a9038e07182e701520f547c640e384aa02d417482e70a4e269c17082d1053e3e8c1ea832d20ca4ef40738fad01c5039e7d193bd2066115482f8fad01cd0cb617382e905c218cc4d385270e9a02a41ea836905a240cc12a80b51f7623e493a88ad2ac2404c31780752c4256bc83092a720150a7e173829f07aa3b1214fc2e7053e0f54196841520bd0da60e1877b21265ea428b8b76865b02f412a80b5134e0ba4173852705c20b4407386492b5e) (q (ReplayFast.packedGroup 6 0x9440048633031a14b413c418d800e00240c68d8f1bc2377c0d78ddd1b16063c16e8df5103a380a0d7cde102160e741cf834505f230fa0c6c10b04fa0e84073889b0e762e22073c10b042607a41cd81ae801302f408582ed01ce0024003827301d209d4133818d0cea0b540ea820305de070c2ec85b4840703a40038d69022235aa0eac0071b8e04446e441c39b5638a474d90a11c2506361d0839b12a1044e0588b708013039c13980e90226044413a82d51ad200247094113800e02f413a95628223042c1cf83a1073608dc17c8b9b2bb62812073c0e7022604441398d64822302f403c844f323637c4349811082270bb416a80bd05de001c8164111817a11642218df91bda1dc469640e991365b02073c2ed1b4e02f407380791bfa042c13a826732063a546ea9565106a21f494982ef1d31039e1398d7e81af54f489040d187360d740f1815281532dd429b854316f502962f5994a813f400433386fb313d016e3da988c80a302e4490403f8092012c4f0400780ba00fc02d80a9000e006c06880e700a20f548f5814f09e2570c0528fdb013e035a028c3d9007e014407383d52ccd035e1ea803f00a2039c0bc403f81520344003805b0bae00fc3a683c2819f54f40278aae816b1d3421e40a5807e0344073834504d2438204fc0a9007e064402d800700360344074821101ce02941c4811321c20bdc3fb8dc124c647dc85e83c100c2009c3e8406386fa285202dc05d007e02a400380e705c20ba40a784150832100c1ea91ff23da48442f4871b225618443078e1706760cd419e87150d1e498c96290bf047210ba01fc2e905c200fc1ea805d238500fe00380a901a2039c170803f07aa095402d8063013e100c8da409f85c202a402880d1000e0f54073825500360ba417396570bd2053c067861080c703a427c845b123e21fc43d88dd0a8a555a02dc3d5000e039c170953e807f0f5417080e7007e01444ba403f800e02a40a7806307aa00fc0c585d701a202a4003801b01d20b8417482e7016a033c9dd80e52c620bdc1ea801b01d2084404f997300b5033e074870520b2340c08840b58fe64164088409f9f860fe47e2405b812a55a402d806b310a422485987ca80c70f5402882e12cad00fe01f861b00ba175c03183d500ba0344054805105c20b9c12b91be80c70f5406886a7000e084405482e105d20b9c88680630c224dcc2ee85e9216246d41df87d908f9018e3829059076501762078006807f001c20783d505c23f0c13490d6800f02a4068805101ce0b84174831707aa10240038f491a7e34ec12a8f39007e094402e82691d51017627c8023077a1a9c074845b016a247c43f90870e921d1c43b887b03da063407288dd2c6258ccaab812f289e1bac42d885d10b2213c0ea87910602017430b821c807f01441ea82e1000e3ce420482e91e9202a401180d10d4e1f4c27c83bd01ce095469d8d3f01d2084418b8eeb0c3600fc949887f210e21dc43d887903da49d407288d711ba238cb1896330d9a555c0978349068e1d24031819d0ace4a8cb11809f0cae272a031c6ed1016201c42788d90bc20c0201fc40905c2001c0288eeb0c360f5479c82e91e9202a401180d10d4e1f4c7a180e704aa34f4173844d08b6110479f8ea91e7a58dc03588b300c63d0406780d7007e025206bcf491e7213e41de86a71a7a08440c581b50356234c3f988ad11ae556c2ee851907c25acc79d40cfa5e2595a01fd53d0c2600fa031c051000e0b841ea8f3908120ba47a480a90046034435387d31e8634f4173855708160fca003c40907aa02a406880e900a2039c17082d105d20b9c0e180cf1ab23d642658efd00460d1430d806301ae3da4101844d08b63dc475d806b1e2622cc1aa826502261fcc3fa927501ca2184129800706d60d9c14d895b0e8a0e8c205897284cb3d6422d8ebb09a21044be3420380a20ba417382e10152034420481c3019e0f547ac80e701d20b4403185d90909035e2ec80e908821212031c0cf1dfa0d141ea8f59004603a4265818b01ae3da42208063040620d43a2887d0fae240c6db84d10a92168a06bc1911d763bf41a280e907aa132c7ac818b00d63db406b809509a25f1c084804f08222b3a101c5d90619035e07483d5099601ac04a953d01ae155c1f940d79dfa186c1a28f590bb20ef4074895b1b0e177430789c8819f0f5435385d70e9a099401184f90fa634dc996840504062d140c58ef71a5e3a8447c88ff01ca22b443e963325265a041a1844d1de23bcc03580952a7a033c06b82bb1dea14ecaad42bb80d646cc6df8825326e24a2132c74d0d4e03a4776932d068a0aec27b97c72b7a0edc7a68f530aae3aac0c583f2838710241ea80a901a203a402880e705c20b4417482e704ca1dec26585d70e9a133469b84171ea6070c1b444cd84d23ad2265cf591efa5c4c2ec84f484cb10241ea80a901a203a402882e904ca3d642ec82691d76064422d848589de421a132c40901a202a435385d70e9a099447c84f10d99099620483d501a2014407380a9115a09a42428eab103a09947a844858e9a1a9c27c8b45016a23ec4718db51d5e56bc87b8549096e3aca204c3d501a2014407380a905c20ba47c18f471eae102477d84851a6e234c3a787f30fee3dec456887b252609a435e95af21ee152425b8f7488130ba407380511f06) (ReplayFast.packedGroup 6 0x2f3ca08885710d20eac18b872084db021c0078285048209944a386090f7e0954333826d14861ebc16596e91466094412e82590632473cb258a3b0d6e1ce41b08a592822215c43483ab2ce607d44fc89e1258262e452a853314ad0b2e120800f050a09944a3826d04aa199ca75828f2b760b2c19b94d513c214ec52b42cb84aa090413289470cce53ac0078285051e56ec1368a531486535452b83db30fa000401f89e1064a3caa136c00f050a09941538241128e09b412a866729d60a3cadd94d5191261f429d8ad6851f18243df8667314a1ce49e094cf2c7e12f46d6426d8012099415382550482251c333800f050a1824b74825d239e479ccb787bf04da2b5c9b5975d097a14bc34e426d867a6462043c2650482021c6488a5f054e2f52132d6f50509090612a81c5001e226c12a80a7009e54f40438285165a5c941368241059601e404782d50ae64b5410487c1051e2b5c0f682652b22318cb79941e84cb002440388bf0a76322437a8fd1320a14bc254942104c90a3ea9e804f06ca07c41708345100e202442b886b051e0eac7f097e6868b07c41b282552b220674c31817304b23ecc5e742e1801207c41b28255014e013ca9e82a915de0c94b398871101e14ec0ce8ccf02de5b5216ad71105090b2e44d96a504a90a3e027953d06ca0eac18b97e719fa399415a834b30c509061208c9084db09b458e424199ba0aa45ea40878482021c0048241001e0a1412a93e5111209742f58fe884830904142800f04aa251c333860923e2592cb2e825d2dd10906142800f04aa0904147866f0c1d0a3e1209219070d0906004866704810a165e98255050a0b2a007c00f17a60a3c165ca5d054e2dfc647428f801e2f4c12a8285aa7a336c15481c5191d09b682b8b62801f0024007828504da0b8410e804f00020954053953d041214c416a96a50bea60b41e9808f05965c5c147834515de0aa40e28ad6868b54f412a827b00963b1c4948b3f24da15242d1834516c62d9c5ae86030aee3de21a2d53d04aa04240e29394861b042476342e1809e00041ba825485970b2c12a42d5850a013c0008255014e082406d91c7059709a49f2426d850a013c0008255014e2f54b928b1d2d4a14c416591c7174e4f94a0e85f504da2eb41b191c88597013c552854117950a1614282ca85770e2c13b826b23b24f0a142c255127219348f387bf0cce06ec392400f801e0a143dc93de850b003c14282bb05975bd44a342bb84aa4f94135908e801f0954333800f050b336c5e982a90556323c97e8a5c801f0954335866f001d09565bf8254802704c4009427d8f8a3b72132d7871915095e2a08c8684ab46ac70542538c9a1efc05896da848362f4948423d824e4d82108c3d5042108ee13c9583129d08461088001043a013cc119130847313b42778526843b001c1ea8211043a068411c82110342460a11cc2372181087611d82450422068400390a907ee0f54853416588b61d340b24211843a08e41228210847308e410e8ee3046e084211cc21d0486084210ec21d0422092411e90a2843b3b54787823f0423001c120418f801202c4625876d031d080e00382f483d307a420183f51e7107a68da840f1e75079e2e4936b29e1078e9e8995712a10776419840f10c63b0a0eac0bb12a1070e2c9975a835f002434980cc831f3734bb292ba831b096416541138ca2455a088c771315d042e1bd8e6881d3321c650863d1939039e53a8a710c7a2952072c57d0d11034612c917a817b5354b299790811301ec3e5405d9da65db4b02400987aa63c405e839d0742022406880091bfa01746bf84431cee560c6ea8007094901760048dfd01a202f4085839d07420e6c03c8269031e3754708827d068a30041d2805d1c490026068810b03ce0e740ee839f0736002407280790a5a09a40c78dc51bba001c1a28ddf05f22e640b3862c81cb002404480bd323635940748443089e37b46f88693094e11c43b540098112002405e839d07420394073918f0da5039e07280e9001207741d0811281cb0344004810b073a0e841cd807904d2063c00380e503aa09f4ad28e07068a2e1460082a71435039600382770a5a1e7c1ce879907420e6ca9e804f1136024c39d89730eea1b8cc9189331082454c46081091b290346004810b073e0e846f080d100f209a40c78dcb1c12001c13e8e15046e0be45c140d1801238f46f08089017a07741d080e91ada116c2278e411c6a1a4c4af40898012034404480e504d203a407340e59b960394074827903aa0b6c0e140e5873a0e6c03c818f03aa024c0a9408981a200246e283a1073a560c6f68de1017a042c088852d1aca0084030818d031602243ee87e501ca220447482db000e09ac6ee8ddf1c020be430c842525ee39242a48e032aaa37d20c6cde1073a0e6c0a941119bc20e741cd815304d2078a068c009073a063408881af1bc2034470041af835e04440c680070386569471441c3873a034613b80d0835f063400481dd074238f4720827701d2044e058895e822314b40c6800905b606bc0898e09000e03a40888e148227042c004818d035e09f416d852d04a20e741d08279022638441a28c02822714b41d0839b01d2044a0d7c2db0a5a042c1ce839f07420e6c6fe8de11bba380400380e9068a02c46ef82f917f628bc61e8c41050a07dc7f58b98831b)))) (q (q (ReplayFast.packedGroup 6 0x24066425f8012097a2dac009311d165e00496068aef00243e7411f8012047a0d8c0090361148600485208ad3002433945678012649a2b2c0091891158e00494da8a6f002462f45358012493a296c009302d1466004996e8a27002431444f58012459a270c0092fb903de00480f689bf0024a8044d58012259a266c0092979132e0048fb8897b0024c5e44a580121d82242c0092649051e004814688fb0024b594465801241aa21ec0092c59109600496ac882f0024a6844158012534a208c009284110260049514880b002435643f380124ff21f6c00927e10f8e00492bc87c30024a5343c380121c5a1dfc00910450ede0049248876b002430f43b38012158a1d5c00930cd0e8600494c4873f0024a36439d801263221cdc0092f390e46004984c8713002435943878012620a1b5c00930a10da600493ca86cf002486d435b8012587a1a8c0092b7d0d260049508868f002499d434580122472196c00925110c3600487a683d700240f54309a9d212ecc0242e18012068cc4081ad25790b566838d0f193a3a1c5b942d183e6510215fc123123108aea77943d170d08a6003950f00f209cc13b8269011e024c44d822b04520b4417082bf06120f54afa8007001e14c418697992b9a657416a430d800e1c8c027953d05e61b541a2884112660c348a94309800e003c03c953d27a264dc90c834532860b52170c0072b960b8439b992285c30024a9e85a30f821b84391860f07ba587a168c229001e08ac44d8093011e09a413b827300f2001ca87804f2a7a5b8c1968acb05a219a4ae583451266161c18482e1074a0d1cb2c84d5170d0d1e12182371dc10c26007953d1266161c02788412b96226c93193392fee08bc2e192d1076a0c2482a83a5068e090c1228f78868f59645c38b9f1f3a2f02184c00705b60bcca6f835485a3003c44d8079009e54f4003830905e60d1c16893e52432488a168cacb12664ce41688587072264a48ca91dc868f58ec16a4309809e2b2c007953d068e080c37086d5158a0d142c0830910810d1e16e8d5f0a260f4c8c2432d800e1bdc90382dd2a590c2682a897312ca090c184863d1ef508a6115808f000e54f411486f723a6481c16e92190e4508a615f822b113609a413b8273000e543c02797e715960cb41a3826305e60b7437083d3158a1604bdd8f0d2056452c114920d029a09245504347800e226c3918daf2f450cb644d832d066f0f54698432daa7a468215fc22b04ee09cc003994484570cb41348007011e013ca87891104ee09cc15f833705ba0e3c8e9822b12b10cde02789111fc25aec1a28d1b240e0e3c3718b0a857f09a4003808f009e543c4888fe12d760d14a9e89012d96024c19b82be868b42549f243379266161c184432d913654f41ea830f8c265e8a15fc007011e013ca8789111fc25aeca9e89012d96024c134827300f20afc90384650f424f9418742bf9202244415e82bf26920c3e4208933061207b431e87ad282a1d8c7ff422b8be608aa184d4870b2d0b86a9e804f108207b40008ed92cb24e9c31e87ad2ae62f0216ad53d1266013c5658587108207b400082d11db25964ba58ffe85a32b2c1b1862d12e50b2656b804517710aee004921301290a7e2a28ad6851f0ca4b9a428583de07c4136cad7009e290a12ac6d90b9d09060ff859d26ce51ec00b40db80223542043c49d0922294a007c007010e003c38282550772251c02780a700025b2cb9293ef0c26036c8be815304b257341ea893481b7021c00383b9128e0954104804f0002029c13980da843f0dcc10f421da75602c49594087801e1c1412a808730d24dcca67408784aa199c2ac8255001e1c1412087c50cce021c34d83d516fe4dcc1a88d40810f0f54a9e825516fe003c382824118ae021c3e2866704da0a1410e9263037624d2136c32d04a90906043800f0e0a09b432695c104820004147937319e10a3e12a864d0002087411383e284830f5412a8b7f04da09041a1800f0e0a0a1415d815304ea595a142d4f126e609ac7fb426d87aa0954a9e826d04b6199ca75828500022a7c1028906850b0954333800f0e0a1f1434d989526e657046a082d129c909b612a8667001e1c14132c7c50d364dcc1494241810e54f412a8b7f0f8a199c1368259283a0a4c0f081db03ca0994a9e8b7f048209b614f8c62848309545bf800f2a7a199c12c82932b9a5ba42f98241054e151456b94851a4909062a289e1290a0c3a043c2550cce003c3828241175a096414995cd04da5ba42f98545010e2a92136c2550cce50740f281db03c2096414987c504cb089c132879b258909961138d0506120d6a120c241179e1f140078545154a3b7429f8bca84830d0ca9e8a0b04aa2dfc5dc81f70f8a199c00787050a921cbc1208c570a7215145e68aa5040a3edc2b982650d3653c4c4486a309520b24b5a92c11192054c439973484cb54f450581f70c661944a238bd4848315241a182550f8a199c007870529d609049d086510c9a5a9c3a1930d0d6e0fb4715919c84830954c4482d5001e1c141208701233909063828087a90a4672007c255001e0a141208265128e199c136808729d60a3cadd987d05ab2a94a6a82cb8a762f32043c009010e09941368bb90f5e090450581f7001e0a144a386090f7e095433396e904a265bc12e825923ce592c5d6873906c2) (q (ReplayFast.packedGroup 6 0x134413a8e31074a383c26e920d1c960f04c6e861d112e1f5c41b885510960db447e95eb021a1b0c36086c504f636ec706881b1abe177417b832f2812090c6a146d3805613b4c72436d90ca09d471883a506d906be13b802b1ace09d46f185a5035e37ec3a7819709d21634467887b1cae0f546f341af9be60f546f381af081a37fa367c70d0b4e06440a887fb0a8d1b2e3e092fe8d8f1d049ff402b8d963a74c5986c70d9e39fc3658e9d13a20f5473084591d2600ac737966908e2002c1fcd5e30b561192015c3d51cc200ac1fc8d5a8d9f0f5473084430d8d00ae8268e6f000e38b494a8e050d963a742d485a71b8608dc015826b1bb51b2ec5a86cb209a103c6ad46cb9cde16a42d386cb1b120f547028e6107f2356c94a800704d2370c7168ddb046e00aa365c3d50d95107e220841e8d97398422d86c7801e3812359d89529e21b94be085d08d5b228c45f846f0f0a154a136d31f290a08143e098ab08224d4212bc7830b521e34642825715ae4c4413642578f1a1e0c12b826d84da323212bc5a71912169464587c504ad09b635685a9190a02dc25098b1163209b2356c1cb03a6290c1718bb884af28d412b468b809e1a2600091f28cf7013ca9e97f1009e54f41928319158d19ce3ce963727fd07e60fc936725b919ae0fb983e8c8f001c23f43398672191a32bcfc10c6d191e323840308023d52323cf4b23d118de0078d308bfb14fc647447f82460e2c95043c98716080a19dcc870a6632220e8d153129609ec23f41a7834e0744b7a993083a307442fe8ab90676303c1928b8c8677074418b83b883a30f2460781d1038a4bb4233820b094e069c19d962a83a3309c60e83c9181e17f455c820b291a30bc31b8c3303a214ec615463784161d540d341d18792303ca718573038a288c24c85fd1572011c0d387ad0c7a074459990470fde23d49f4863683a318f41e48c0f29c615cc0e28a230932069c7e48c2d0e5618dc43381d08c6f1eb447a89170d061d4c2fc86bf31ad07460d386f5038a288c24c85fd1572011c1e48c0f03e620143f782d1039a07442a981570952040c1c2915c8793071451185fd157207cc0d383c9074e21c443587ef11d61f04023864725ae03146138c1d01022ccc0ff93e32ef6523431b8c328c8f07145118499183918de6169229185d0f2631b88710fde21b440083a3038a288c2fe8ab903e6191c61783c9008e127406491a903a201e40ab810303222ccc0ff94fe8c8f18dc43887ef0746071451185fd157207cc0d383c90c8e30cc1b28b3303fe307424c804725ae523461346478dbe205a31bc35d0746071451185fd157207cc0d398d5075e30bc3d78c3307921cdc32895168bfb069c19e81a72b8e17f431b86468c974f4437899188c6f0714c988c0f171a069c18c863717fe3454af846478bfa17e4607864718661ebc0e28a2303ee64c45c68049075e21b4414824e8bfb2e340d393210c961e542fe464bb1f6069a323cb8d034e1edc323971f264217f637b85fc8c8f069c2f7c6df15fe0f742f786ce8c831bcc7f84637834e0c645ff86f7275a496cc058aff056a2ccc60288451865187eb2982108bfb612c10841a79862187c0d38c310c6e191caf481c5094d069e0e28637186264c460782050bfa1f142d981a70a7230aa0d3cc1d0f66071451181f7184e027424983d30c820ebcc36887100821fbca9c80c701022ccc0d38d312f460f8cadd45fd981e309c0e28a23185e17f42ff8539062e3a0c61580412c51191e0e292ed135a303c2fe8641864e2e3231bcc310a8a2ae498881c50c6e564c29c8c2b027610ac1e98b8d0c265e8ca0482108c6f30c42a28ab9262214e461592ed07a60fbc60e8c31185e17fc0e28a23093a2e3430982ab009203c406e88f50fde031403c913887df04ec102847108ea0fbc0f543c9981e3014bd3836127c630ca0e2c1c5074654f423f91530792013c55c8325185e635443788f10c6e30c43e0968b29ba309a31bc04f0c3e11fe0c0819d88fe013c000819c8c5b0aa419142d38ae60b4a0c0c3c9038a0e8c0c0804f0002029c104972506ba2d1cb0e94550c590606027800125aa122405397252a7a067492681810caa2dcc54b82a91339067613496a48303013c053800104125a940478079249a0a443cb863727a615cc0ce8fe1044a06040f5419d83e20e8c027953d158a42b40b7819d101221acb9b890b1a1d18de053924d0f2e013c00082092e4a18b62d185b287930714027953d171a2f8455480a70f6a07d40009725164218b429896a517962f5c03c83c917ca18f42c39417282a2f7c0e48bae8793013c00080a72e4a0f4c3168531071a0f242fa81e88c5b2c841d1996106be25bc5d74629817e003a313c45b001d187e2a28ab88c2f1eb4a8d455b8c7a599a296c0a70bea5734444960f04b214b4b7b41c58c2e07141038c0f009e2b6c10487c1308e5a2c29d8c9b0dea226c053967106ea023c7e899052a2607ac2ad85f50792168a30bc04f0a8a2b6a0e2cc9f038a30c22fecc0f185e309c49f8a228bf704b40f545f393f22d6c24a8b62801300247d543cb80120f2a205c009081503be00480ee89bb002426e45e3801231c22f0c0090c950c460048310869f00241a741a5801206922e9c0092275174600491508b83002445245bf801237a20c1c009030516e6004982c819b) (ReplayFast.packedGroup 6 0x2d217bc0d51a6606e400740b588ae43442c44093820601b408885a918fe145c05a80928373353c22b8d56836f04440398d7101aa350a05ac2090942611c2a28ce68127013c2d484a115e901b6088802b07820c4405a8d9b09e201b406a8d43029e013c2d485a509422bdc2c88af480db00ac18880b51b3613c4049810d1cba0f041348273012a373c718806b035601b43a688931c1a23742dd870d31cd06ae035806909ad02d605a83c1117a60ca05ac02b021a0c4472e85d71ca60bdcc6588ad11f202d494d8e30816b09cc1e04093862200ac0868e5d0bae0f042d281b70372366c71884f10e9a024c72983c5096d024e188802b078206e471881b71b36043472e818b04d2373c05a8e0d0122024c0d581b50222102c07f8e4b002e637401a83e3111e36ec72388830dd90e7e20783f51aa6351c23885e90abe0fb2188c31102220e7c2078d49081a354c1fa8d4708e231442af85ad07c50e7e207810d1aae11040078d32862300ac1e0811101aa0c441e884ed07ea0e7c08880d51c661384274d04d1b391386086802305c613368268e6c87a30354188864731d10f06039836d9ae2103c1fa8d29209a35ca171c41f111a5a02088c02b02220b8c2768e0e85c757b4088c2e300e62a3c0868a8300560444707836d13a6632c45688f907a614241e08da086db0b8c08897ef1c1d0446088840f1a9504460398a8f05c600ac0868a830bae16940888da107a2274c1b6818b036a06ac0dc834710a21d3469b8d9901fe005c902806914d635e4220926e86db0db42208a6b113663a21e8d8cb115a23e41e0d5a704e62142088c07302222a3a171c02b021a2a0c2eb8073151e374427483d51c1e115c2c488cf10f60f44949801d1b42352c088c89b01e501ce039802b021a2a0c17189d3078237443a581111c1e13342818da0899b13dc3a5845d0b1e233c47288d111fe3d8493e43c180e600ac0868a830782383c264c40f07ea352c82689ce87830b8cbf789d285c70b8c1ea8e0e85c7008437d407380561b3c039802108b64ecc17186f0873f413473142e380561b3c1cf80730042175c22d83d110f6233c2ee88770f9a132401586cf073e01cc2eb845b07820b8c0078dee85c71e342d281cb03a61e0c2ab84ff093e128466a8a5905c62f3a264c4bb081e353a25dd04d1136629c73386ed1b7901ce1ea802b0d9e0e7c0398e53319622c446685dd1caa1324725810d099a3bfc25d44cd873e01cc2648e4b0b5216942d384cd19fe338c1f78471160229b468444cd8d9e0e7c01580731ca6632c45a88370992392cad78dcf264e0d0c44588b1119a177472a85250b5a16ac2d485a50b4e14542ce859b09c2133468b8ceb16f218f424f84a10d6d1336ad78dcf2eb64a341d08e0d265a1332292c02b0b4a0fcc28a859b0b2233643a684cd85da38c225dc5a90b4e16442ca83f3099a127c25084bb01ce02045b744cd99d22da431e808119ca54f453044bb8aba16ac239847108522b4a1f9c5a90b4e330c65b847107de29b435a40738992392c1cf86cf021a00ac2d380731caa1d2c22e8589119e2394ad08dcf2b5e3bfc66584bb19a501ce2648e4b0aae5d6c44585ab0b5a0fcc0398471093e391c2008e59000e4bfc309407380e6133429281ea8d6f020453f44c98d9e11241ea84b4873f00ac26884e9073e13b41e98e54873f1344367802b0dfa13b438b93af01ea1c6c7258557319a1324bad86b70b560e7a38dc5a90c321124211888111c20bb497b8e308e2f1344276990a8e170f4c6cd46fdabda13b417b46fb88b64eca378c00f1bed1bb62d485a72d091b4e224845b1c9513a6274802a869f01842d485a5088e63041a746cf821a1b3c1ea8e5c8a07140c1e946cf821a00ac2ed84ed081a0f0474b8e7d0d4b0fd47368d1d081e355a2eec45d0b1116fe70f8de689ff16a42d285a7197232ec25d8cb689af373cc6e8e4a896b003c6f3436d801e37ca1a7c5a5088e63120d7c5a51a92353c22398e28223169472b845909e6600a086c3d5035e09dc015810d000e0db45478e0f0bb60f045358623096a374c00781110162135c1a744b586da103470743c18886108444695dc86db06bc1b683c10b7e003c22184b509bb103473c44b58b7e09d41e0800709ba12d42068e3e89bb103471344b58bba00ac086836d0b7e176c1e086d309ba3a2cc6586a5115a12d226ec4dd09fe1b3c6d446d3881a16fa2eec5bf06da06bc015810d04ea003c22184590782001c71d8e8f1c4639d41d2870b0c460fdc733847108621774c9e871f0ca517762d48ce72caa325a2dfc275005606bc08680071c3238c41d283c11cb21c2c12285a50e462fc45e2965517c50f060d7869306da001c01583c10b7e4d1c30585e90bce003c329834f25224f8c25285dd08b21b161fa8e668bbb386472a8e310e1a0e940cb8b568b7f0f04349800709af4e9432943c18d2664da1b6c36d0d2664dc1b68693000e0f042f4860b2dde16fc32943c184ee35c41fa8d7286db09dc6b8840d1b010cbe20c8d4282232a3c6e884591c1d043601584ed1c1e043483e808a821b06bc015827709da383c369800f1ae2134470c82751c620e94086818b010209dc2d4826b0222168c1dc95cb13ea5ce45a741118b521694088898f19261284525410d805606bc2768e190da6043417bc4d71ca504361358dcf041e))) (q (ReplayFast.packedGroup 6 0x2d4042808b01270f546cd408b8056143416f8e0c810b00ac385807385be0f5c706401987ee06bc04581110b5a043400c8093005610341cf80851b3a39ac277813f0b22164c2ab807307e6116c736413f803206bc04581110b5a10341cf80851cd6024c015841708b6063c7364111835e04340458019022210341fa840f1b52367468e8d2a8223024c00c811108b6022c0e5849f094204fa0e5c1cb021a00641e685a9196e13fc288413f81260064088845b039606bc04585a5094e11cc23881d306da550c0e786b5198a1f0437a813f0765074e04980190222116ca718257001e04342d38ccd199e06f41118b5e839f538c12b800f039e16940e987832a8653540308aed18a629640c9c31b1279044600c811105c6064c2068e8e832700ac04581af0c460c449e681cb0032024c2d285a708b2064c5ae8b6100c22d7a171c019081a3a5a088c1af0116006401581110d49072e08682e3003106be0868019039606bc171c4ef09ce36920d7c09303960fb41718421111e220c086801907ea103c0d78d9d209a34aa0d7c34f097606ba171c1cb021a00640498d9f08160fd42078e63209a06ba0e5c3f90b2616442b9810d0032024c0e58443001e103417184ef1b210b8e04980190886003c045802100561afc3c687870b520b8c65b8ccb0962127c66341cb87f2164c2c8810d037a022c2b98019012600ac35f81cf0f0e16a40e581d30f06367c20583c51cfa116c0078b5d196e332c0c8849f09421d5c0738917081e3f9a1e2c08b07f2164c2c88019078a00aa1fcc09300320fe420bc08b0032073c3c685a90b4a072c0e98783001e32ec24f84a119aa2964206840f276d102e086801909de367a1fcc45b088600ac73e818f09b9088e04981cf0f1a064c0c88e6704464f6a1fbc3f500310fbe93880b484db1bd413643ed8032024c22184591ce90f1620680731cf1018651a879500c10db629492350a550cbe2d485a50b4e127c67543118eca1a5432943098eda34b217bc55f2bc616b42d583e308c9088e1fb80188117132400cc3d50056022c72c80191caa383c0498223096a117472e81118d260442111c0930032379c72a8e4b088e003a045c4191a86100418840618f260c2200cc093005616a42d280191cba1db41118e4b00c20bdc62595990116185470c8427112622e40c78e59083210043878d431c8e36e41978b932b2d0cbe01585a709a2142c2a381511b350bde70780191cba1a4c72c832f003239747078de70d26396420081a11c8d088e015876d1c1e34b43498e590832088c6a142b18d2e0cb411fc35b0c21088e04284011c8d0216238803307f100667078093010a0064a9e863300560bdc6a182e9314e38646dd836d1cb208fcc538dbb00560ba470c82dd18b2608c70682b11c8e088c729436daa7a629c34782dd05de316490a893685ef00ac70784191cb21a3c17b84031c8d0bde23885e92bc60cb43084019aa7a16a4725801908450216049808505ee350c707889b094d0bde17b84191cb10bde70782f71c96157caf185ad0b56100c1ad83ed1c8d0066447888306da00646a1436db14e36ec3768311a09a391a17bc5a9003300642df4085812602141b68e0f08e2391c201889b1a8502167078093005616a404282f709a2142c2c884fd1b360c4472998c3116222442118e4b08e2391c35184030002350a17bc09305ee0f141b6c02b06da0bbc71843c58b26383c2d5802b08e211cc2ae8e470b820f062008e5886db16a47258423112e1f9403086d30056190c1798d9a85ef383c2d58093005616942d1875d0ede0bdc18883ef2e921b4c1868cc50dea14fc66b43118b4a169c5bc8ccd010229da17bc0930c6616941888cd10da502162d285a70b3e191c2ca859d010a33fc2a08b08810b383c2d283110da611c401582f70dea0212188ccc50a822bb217bce0f0056101472c84010832391c6a183e700a506f62ca817d03fe06f209bc3d71c8d04463118d2d18961d6c3b2835b225e29949158473082d0436179802a816b1aa407684b881270f541b640738d265d9434984050ca601b6310832c80570f54015806d00e6024cc72407380e6024e20780b480e7024c0368073021a00ac2d28d711cba39543a583111c9601ac08888cb026d04460398d710056043472e806d1caa0c44725806b0e96024c2d28111026f16340c58094822301cc6b8809311a223fc079802b0f9a04440868e5d00da39541888e4b0e9602d42d485a51b3604dc72384710a2e338c77f8ce8826f16a42d38029026d02d6049806d022201cc086802b0b4a02d46b88e5d1caa350c3a582f70622392c035957b31d2391c0c5858d11961f3437698a71b750c4622298be85ef02d40368310816b00ac27680b4836f00bc0169068816b06dc049806d016a353c17b80f31b490bde086806d1d22044401182e31cea01acabd86c4816b043401582f7004602d46ab83f509990bde04981b707ea0bdc0798d2a85ef03cc27441b78056024c036811100e604346c28d7d1a52115c279858911961f34440841f1aee629c6b086ed1ae6103468e8d80812701b404981b70782044408682f6878301cc44d8d288127024c2078d9b0782043472e802b00da39543a585d7078a23fc45d840b000e3862205c5a70e1a05542a343c58d9a16ec353870d31b50f06036840f0623639401540b58bb6) (q (ReplayFast.packedGroup 6 0x549888b5b02de088c0248b1c82df0c5c18e979f1679005600a898b0a7e049c5ae401596c608143d9804f13f204ec00783171c9e21b4438886f120a219c47882c52e921274bcd85ff286a1e243c286830e222cc429f80b316ba0d9c1e3801502de2d9c5b0874b0aa612a4c1e8296858b013c4fc8b63062e393c43788f1001e2d6c2f993c916390ae615c804f26a2129cc5587c1040a62e44d186710a4257ca15cc04f13f22d8c5988e811639095e9a8848916c6013c4fc8e4f10e221bc3f788f104ae2cc443a84191299095e02789f916c6393c436884f0f822d7c33880b304ae0c34c528b3d0266628a146d87d1679095e5af85331f9a2d72111c1f7001e027424989a125ae25fc3c087e716ca228ca3c89a283cf44a4939911e83a7075c28d41cf809219d438286130c020aac0e5c0011e1d06b683782108067013c09d92e1263e059c019937f241504fe3ce87972a7a04fa0d5ca6d0d5e5a52015c05926fe191c04a400d800e003401587bf2a7a485cbbc83d50d1e06ac855936b03ce06b405d80d71c664da20d6c1ad09aa18ac23a935f0dee4934c2541ad890e2254bbb41ab800e00acbbc868f07aa45e490b81cb0f7e06b428c82b10e72073c04893cd0c8e174c06b81ab2dd1073e34783d52a7a55a42d192b51f6e02ec0ed924d280d06b6a9e87bf2a5a06b4971977b31d1072e003953d0dc254a4a9698e9035906e60159778836f0dcc1628202836700acb2f41af8a1e0e2426741ad805609a484d41ab844a368a0d4c6f73095060e63a84eb20490036a9e80f30056485c006953d2a52127cba8400daa7a060cad6800d07a600ac1c5965f2aba06b4b6480ff0405060e0d787bf030606ac0d4871d05ca57120d4c1af0f7e060cc1483d3256a001c0d441ab835e1efc0c1982907a606cc4ae92b5035206ac1d08719040506ce3df81af305200ac34d41af806600f41e98007017506b63df81ad0e321c4c82690010351060e3cd86f5030506b61c386af0cca5bda0d5c6f7066a06a63df80bb0e42068e1e19798832b615c3b9418fa35a1ad2080c1010405014e71980532ad50586102942c823302c408c816902c2063ca3b86e3227e1aca0c7c11902d202c40b091a70f720d142e8935482c354f462c8160823302c48d38123024e04640ca838f031d065608c8127024602c489f91a7031e51dc09386b2831f1ee4a9e8727061a1cd41e980bb02ba4dfc0c485e282c30bd41c7978919e24e320a3d981054e594209fc35b0c1d04de23b83e8803300645374125803251fa088c0191395043600c948281df006440940ed8032205206ac019103102d600c87d48127006446d408b80322362042c6d9226501ce8129029088240ba038c28d081101a688798a4805702c4c89802b04a61efc38c86d50ced00aea9e864d0946427200cc08500e601a4081801902d201c4277802300560bbc0458d391a6634fc0a883a515b6024c6a698c32b6e36ca049c01900d201c4277802b0b4a1abc27e8d4f255e06543fa88cd0b1604440dc407380e60064038840f1aa501ce2068070803341340398019139e022c6a380d500b201cc049808b1a8e00644e780d500d2040c77c9368812701cc0458d47003201c42068e6b252a00ac4e780d500d213bc1e6810300021c640b083cb06d23164c4a86131bd61cf434795e9056201d42b0832e8117103c038c07300e20f54723407180320f5470780711a860354c11407187aa106472c85e9008201a4081802b00e204340b4407180560bbc98283d50832396400c8de70bd201a40a780712b9a09dc045953d0c1d022e2d4959d026a18c402489e280e309a400c40698116024c045801901da06b403888bd00d101c600c81ad005602d400c81ad00e103b60458137003203b4077812503460f8c84b4125811603b40278019012a03be00c802b00ca01ac033836705be562c32380ef1b5e06ac72983ef1c1903be02785a90b4a169c2b58b7919d629dc98885b329c6344c3dd8ca3199a50f468b40ed803203bc0488069803201a4035802b2e0603b428682df05e2394c7258dcf1c1a20c471840ef805604fc05ac3d7005603b472982df05d6383405a8e1881db1414b9840b59c1e04dc00c80ed0d5202d445a884b05720be407781251b7504fe09b82e1003104de03981370055043638c861081170434045807309d1022e086840f1a55014e0db8052810b0ba4015407387ea01cc1ea83c080e700ac04580730d5e02145418111816201b603690b7022101b6acc806c822317843ad832c810b00ac03986af010a02c485b806d0b86179cacc83110eb60c32036d0b70c1601b42e7408581160f541fa8e5c80e7022c03980851d19022e1ea807301160fd4729408b87aa022c1fa8e0e811700ac357808b113618cc1ec8019022204fcad698e9256255ac99f94af290904fe44d802b027e31646a2413f9136006409f806500ce1054977413f80560f64a89873d27c61bd46ae411181164a5444d83f5005613f4268801907aa16946dd8e550dda221c44288cf112206ac04a818b1f36162c2c684450ea2392c718847509be06cc0d4834924c23f547f0814681170f541fa84031a85021613b801880e70fd4015808509a213643858111016a01ca042c3f5010a22bc44186ed07aa022a088c8af11060fd401583d70dda022e6dd8403252a350a042c3f53186) (ReplayFast.packedGroup 6 0x7dc0078af11ac621c43f78aa51ce22b9c058813487ef54f402c800f2f690bf61ea87bf001e0bf21f9c65d03ea63544a2887108022692017c7c52a7a0f4c02a8059005e4d84284935487df0f6c90d4319813a012418c8e7130da1f9c3c093be85ef11c417b43bd8c7a185a1cfc4fd2d710ac634782b086d307dc0f98ae086ab16142bf8cc4868f323424e8a42867f02044cd42bf873e02ea15cc0b10cd9098602e81d105ae098415c8b1b164e0ab44f842b98b0a49e2130ca0717560ab45d942278b86089cca8423b974a4f8454242378c5e0ae20d2c4b3067106263e0889b00b20cf40c482f31136016419e8075326e4fea03ac89b00b20cf403a8189913601640aec1d302b308141b44075913601649bf8c5907aa1efcb6c815d02b20154c1180b1068e616c01881a507ba4fec325955102464cfc176833f02320b6c1308189085209e4324825d00ea266c920892b057e25cc0a98f5d046e08ea15fcfc7001e659203ac075168e6592130c26106a9069602a889b00b205741a380b12db218243df871326d6172428984d52e5a48dc0d282be85d73fe4afa42318de6182484140218cce198c332992d2e2d007e0078f00800b001475380bb0bd654f4ab4831d0461001605d8f290cea3c041f780050d26003c2278f2e800b3ba410785eb1e5200841de80791e6a2edc13c85d905d64a8c30d8fbf0baa0bb44708ec124ea001400f43ef9e0209ac5db800e87db57d499083d306722e4c3e0836a87d30eec3db86df071a1e6c2f38cec810f021c65e849314b50f5e3d78a691245005e7e8801724ca0f9c25784868797012c4f743c5827600cc29743c3a52a08421e0c3d52f724134c0443bf87aa3c2c82683d522590ece7d3956e80db02c403643ab9d9238ba1adc683262a411a01dc7690ebe0d6c11f803b07aa0eca01dc35b00760f548c1403b8ebe1dc43b68769077e33b42cd85ad07561be46dc803a875716b49f186510ed21d7c1d5856908ee14b4253403b80761be40b58b0a8767464c203841323190d6e62e87690ebe0d6c3b6899e8743226cb1c42df8f5a01e416f9572844b089492342c783c22734c5b82c682db05b42ac866719ed05b62ac83d5304e199c337820d074205b491143a18cce000402787972656609c10887a128160684b2083a1045e5ebc15685392d610e86c1381a107fa199c000804f29cd01b6036983b0da25652182c30516060a8c56d4305838a5c1201cc039060a48641cfc31d280d0d9e888910d088244620f5c8d5313210ccb9096a103d501862c88060807f00fc8838aa4869f094489a434991363cca044c7b71d09007e00f810701110d1624b848b19f2151457c432f81e2490a177c7c50d31078e0f187bf05de02c436a919885df078c3df80072dde1a7a0f1c2ef07aa571c0b1860f0bd260220b1c04f2de6001c84681e30ab2058a177c60f0bd25bccc9b83d505de5bd41978951299e036c149826b04d20b12197c007132e63dc1148277244e10e400742ef80025e32117d0a514820bba0d8c22f03610c8ecbe894115f2123c4f542c7858e080a18ec6670ab206ec14cc3d51a8108ce29a82328377001c0dd8609063a1bdcc8c851927864b2416e8298863b06ec30486672dd214641ee825d2c950c46206910c83771efc9d086670c9a54f43df81bb21390c06212817d0b2d0be65599519155d0bd6a6a928d08225d649978ff52f410bc604d80c9278a51a2177ca17149e0c6451b42eb94fa4a8a172c67901e10b8e17182e5081e3b02172d02307aa410c0d083f520890b8e1ea904285bf18f400742c5af7a003a160c21512361e2418042b99fde003a12fccfb002908beba08329232106c65c08c6c823b0f5419c410182025382038c3d5062e01c4891409fad462acc1948bc680e3097c000831707aa02ec2f593e3023a027c11782250362096c03841b18f7e629437b85eb249a0a64a9281b12c9108be37b822f0149027e08e831700020f5405d90010582027a12fc001062e0f5405d93e303b2047467e822f20021ac4325422f8dee1efc2f598a52a4a1ce4b24825f03630034693411d8f7e047418b800107aa02ec2f5822f313e4e2412e838b0a6e173a08ec001062e0f5405d937300020c5c1ea80bb0bd61efc9a58129023a412415c822f313e62143229389158a624c0d885192bc209748f385cf2c960e2439c826b09b613d431442b980020c5c1ea80bb0dee0474ca682db01490a3618b83811221088e3ae8767061903b6a5080ec802b00545af85390445095e309804b0395005612b8a9504465bc400a8b4c84af1514111cb65001e05bc54a82232a7a27e4023825716ce0a345ad8493013a2c745bf8b4d0f5e0c94c36428d82de2a543e0849f291a19940ec81db31f261a429d8b5f0dea13542b3425782de1f0412b98bb051a02c430491f10d1e0ac4a54428d952a150429d8b5d13622d7a12bc16f152a166c2a08b5c84472d940b78a9516c62dfc58e822313f22d8c5a687b5064a07d40078e8106464c6c5988213299e2d6a111cb7f169a1ed40b78a951cf621bc47894dd0d022d6a0b7c16f16fe2d320b7c16f163a0ae41468b5b0446095a146c16f009e47849a8416f963a4d44244804f13f24c445ad804916fe2d3473887e70fda228c437816f04470c64146416f809e27e40fb809d001e0ebc111878127aa2d7a00ac04f13f2))))) (q (q (q (ReplayFast.packedGroup 6 0x2349f18b29178a0d7c5da8bd30e6e02bc0558bf50ae6166c2c98be317e205cc08f8a172376099455882e10606040c1a787ed10de393c18b898b2e890d3ea2b80c5172a010498c97f285c302bc04693e316522f141af8bb517a615cc2cd8be30b262fc40b9811f237609945588a17079e02ac5fa8807101a202445187ed113a21ac7ad9457018a11847278bdd172a010420d831704b258a47ee426584ca4ed4a4c411f97c6013c200408d823602ac05386471562023496d811f0b3a15045f1411f82f6191c0ff80ab0c264cc40df8e4d01220f84ae483d305c20ce2046cbc50156029c3238ab103ea2fe40578bf5011a101c178408d978a02ac0538647156207d45fa87b5075a21bc478886b11d62fe408d80af17a618f42c092292fbe1a0c5f18bf10caa196c1fc949f14f62f7450b808d023e360a08dc0ab015e2f145fa835d02362f8c1c68bf9014e191c55881f517a618f42c082f1a8965f7a08dc35d02362f4c16fcbc501562fd49f18b2927da21c43f783c7156202bc4c38265942e5d0c823411b86ba02bc5e280ab17ea1ed45fc80a70c8e2ac40fa83ad10de23c408d8bd30c7a5f7c341865b07f22f742508a16823702aca7e80a6815f02ac2058bf4815754f450b8bd3093202bca9e8a17028e0efc5e280ab16524f8c5fc80af172a54f450b814702364b6c1ae809b0c8e2ac424f974317ba2b2432f831712222494498411baa7a285c04d93e317f21ebc3238ab103ee0eb443887ef2986122416840af81562ca49f1864715622f4ca9e840900025d0c4d58be307a60f3c1c58f38815754f450b8bc503160bc45fc836517a646ec208866707fa0d3c05582df156102ae05580af03ca025c3d7953d142e1264132811b186a4d840208317306d0d3ea0e924d069e2ed21fec5872a7a062c8dd87af1d0e5e141fe441185e22fe45e9953d031646ec5e283650f5e285c5ca849928450bc65e9818b178a54f450b91bb0822104c5ee809d05e2166c2c98be317e20f3c2aa42f1978a104c5ee953d142e10440c591bb0ca21f1417893a1172a515c3f388a328d63b7c5f842f18f8a4d54c4a953d142e2f142098bdd013a07dc208818b2376194455880592e8614ec0618beb0fd2202420a868f07aa0bc4c488e8913522ed41e7945b17c615f40308bf085e32f140fb8b95028e0bc4786843f1e0910563288bc52a7a285c0fb948b1ed63dbc5ca8147088a0bc2209d53d142e10440c591bb0ca21f1424f82ef29162e54a2b87e9101216bc2b9859b28b62ed41bd86b3102d1046328953d142e123c09a8bdc86eb2fd45e296410546013c5ca800106e910261ae92db05870344a2982c3015e580c8ec426597c6102459484112a7a285c0598bdd0926025c00783cf237615545f8953d142e199c0e48bb5226a0944132441188122ca4a9e8a1701662f7424981e117c618cc328800f12aa2fe48dd84012d2257a4450889d178a204448a87af06ca487c3ac8bb50e525fca204cbe30c8e10062a08ab085bf029ca9e8a17028e199c5fc8bc516520d940f887af2e86003c24c808108020b7c2fc8bb5201a0724319957317e11006a9e9743029200043338a1706ca126416f8bb506e60964068941d1e8a4b2415e988685bf020490f872d100e203442b87ed287e593a053cbf9178a2ca41b281f10f5e2fd4200804f1562029c20482a300022e54b52800f00f20b7c2c3863d282a0ff2204c4090817125c5e94409a8b221bc4788683080f18f45e9440197ea2f1450b943d17a5029e0538b2887fb2ed40e48bf0814f2f145fc83fd142e2fd41b2820927de125c31e941b172a029c2508fde814f0ff450b8bf527de125c1b2863d28362e5405385870f5e07d40a48bdd282e2fc4000967100f250540e48bb487fb2fd4a1e93ee87f317fc05b805907ee011c9f192690a8214ec2068f8117d616740308bf127de15ec1ea8f5287ef2abc2ff8ab086ab2abc0238a1486a32df42718b7685fb00541aa8579199501c6a2c83652926270a02dc07100b6003c57789e10782129c5bf8ad7154a00fc3018e8103962adc90c94ce80b7016c44d853080b72dfc56b805b15e601c45778ae70cb61a2400a836505fa2a9218cc3d32f450bf6301800f09224f6c345801480b7016c371810b81ae063a02dc2fd2da215cc1c696fd01ae5b2c0388aef15ae1ed400793e31dfe042c00a8aed159e054c02d938110d2040c42b92c704050bf676b96fd15ae01c457780d72d96003c9f1801500b621bc4788af1154a18cc0e7803b24ba2784244848281af001c1c699450dbe1edc3278ed727f501c65bf8005800a54f44f08ad703ee003c0388af1154a5b2c6b188710fde39c4573849f07aa0fda038d53d13c22b5c00780d70912127c57380710dea1bdc5758ac307b60c645524071aa7a035c24f8ae7091201c40028ad713c20274007803f15925eac57940d7800a0bf2038c005062e396cbf3400587f201c4a9480d7000a0c5cb6e400587f254f402c803f00e254a4003800481af54f401f80590dee1c54bf3800587aa0012038c3f9016264941fc86090f8a2ba41e9953d007e2a942fc89e115ae07dc0078af30f5e01c41d7945d10e2084c3f780d71ce22b9c24f835131c25004b0540718f5e1f14007831700e25f9c00a936b0dee0d94a2c85850cc254b4435830d0d7e23ac394875687f32b5cb65953d13c2) (ReplayFast.packedGroup 6 0x31c92e85ab0e96184c8a5427f84fe012c02489e484ff283c0238aa884df4dcc99c87bf004a4004c524225935a1a42103c211011908066dc931308f9079eb29926314024fe20c1cc75030644920aeca9315322a2a05bc0b70b95014e44d8059019e079c44d805302b9079e00086470449033e0c48612816f0bec0f3401b816e2abc00d8302816f02dc5f4801b0a662f8205bc205016e1bd419e83c4816f023400d853f17c1006e19480cf0402006c1aa80b6803716742cd801a816f080400080b68403191c1e3801b80362c9a05bd4e3178602dc59381ff27c62fdc094838b010661847a140b7a9c6033c78689511786006c05b838d1e8502de0c580cf142a25bc100401b96fe2f0c5fb8365019e28545e88081016e2fbc2c8834f00363f2c1378fa912a212649e084a71fe5006e5fb8b7f016e2fbc1a78bd1040e18fc0678a15010213447d489510392033c50a80811f5225445e18bf706ca3f2c3d781ef176605c490f913508960b7c403880d04a2215c3f693c106960bb45ed8f93013a123c13f801b018502de0678a1517a22f0c5fb8365031605cc05b9547100e215c45f896317b602cc33893c1283a0944a28434f819e2f445bf8bc306ca2854139834f176607244a89114869f02041b287af03de487c22588070d7e215c079834e840f033c50a8bd101022dfc5e183650f5e07bcab98bef0b223ff413991dc819f033c560820717c21504067420786a2081c5e143518dc2013c1d187c106a20b84365968b07ba59641ea836b07410d4602780010a622f6c5e88317019e0c0c3e095292e020d44593925317ed0d463e095292e023e2c5938bf712c62fba194c08917a10c0e2a08be085a70c0ca2c40b7816e25445e18bd10f5e02244fe42a397960c9c664420f94e6291c1938a0e83f745dca9541d79a160d420dec72d07510656371951e83031dd401d8776822b07bc075c0810779031e193860113260ebc3c48908811302249f180890ae6031c07596610302160408a8d1f05ad04563238ab314320f4c02c83cf0229060604480eb0c8e15cc554952707f104560238f0481d715cca7180eb0af6031c04485730c8e54a404681d7022a2f0455180612cb50456a94808d0f56060409481ff01060454a9483f8822b191c4eb8aad12860be42178aa1155e07dc0de83af0e5a126c03c88692fa6045435c88570caa50fc54e4181aa5204a4046819503022f020cac647065206520ebc991011106565568181871629ea075c0892a52023432380ea818f54f40638181032a075c2c08f8083af54f493441958ae602240fd9846830315cc04481fb0302611c0464181818e2dfc027953d0e0a06542c0818117c22aa45de81d12f9a197431e9794832b031c0278be50a862aca063c04f011254a404680c701d7151455940c7811215eca94808d009e031c2a28aac818f54a4046804f00c2151429c8aaa811306540448573018e2cac2bd80eb1649031e0ca80890b0e15f40638bf2832b02244aa8b210b0e2f92063c573018e03ae0758a8b0a9214ec1d640eb8a9203ac1d640c78112161c2a483750ae6031c075d8ab0329031e2a483750a762aca044c2d30ae6538c2b983e10b0615f40638089141e020424c80eb011a15149ad8aa881d72ef45f098ab1552011c8d4831724ce2b12044c57307c2160c2be820f01d601841e38aab0112065629c808c81d70f842b985830afa083c1fc80898e6a1b7404488c705460efc2608640818f083c0638bbd078e018407540c7841e031c507808109321eec9ad94250b5e2aa40eb81db093e011c9eb8bd70836192404e964f0fce228ca3493c3034d031e0f8820f0f760f1c030819513ae2aac24c8081284a16bc0eb81db093e4f5c553841b0c9202741ed846b11561fc406393c30c61065610787350f7650940eb92cf07f21b740ca83b6841f2f7c5098499010261bc509820f093e2fbc1fe96fb17810ff61e38aad008e15148d4808d062e0c6cbd28ba2841f284c1e38aad008e2f64253809d0a76593c5f387ed2df621bc5e083fd041e023436e86cb30e2100634784bc87fb0d741af8bb10ca251ca1f0c3e1164215d459283fd0dbe0e344c743fd8ae60fe49ad8a8a87f3151404643e187c202341e38c1e87c315ccc2381d90dba0f1c545853b1646635c37a96e12bf63f941db43bf894a609cafc43ad96460184592437597e601845f64161a6264ddc0b0434fb1be080a181d66f27ed0b8637b86e1066a54b2110c123044108eeb7a96f10f1608ea0cac6f303290b7e2c3967306ca525215dc70f011907e609181f88547166c1ea850e851f1d0c18642378c4a08da142c73f294905be323816e84cb1ec491f422591360aea07cc3250c5902be07c80ae81131b7404441378bda04da0c0c181034d07b60f68284841f07d414741a7838a069a0cec20f1305047e89186128237001c11241158546045207dcc112c8902be291966530bd02aea7a92632721029e1ea8ffa811b2dfc0558bf5178a02341518b952c820dd40ce80a6811b02bc5e280ab17ea1ed404693e3165207c407d83ad10e2203c5e982df02362f8c2b9859325722fc450b892d009e0424558411b81f602349f18b2902360b7c5f18583079e0f4c8de40fb811a4f8c59487bb023602ac3098bc506be2ed439b8bd3023e51cc3bb864f0db21b8c1e985cf17c622642c180fa823f)) (q (ReplayFast.packedGroup 6 0xe94134947104ee3d3c0cf8243154650cc11093c3249a4c2400d87970f3a19a433e83912a2e25ca15bc0072a1d0ac644d80df04520a8e003918682cb13e40b2425f891e524210bc1dd1f2a054a0cbc3d502db460c029963880a301447da840f1d4d01460b680b1032e01420b6c05102da065ec12925705ee58e20b6c0cd00a315bc22985cd02da085c0288693032e129a028c16d00a225ecac342178b9a15bc311916102da59c20cbc4712c7105b644d856f0b9a114c0b682170ade065c2e642178ade114c2e684710d26460a0cbc6230ca64d6c02c416dab66129c977869526a901462e684530ade462c7da816d00a202ec259893482db15bc2e6862322c259c2028cf290c46129c13a826b0ca645d498390fb27824f8c0cb80508063057c027933705e600c4179815f0bde1c8a018c05500624dfc62c861304220e34046981b12a248040b680a2838b0f041d5959c837b2c6c14e89f6834715bc12f419f9e9e053482f418183e60ca2036c01f00da06020cec5e90c22183c34781a30175060679a819d07aa3ca422b84411e620604796419d9e5e3cd4228844d1e6236bc794418183020f54780800f176e3a9cb1b806b11660ac419685ab07210606349830881eb420426980f518fd047e37b933882332b6c568835f152d01a699e806907aa001c9b9811f071a0462034c6930d1e1ee40068069037612f40c48131a672497a08bc205001102f61bd947280fb01f40c08d0102660a8c686801b0642045c687819f03a204c45b98c9d28b221b442780bd14e221a441c82c1034e540c10b82ff10d623ac42b8871101e07141b287ab137a06f40e48c7b0e5a487ca278ecd056e4b0c0ce41bd803601f41518d0d0642060468081171a1e067c0e8813116e63274a2c886d109e540c10b887110ce02f40e2836514e207bc4dd8d0705aa4fdcbc3825707ae0204952419f830234041518d0d2de214f4581418183022c0c1518d0d022e343c3d5813116e602f453882052de232740e881c506ca5164438880f0622386c0cf81cd020650140209538830302f400d818116fe327203ec01b017a316c03e8b030302327419883b880fb5bc462d82a31a1a045c68787ab02622dcc64e81d1038a01f4bc282d5250e31ea03ec1171a1e07140988b73193a0d9400d82a31a1a0c9c0e88c5b06661eac05e8a7103de020403e8c7b06e643e203ed45910d623ac434885710e2203c1b2872d108a06f4a27807d1d964b0cb1898532545071609881c516e5045e1518303266e32740e88d0d069204c45b9801b064e045c43887ef017a29c40249047018d0d2624483148607006c05e8b03030232741c180bd003606049828c9c8547006c05e8303003602f45388049054662ac9a8857309120d3c68780c702622dcc05e8a710102411c3f487ed101221bc1a4434f867a17bc72f4349817a29c40988b7303de5644a2c8c7b06de3272181cb0303025bd464e41c58b0e031a098c1310c8e2c0a098c0bd2dd632740c0801a817b013c581969b017a343c0988303193a0744104801b009e2c0c0fa87af075e14ec6808869107207143e098b10d0233949e9981d05ea316a181c00730ca013c58181310036012c0038f810c260d22098c3170262543c64e4131809e0c0a05ec04f16064bf464e81f527c62dccb4d87b7316258549e981c509423394050865f018e0e6413d804f160615cc2c98d0702e61074b5794cb18f604bc0988c5b017a34020c0c18116e629c40228325054e07dc9f18d0f0f5e0ebc43887ef10ce0d546728351039a026c0d3836b09120d3c062436ba7c6343c0ff98d10b6249ec683857308364fd21a8c32514e20a9c0fb818116e64f8c68787af075e21c43f78045069e548a0c0c0c714e202040c0434f94e20d3c1aa835119c90d5615381f7008a4b5c24780c686a30c9415381f716e64f8c68787af075e21b440081ff00f2011406383551a0e0d441ae836118f64e6c0bd89bf020649942fd898c86ab0e2ca4f435183ee1ebc1d7887110ce15ec39594fb08aa1124a9a8ac8869f0c445384181864a29c415381f7069e1fb44379459074e045c1d78d0f06ba0d7c68687a918f61b7c39b800703010d3e5388045054e031424c80c685bf020416f4329813626d2188c081018d0c0e581832500350bee3bf87850d0d0a8eb7a81d084af0b4cbc3854b2891063e188911682df168cc5540f98c064b7a071c49525ad031e5e580c70092012c52a804f00b5031e0638bcb001e05bc000805b2dea321c0718a552a7a14c40e28cc7196e197430184911329038e00796f5190e0c9478080f9198e038c65b8493013a0f045648ccb08020c62071c49f0cca038c09a40f9864a3a0407c893f034e084ca678cb682df031c5e5800f009e4d44ae3816f14aa321c0f7818f198e129c3018e810f6a069ca67821328ba61f4c17418f818e571c643804f14aa2f2c0dd8953034e32dc4d9987d189d031e5e5800f1992095ca9e8a55018e0f04024849f196e02740c795e9190e0a8c4bf425784ae031e24480c72c8e1ad212bc18f018e095cb4f8c8684af013c52a8647002a07bc0078cc9198e1ec4c908bcb0546264caea865d196e069ca67821300925172063c7c532422f2c00787c9018e095c02d40c7818e1eec66540c7998e321c151804f14aa648466487b3001e07dc1d7886f11e22f2c24e87b30782) (q (ReplayFast.packedGroup 6 0x47e01e89e8822700f4525410f8d86298a01ec3d50079036e09f80c6819f02c4bd98055837602c490b83d5017616d415f93390dee365a016c02d000100c61ea818e805b001c01681d311360562016c2ed019e0bcc016803100d2044a016c12702be54cc091929507a60b6c02a802d01b600ac0b140db913608440878973043e00ac4a840cfadb200ac44d80f3252a0bcc067981b0e46081a028c0db00a20f34b2b40db87aa3ce2028c11f0cea001c793825d00a23c0c11d890d243208ec00380db031a0834ca1825f23ce0eec13085e5279d098676c800722da48541498297128609a4128815103f64764090826084bf001cb67916d122108ee00383b108d207640ed936f2d9e3484caf82971db208ea08fc0071e4e047c003925f1e0602c47a3825d26e6003475483d50c4e3ce208fc01b24323b62052c11f0149097612e83d523a9097612e83d5016246841ff425d87aa3ce47a38f3f089a003c78141a98f7e02c4ae29321274206a212dc25b26e6497a12dc0b12a61094e12d93e32a7a55a400383d522f2094a12dc0b10a9d094e02a8d4081e303c47bf423181620df2117c0b107aa62547888f0508b6110475192271e1106fe1c581ff02fa165411781bf02525362117c38b038206fcc21877d18990886192939e83131efc39299190c121a3c39c832c80b302c4a9b404d83e23a1c16983650892512201ec03d11360144bdc403380660f54b2b403387aa413486c402f88fe3e92015c04d005e08c424f83b92a7a02c4015937f00b200cc18e8189312a10d4110822f18ae253c0a3853f0f8e3f5411e4221aa7a0c7468a947d00b100cea9e80590c8e00cc015823107721f1405895370d365714c03940b2a7a08841174231893e02c4a9e82312c7a00ac9bf8189312a10d4b43800f21fa0fd487d42318f8a02c434d8cef230500cea9e8059040a127c63294970be200ca112c231044908de05887c5256508c6058804d0462001c1ea80bb2c9209ba0aec15d1d6212fa118c007063908a680086a08413020412f41e78e5a500a06fc59306ee49aa058c0b101be0f544ab83d501be1a4c19c40b181be001c1ea80b10d26460c3468695252a0824003953d0c9a079c349821104ee09d41dc89110c8e0f5432880df2a7a043c880822198ae2d040408fe28413037c1188253070e47320f3d23925de650a0ebd935249902c61ea80df01620fea06fd04d0c9a001c0f3925e811f61bc1e9404f8022485201ec051132e075c028808f009e533c9e0927b29ea319c01e825d1fa260e41ce92d4809f003c06f8051009e54f4c58834483af54f40eb80df001e125c00d41d7809e54f400080df001e122c24b82b70a6230a464a416da43e003a06fc05103ae010406f81d7008201441ea8a3d00a254f490c81e32a7a075c02080512dca001c90c94a302da0f540278611122217a4b3b41d79136014406f8051000e08a4797416d84e6023c00385a0827f016c084801481f35e3c34140cd8c7a016a028c00716fe013c02880cd2fce5b2c72d8007009e2dfcb6583d50f821284bf3995d02da082444d953d027d03360288b7f009e08dca9e80f927a2226c25080070c260f541108209308e0fa40668acb2cce075c31e867a846f54f407c861311361284104816d000e0f5411087c1027f04fcc528613308e0334af18656832f17fc301808c81f301440038b7f0942226c02783d5067265741f6891080a303e444d816d000e014411b841907aa065a11bcf33081a07561ea8f28832f001c44d816d03aa01461ea805081f3001c11b8b7f0942226c244804f2a7a003c02d80f930b22ee207cc0f90036308465e853b199e096c41e88a928620f640cb425b801e0a2cc0e82132cf6315207cc1f5001e635443788f101f22f241f98b8881f3003c07c94dd183509160789674846f05b4104889b2ff1067e31e82f082db001c13b819f0942226ca9e83ed07aa0884114816c844314040ce86ca83af156c00d419f913654f430983d5033e08a40eaca9b2319067e1ea953d0c262dfc44d9077033e5e8c15485ff0119067e0ea819f2a7a184c5bf804f003624041089653032d07561ea953d0c262dfc250889b009e075400781d712222404cae82e52b45075e44d953d0c26075c79684192335075e44d81d5001e54f430991af01e2110462341d5aa7a0c3a0cfc4a12c6e5f3a0adc1d705f902e633c801a8053017ca589622804f00a405c80270bd2183c0dd861082ab0684b2981d481730a8c0148027209a3d3c2f482b107820c5c1219653017618344a895c702aa3ab2013c22500520f0401380b91e0e19f205cd1fb00520f040d0801b048e3d3a013d1fb00520ac41e081a12ca625447a790b904220e8c2ef801b0cfa009c13b826b1fa6437405c82ae8053255c1e080290562056c71b895082b747942018f4f009b26b40004029800e53d48f282b10782461c1108fd3048a3d3c01482430172013417682db237203441d28a0907024a44842404d878208847e98f4f01724b9c8c3824304f60ac482f819f009a275c3ed96df24ea08dc4f890dd02b6588c13a91fc848b0884a7a8237048a0fea11bc3c104d608dc12d82c4848b000416a93f305ed08868c382b1078209dc13480f304420bfc12282f723f50bfe17b82250cfa006a17bc0012ba20b5614893092d6e4ef2110c2b101e6461c13991b90782) (ReplayFast.packedGroup 6 0x7e42a283fe80c7022c03183bf00420a6c098818d005658a429c83e88117008414d8063026206342a2818e80c7004c982402580c6004c012930506a10096009930504220efc01287c5014100961df80b1004a1f14159406380420e8c14d823107590086031808b0422001c09880210546467c087408b8262022c0039373008b00ac92f4021811602c4031801302624c140a3804501da4034c03800f0042012430280f081db01140989372808b004c9828063054e03b422480450262051c29e97b101f503b60318211054e004c982808b016204d4606809d026203b40a3404580c60a9c0099305011602c409a8c0d013a04c40a387c5014208440228ab501db191c59781ef0092124c03481fd001e020406187e7117e14fc4b181a704fa304a022c063042204c40a382a717fa0c8404580b10026052402280010682014479a806d1e6e096c3a681fc814302c4879408b80264c141d6406386ea004c98283ad016204d45c5809d0f8a111c007806327c626bc1408451186e2e4436b83070aa9018e098808d07e2004c982844f00264c140078131011a018c29f83f280c7004c982864708a208141ba8b8703ee0eb4098808d024e09f44838b91209610e2009c13106ba004c04680a10222062c0b88063072a0dd40f7837f071a0eb45c3844f01621ecc09a8b8b013a003c61b808905be03b4225831724a204b4361823d034d018e1bf80a10222022c03182a1071a07f2088c01306fe0e2c22840a186fe004c1b983dc8117004c03182a50036022caf4834303de062c098808d0f5602c4150835d026a003c04493d9080209f422586c307e5022e1bf81710e5a018c0f78131002602343d582a5003602c404d82a1154604d45dd865f02222e6c045880702d9022e098808d0f56215c045834b0dd20ad499781e280c7004c1c5837f08a20d440f88131011a1ecc1c6844f06e60f741d6835d00c60284434890f2e6a079c18b820f00565b1a050c131011a215c045834b0dce1bac15a96bd06d5018e009837f075a02c409a83030142197c1d78063071611441b983dd02e20e34227872d06a207c4098808d0f660d7415b83fb08120444438886906d655e4045853d025a1b9c0f1966b2ca617ac364401386fe0efc058838b06e60e340098113054e2cbc0fe8c01026a303404e849303de003c040921f00925d7a089c013071a0dcc1c583bf06ba04c4194830906220e0c15183272ce621c4435886711d6079c0d38113016204d403082ff065a258c007411382620a8c087c5390561004e1c6837307160d74098829b053a07f40de8345031a1eac3968171021e0fa4374808b121e079c1dd829d05360efc058813505ee004c13e89ad001e3b9408940138536107c0098448821f0e2c14d81bd06e60a741a28171071a07f43968131031a1eac1df80b106ba114c20f8449021e0eec09a806105ee044c050828304be346c167932e821f1eac0874453853604c414e818d071a07f43d58373068a0e2c0de835d000e2ea41f981e7121e022c375987904bd0a0605880692da5022e396839910ae022c140944e88a32c5458d82a106a9113e5e38b97054209ba1eecbab170a0a8419941e3971e0df2098c13103c65bd41d642d9891a0bda0f1c00703c50b1e36a82d90a0e207c1138dad1371078e0f1964d058e1f0472d914f1f9d0b1e0f19320836706cc00d41e38262486409894cf02c6078a148c2911fee06ee0f282c683670d541568b1a826306ec11281b3000e0034347844f00ea1efc1ee8130889f02c490b851930e911260c7829d156904c6c528130888f02c4244849325664a145c54445862e05a208bc273260a045c1a0444388e2058a21fc1630852009a21cc17305bd10d605b80c6807b00f4ab84155807a05520dec03d0379071601e81c4868f00f41a34429807a299a107c03d041d109601e9752879700f41e54423807a5472210c03d20f10c8e01e832281cf00f4073427f807a09fa02ec03d00b907f601e81fc80c700f4031441f807a3b4a043c03d010d00d601e803485af00f416b40f3807a03ca183c03d060d105e01e8fb6882b00f4bb740fb807a03ea209c03d0aed104601e974c881b00f48cb440b807a5272204c03d2e39101e01e89fa880700f4ae94401807a1bfa1ffc03d0c610ff601e9100807f00f401f43fb807a468a1fac03d15750fce01e993087db00f4bb543e9807a29221f0c03d12910f1601e9640877f00f48b243bb807a4e3a1dbc03d12850ec601e98e8875f00f448643ad807a25421d5c03d2aed0ea601e9568874f00f492543a1807a56b204ac03d01290e7601e89e4872300f44f54383807a286a1bec03d14210dd601e8a0286df00f4505436b807a28121aac03d13e10d4601e8a08869300f451f4345807a28e2199c03d140d0cc601e89dc865b00f45134329807a27ca188c03d14590c3e01e8a1e861300f450e4303807a283217fc03d14410bf601e89e285ef00f452242e5807a27ba16ac03d141d0b4e01e8a74858b00f452342bf807a293215bc03d13ad0ac601e8a24855f00f44ec42a3807a28aa149c03d13cd0a2e01e89da84eb00f44f6426f807a2862130c03d1511097e01e8a3084bb00f44fb423b807a27fa10fc03d13a9083601e8a36840f00f4514418f807a277a0c6c03d149d058e01e84a682bf00f45214159807a294209fc03d1425)))) (q (q (ReplayFast.packedGroup 6 0x8142d18127120e311414a8c8b02be2ee4024801503da02d46429311191a02ac739831718ae302c0e98fcd2fe50356041805b002e035c1e3970a8183020c02d801701820f1c06f40c181823234041805b0c8e00540f68bb902be2cb4a5f81c918150306041805b002e09f419d40b5802e32241ed815f013a003c5dc80490106016c323801503da4b5c3f388a308de1e3c0b986ad0a3a02d2055cbb90c0619d40af80490106016c323801503da005c644800f00aa035cc3e935119222cb46228163297e04cc60594cf04b2084c08188270499025e29c8c8e8107005c34e40698b2a49aa02acc8f1a4a005e0aa805b16320554000815f1772012402a801700d2014427d815280d3057c02a801503da020c1a38bb900923234007801729aa0f64a178c8501ae2cb4a5f8c0b016619c4648860302aa016c1ae82970426025c16881cd01560934415880f138601a2055d4d50e020c5c163952c812f180c3f588290495020e00b808329aa025c19a995c812f051441f87c50cca127cc3498a50712473c31592f8810705545a9406985c2031a02ac01703fe01543e095292a4e0bd4ba74055991e191c14f402b8a82031a00bcc4502be2ee401580611916055402d80552fce07cc0978121002e020c0348c0b012e1fac3f3884f0156215c6488c8b002a040c1288259289e318a04bc097118631145dc802b00c2322c0aa80552fce016c0908017192215146479529002a5e1c25486e11c7102aea9492c112e2323c3cb81e13142544204bc15500b62ee4bf3815f188a04bc414802b00c201540f98c8b00d2302c00780ab09124b5c0648c85012e19c424f8c8d0c0652d414b40ab82be003c0558c8501c608dc6464069872e003c04d80c101921224a7e801502e60354077883b109e01a2041cc4502aa016c09797e71772057c03c8083181603ec060c7eb0fce213c41c8068810700ac030815500aa057c02d81f300f203043f38c4517725f9c0908017025e322c1cb8157190a027405a817302ea005463181ff0b3a020a0abc15500b62ee4bf3815f0056018402a81f300f203043f58829001e02ac24f8c8d0c06093a060c15f001e0304062809d091202ac642410382e631141cb815f117e02d49fb809d08363e646424017825e057c0f98061072e003c08181570ffa1ffc4018839109a20243f680691816005c03c80c10252073400a8295033104860aa805b01ae2c6200bc15f03e6040c0ab87fd117e01846458c910252048400a8295139a05cc4c4978727ee02d463184a90836027411a801719090556015813b000e08f2015c0c702aa00ac19e85fd018d00aeb14802b00a62e4c2fe4155818e150402d4147867a57d2010c09d004104d609897a28257002cc698205236d045e7b1827f00a1044e08980071cbd044e36f87b7228664dc00393fa82235f541fb404d8afa0132087c1ef041103ee14e818080db001c03640f182620f12076c0b1274100ee003803a81cb02c4acc40a781625c62045c0b1088501d631181ea80d30a7416040558592057a010c48d01c900660918e1c800b00641ea80048033029c1128ae0800b016c002818f0032022ca948ae1152600340408001154604c4965401980b60084002818f15b60f3c00c800d154604c402a807500924ee202ac02100b62b6c1e780190d1e001430480690dea1f0438c800101da16b418e80bb03120154962993f0601006602d8ae1003210fa076c0050042000438c984703b20674c2d4021800a1f0401040eb88321af2010c6f52bdd001601080eb031e01840458adf15c202c43e289ab05de00145498ad92e0e020404e8555079a03b475b8fe3301e4032076ca93000a02c412993a115ca4b9455a4021831e6254075806101162b8405889ab154600040028049044a127c1ea822f08620a7401086bd063a6224a6a811681d72b8c29f8ada814f022c56d80eb014d009e1e7802681d7063c00c8ad9092a022c56d86750f821bd45b593412e9e07640ed985b2bde17d4add963d31a60f4c01382390d5e1c64cab81c48033022c56d80190f82029a00cc08b07a6022c56d80a700b6022c56d801927c62b9431e977b03fe16dc9e686750dea03ac0d5847708f2132c07683b5189503b61798cf481d7001c365401980b603ac3dd808b15b6016c075818f093a0f3c076801907a6016c0c78a9301022b6c2c183cf1fae0e84095853f18fe1b7c57140eb952601740758ae481db0f4c013401981162b6c00c80a78a7e2b8a00cc5ad1526164c56f817300b6063c040805d01162b6c37a83d5014e1bd40c7849d011619d4294985b1fea04b455a88410031029e23b84790446132c2dc92a68117022c07692c100ba2a4c02d80eb15ca166c0308adf011603b4960805d1526016c0758ae50afa16cc2d781d92dc210ac7f880a715c6616c36e847125a609cc1ea80be814f1c1430885ff065e0ec405340eb831e53bc0758ab5296e2b32076c7c115c602860c781cf1545022e0308adf15b2022c3dd87c115ca2b8c02d82190e1220ba045cad9031e027424a806115be4b04549808b15ca1cac072805a811719d4c37859b2515021e214808680c704c42104025af46004e003802d07aa0084012829d00260a9400d929700c6055419c4063826200b414c402580264c1401283ad00d2018c016808b07fa0f54009815503d1022e098808d0026) (q (ReplayFast.packedGroup 6 0x3c268826904e603cc0018527204a1d34004807308ae01148154009a01e186c8128009003a00b475e4003803200d402982770106003c134827300ca000c895802309a20174481887911c621dc93a85d921a6019c89e95a90b3a0052033c59d07610176220913d008b028c1e040098bb20172001c03504ee020c00c80530e9a001c033827304d2003c001809100d60034041874d000e43ec86585d700ca15cc0798079223e1644982800919222cb400a978528bd002604191ef0b56414c974815100124bfc0224003812a062c26890fb0e1a16ec47f87f9000605240a680011e09019e00c800f00ca16441398269001e00d413b801900a60194041874d00ce03f41e080a3088203cc0538091260a414c28a92e90826002429194d51596001c87f40a78b3a0252051c06b11660ec4a7b8599036a222c96880f70ac617247f082cc80cf185430d8619219a01ac2c8843680cb03cc28b405da53e240a029c27300660f54006805324a900d600c8273006303cc10140198032003c36d82dd05d209a4139827701e602541d483b107420194710934900264c1400686e1006a034cb638053006206b44b94035810600049918a9100b6011487c4019801e1b6c37082dd05d209a4139827701e602441c0863b006a004c041859d005a0064991805b008a43e4882930b0ea22b52022c00d120218f404f8b12806b4d24984817703ca0402007c26904e609dc079804500ba019c9f1809107a60b74007801302620ba49e082912fa2357437292270d5606ec903906f269e00d400c828d124d019e02e804504e6025403380a300ba01140098c432c35028e16e8e21260a00342014067812a019c1d083b100ba003c1e9804504e609dc07981dd0a9a028c2d181310ae1028e0069305135e5ae44cc81d080bb0174139804504d203cc01683d301464f8c05580a724a902ae16e9374814f00b4003816926460462051c02d00ba09cc022826901e60b7405180a70c8e18ec9ce80072645029e9828b472b96168c4b640a387a600b4139925480bb03cc02e83d30305017602e80451b5e000404cd7a3012f00348a3405d808a00b407982e902d101160798097014e09cc04c809704d209dc022805d07a60ec421a405da60a0f4c1d880c700ba168a022c045040a09cc04c827701e639a467083a108261cc409c82cd04050266323804587a6025c0799031001a0114b7583d301224f8c13b8097010609cc079807900fa031c07380e90c7a126c58383c10132028c039814f02a246a2051ca7b086611c41e88d308133003404b8277008a031c13980f314f60f4c05b800125a264dcbd1404587a609cc982809904ee09cc1348097008a028c13182d3160e32840008be5000e0882051c27704e609a404b8099008a0ec406385a3260a01769a28366808b03cc3bd80a307a60034089807d00f20e841d883a9018e535c489943706ce01cc0d3811907324c142c9805d18fa101c3d8809b02a2052c335810d008a2d42053c3d3206102661e980f32062025e0068013013209a4139800728e2025c1db854301e10266006809904d209cc07981310026001cb78927f03ae5d8484a81b7080600ca052c0a5001a029c5aa82a70475029e15582a904b9029600681b28133003413980f314f65bac1e981d1254e5d641e44097801a01f4009947107c1020e0168f1107aa020a043c00d00a5020e207912880ab001c0b4404582e231a2006c007008a127c016800d24be17d41ea8636804b00940b4400d8106015400680b107aa5a1a02ac0550bf206e4043805504920aea02ac08307aa0034058824500aa253a043c00d010600b405883d50d7901160418045247600b4cc240838106001c016831d0026021cb298336810f00b4003925e8107001c01683d50176069451e406d86a2012c0c7402f81320322006c00d1df202540068007005d0036003800c80b30fac009400d80b2003492f87bf043a06a499c80a50dee1c84358822880b30f5405d937307aa5e8c02c80a71a0a004a02ac31d0025007e0ea801f1e6a01540588163010e3cba02ac01f1e6a09ac78093c10025007e02a80f3003d01561e68054803f0f34036801f08823cb422680971e5d01b605d80ab1e6e01b404140ab815601441398054815702ec1718f2902ca1d34753801f08823cb4780806b012a0fd4bb893e30821025e259963881073ccc7808211017101563198b3b003d013e0038024807303ac1224025af2e049c0169629040a191c9bb816b262605848db802531563b6c9ad93553136105ca7187930f2e00e4027856d02b63cc4207918a809f0e6c05780ac80731f1c01c833908fa02bcbe884d2807360ec20280f4804b08140168647024e04ac0b0816b2f2e00943e280bb007203b41164025805a049c323812b2f2e58a40708055005a5e5cb148339026e4fe4102802d236e5e5c027802480ab00b40938205236e0bcc3099629040a191c3e0935100aa5bbc0678163015a0d3c2d14055840217a42f88724802f005c04b80550b220cea02ac08300b601549a8848930fa057c06b87c1012e15cc0558647002a07b41028bb9002e322c2b280b5190a4c446468b2d297e302c44a95af32a614d4119930d0879025e041805b002e025c64440ab8106016c00b8c890156025ec5580968157020c02d80ab091226b41a340ab81820354041805b0c8e) (ReplayFast.packedGroup 6 0x7fc0bd83930f5a53e4096800b012249847f0829300d20a2c377811f06b21cac34284ab0126049417e88b7091252b428f400b83fe0d8419894f90182197402d863d02f60d74a5583930f5a527c08f872b0d0a0bf4013800b07c6050c0a0843705260a2c24086ef09120492013c1ff29fe620416d8e20803b03043d6818f2762071c06f9448803350f402d4011808600ba002c01105ce0012008c005009e00141c680d72522003c1798011004e00141e987bb0b26006400e93e3309e5c0c01e8e69071e045c0a984f50071006600280190022164c2d6802727c6001c3b8803b0eda2dfc1ea8113009e00f4b6589112f9a0fec0ae8085067d0076c6795550e621dd2002c007000a00b40b440058032009c00885ad252200141e985930ae64f8c00e8085254e4a34063838d0226080c15e8003005a022c0fd839d15a22a5c56d80f7243a2c12045c02d080e046474f808101510216bac9299073659e4263401d804e004400283d30b2600749539759071a080a00ec02700224a4400283d327c6031c1c681130f8e000c016803b05c65eb400f8e69029e0462002c02707a6022c008875d0032007436f876d252216b401387bb27c6016404282232116059c06d8b0b0e02121400280032d0d00169f180270022036c2b980cb0f8e27141d5840d0212001415687b52f0a0a140d8408b8022006400e86df252216b40138059010a088c845816716160b8c38089108023001c1c680110ef60bcc3dd9355071a4c1c0089473135e009c9f18003087656bc1e980bf01b6085a008c38d0226009c00c87bb0c9e023c04a808b086e00449bc935506da2c2a04ac0b50032016404a8ff107ca009c3dd838d02264d5458540b58032016404a91330f765fd42434095871a193c3dd85c504aa4b4a047c019071a016439a898f011e11ccb879132811f1eec1c68113131e1cd411f802707a6193c047830d2d4e0e1c24287030be2004c898408f8032023cc4b8058811f000c1c6877b0f761de43998255000e4c1c089802727c60f4c17982dd0346089c9ad891080d7181403540278dc60f5400c80590b361eec1c6898f25a6171c49785b3035e07642fb4019862a006406b80071906023cc6c859b0076038cbe696cb092e009a00cc31531b2166c08598d90b36006405a83d3012902d61c687bb0eea1ccc26195af22890066c6c8019011e02560018fee80f3063405680bd18da323c03c8b57022a32d439a8095071a065204ac0bd18da02b40c68c8f00f22d5c08a8cb50b26020464f809506ba26bc1e982772d25025603c8b57191e327c05e8c6d015a063408a8cb50b26025405a810926b62b8a05ac38d03b902565ab8c8f193e160c65a818d01024d6cb818095071a3f2a03cc0b5031a191c57181f3015a4f8c65a8c8f017a31b464f8079182e16540ff85b102fa16540ff838b0382610c53d95e10ce6485203cc607138e23bc03c88eb293e0d742a840b58c8e02d457140bd830e1d0405e97f301a502f605680bd196a323c0c38741031a072460b865d013653bc3038b5711da20e414482512f1502f60c38741030a1eec2c9968f017a4d0ca90837b0c9e1aec07f86490eee44cc24286e31a8902d6030853b194d019e033831f0169036613a831f041902de05c848f0161027e1ea9140808b0cf41028045005a46da022c13107aa002c0088ef901b262ac136813b0241008e9f180f32dd603ac02280b704c2008c65a8047093a04cc8d4854100f2344466f859d013d04ce192808c825714ec65440b78a8a011204fc3d5000e24ea022c0f30782016432393e32dd603ac589809f01e6191c9f1804505ca127402d83d52dd62b940fb80eb162617fc4a288f70cba14fc29c8633157a2c1c58693c10b3a0184ad780b681d71f04b7580f30c8e4f8c0008007026e04ac00f8acb0dee04cc0228ae505ca1ed43018e8103ee06fc98d81cb157a2bf407380eb278219c412c828e82674f8cb7586470002001c09b812b003e54a41928132826f191ca9493e317ca150455941338a823282095c049079503ceb7593e301e50486365839f107d04469ae8087028d01ae0cb801a803304442c995af27c61dbc3b6806b003104462c9876f0eda3342006c00d087d0436006946080fb003403e401b801a006a081c00d02210406006836881fb003421140fb801a0be2031c00d00c503de006830481eb003419140e9801a03a2079c00d05ad03c6006907681df003420a40ed801a3052075c00d27a1039e006993681c7003448040cb801a032a070c00d01e1037e00683b681ab003442040d3801a0e9a067c00d282503060068390817700341a440b9801a325205ac00d161d02c600682be815f00345aa40ad801a32c2055c00d1919029e0068ac6814700346554075801a081a039c00d1669019e0068c6080cb0034570405d801a329202cc00d02c5014e0068c20808b00345884035801a32ca018c00d1871008e0068d22803b00340b193e307621dbc3b680230b8657f413c801d0eba11ecb004023a7c61d9c0e183870ede1db42e7935f004500763b381c3070e088c3ae876f0eda4d3412a935f27c6164c2d6801d004710b400c401d87660c2c03a4019812a09e2007c00d0c25002619c80592f45000e13b8273001e0f7c1ea801904e600c413480030026006400780f320821452001c3d5003200d402982770106))) (q (ReplayFast.packedGroup 6 0xdc0888018806f012c02a8049002e004c00780371845006600b80550096012400980050072309400a94590c0621b44148019064a093a01cc04b0c06015424e8049000a005c00983d50042020c31e8b39010246a41928327157a011401c40218026008200ccabd00322a32021c08300a60f54039945906ca02042c3887125b21134021910c80ab004c18783d500ea012c00283110c7a020c010c2b90c3e44c2008c603093a01240fb87b528b20d9431c86350b0a21c443593db25b2203c3f788eb0f0a196403d807f002203243ab81cd0d8200840cd40378422084c01b404b80962c543238001000a2e5c00d8013171218f41ea8083009f0ae4bd1404b80962dfc00b404b86ea006c0028b97287a2e22021c48904e6027a020d45910e2219c40783650b0a1cac1eb892d09ca29e201ec01b00ce0cac19080a680770a9c156801a80730a8c59b8c3b009200f201bc3271ca100d601288f6804f0124025800a804b00d4013838b062e11fc4888025006e651c1894037862e003c23f8001023a4fe4013838b007600d618b847f12222c2c94c928d037e5d62013c12907a6003c00b81230002038c1fd82ad2f45009609e81412c06015a010c1072669005e00b80410042001c0124021802e0084024806c802f009c0108603004e005c24b8037006a04c400283cf0072010c01e835b208e01145728ca108ae11043f387ef117e23d417d88f3195e01840954043806e00d400b83cf079a0b1402182eb0269010e0028159002e009c31e803702620ae40414039806e00d400b83cf00720b14a94825c807300dc01a8017079e009c0988005004200e404382b9008654a407480828087005c24b83cd000a2d6431e80dd2cce05e447a80590fde11c4c7e80c4807300dc01a8017079e00e4000864705d62d4201cc03702623c3a01bc027000a003c078803901c232d403c818d195a005c01b83cf007a15ec64f8b570c8e16740008f78807b125c31e835a807300e400783c3004100e601e80270072013c0504039801e03c40a48038807b008401e832b000e007a01ec02700aa028201cc0631e1d00de01a800f005a03c41ea8f54806b0f5401681311e09009e01a807d007a00dc01a807d004e028c136853300b900de01a803700f900d601380a300c2017401a8539015900d601380a300c201742c898ab0a760192013c0b10156126401c80f1015a010c10286470a9202c40108049000a02ac0278027006a004cb1f8f77034254e201ac0af016200d401090470fd61f9c41488bf27ee241c20d80cf226e0934a6780ec8073010c32380af016207bc01c807d0042012402f4043807201f4058802100920404021805f826254a40578173000a00d42bf80b10156126404090470fce1fa445f88092f0e066437084a919e5010e0328545015900e601c803d8a82019201cc4d10a920014323816f006f14fc0564027804e0a5405880af006a02e405180ad010207bc3d5809d12c605cc20e88c3118a232448287ed113a229c408810f0186118c23695470486091c3c4874d0e21009e05b849b05b1008600380210a8a14fc29c8aa3177a2ea45df4021803600145e3835100422eac5dc811516360234a948026804302340108bc706ee044a010c021011a326458d801b06a200dc1158016806f0724010cbc10042009e5de80270a822a8a010c08d06a2006c01b8bbb000a54a45e38b1b0e56008400b403786a2006c5dc849b011202340029529178e2c6c200863d045609641708f990836118ca7693f6804f02340028bc706a2191c58d81ef040a006c07e8bb9010208ac1de80b30ce250745d5401d8e0a01aa006c0d907da002e00282e5006e082c3e485b7000a0b9401b987f0912001417280372dea09d402d80c10c7a1eb4013800d023e002c10f941724520bf448a88f10bfe19fc32e801d055d00de02d80c10c7a009c006811f0016087c0c78365009a505c06a801d05f9009e006811f0016087c2bf8026801b00e424492ed000a0b94005821f001a03540c7945910d220e401e83311f664a1c1288036807b0014172800b043e003406a818f28b221ac4758365018212b402d403981820014172800d055e002c10f803d031e0d9401c403d81825bd41bf8275197e0adc13285bd051500e6066941a806f0a2c06082af0cba0adc0098215050d00360068027800a0b92006c0390016087c02d8587018218f401387ad04f61524b9d8251001a01842c88293006e4f0417e805907dd0036005821f06c6161c0609277122e227c3d6863d2e760e741e796a908be017c30e88fd106a1f5c213846707aa003201cc1c90661009e005821f0182016c07a863d0b0e007633880b301821eb4005821f27825074128973b0661002e02d80c1000a0b9431e96eb007a1f04a94839d00721604005802706625dec3968551023e245c487801d02ea219c42b84a9069a503c41f82510836498403b403d84ea0e2c29f839d0252102c01dd15b03fe1674120954129fa0f9c02c40398a660a4a013c02706f20b0a013c00b01820abc06a865d00b61604013811f092e4c02013c3790b2a4452005c18f06c20cc41ae80c103fe016c06f863d05860abc0058027293e26fc08f92650d0a0bf2013c05b02f652ac060802724ca01bc17e86850d8e047a013c17f04e2020a005c0c109a20d741b0833105860abc32e805b0c7a) (q (ReplayFast.packedGroup 5 0x42011c11b00210086a388010803b5734008401ba8c6004200cc017014a00ec154835f017500560138000801700740704005842200065bf800b002e07d40188131006a0054a948019000201040154001802e0d7401880152a5200d4098801b0f6a0014005849d008e00042a0986d32c6026c16180108003001401881310032006c00080152a52008431e808307a6013a010c00b002e0c6c0188005173a2e84b9e8fe11cc900660118015806a00c4098800b002e07d4002801b00424fac4388015165600dc5ea4015803600d424e8017001607d40188131006a008402080450086005401a8021006204c400d8017001607d49f5887125b201fc4b5896910d2215c3f7801904f61ed40028001007e00e4028802f039a26141b981050052541a021c017001607d40188131006a00840208015000a25542bf80c700862f3a022c017001607d40188131006a0084020801500364fac4388867000a095c1788bcf12aa031c021c0610595010600d80890936067a010c019006a00c4098800b002e07d4002801b06ba25cc12c802100820d9400a8b17093618f418d812f2fa65cfc6ba878910da2c7c4278f5e80830d74018800512e6006412c8021006a005c005801b16562f5456580810936011c8d44019806a00c4098801b002e1ed4002800b0022026c020897300862cac5ea8081093619aca2b8acb0fce20e400c40438262005c1b2897306ba026c00d865d0f6a109424e819312622b2458b83171249010600d800b006204c401a80110136005c0fa93eb10e21fbc01cc49d05a100de00d808909364ae201ac00b006200d4a94854105a900d600080310262005c002801b07fa0d5401a80112f1a1224077941a806b002c00b800504de0d540fa8031026200dc16a8071008205c401a40378016005c002826f06aa00c40988037027e01341b7403780c214ec1be4035827e0724199403187f2002a00cc3730032008615e8e6503be0d4a00cc25104b24c0c008400b80324c14005801703ee037c0028ab30036127407d805b287a2a2c01081030069008600280df002e00842178ab30036002c02d943d151605ec26280fb0106001c07282b902190066002835d0032005c06f8021801607dc559801b01f6016c044849b05e100660028ab30016006c1c2837115162a8408a805a80232dfc025801300aa0124008864700020064029860303960f5404b40198022191c000804b00aa0124002801307aa00847828083079e115c0d3859d1e1900460028055002e012c009801100620f5401080428023012c02a8005002e07dc009849d0c0600e44bb8c2512f20054a2c836510da03e44148011034e) (ReplayFast.packedGroup 3 0x3802d0052003c001964300260bb416d8011000a0f4c0938129000200cc1dc8018800b000c0168029001e0b6c01380092532498cb14800480070f54001802d00520074012801300165bc400d802100020054011800d003d002e014800f002e002c01983a505c6007c7de801503225b7c0524025803a000c0168029001e0d5cbc9821b2fb62dfc0c88029004a11140ae401d805a00a400782670132004c00e8338805304c4014802b02621b8401683188057001c39180e70e0d00a61ea802d012d009e0168338801b00f4155800c802709ec009401181a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38093 : (runProg 6 (evenMask 217) (s38093,get4 s38093 0) p38093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h82 h86 h88 h90 h100 h102 h108 h112
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s38093 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3434,Z7036,(R u1 Z4 1)⟩,⟨(R u79 Z789 79),Z4767,Z7755,(R u79 Z789 79)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5443,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2665,(R Z6394 u88 88),Z2665,Z2665⟩⟩,⟨⟨Z262,Z3642,Z7157,Z262⟩,⟨Z1133,Z4896,Z1133,Z1133⟩,⟨(R Z2025 u111 111),Z5706,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2881,Z6631,Z2881,Z2881⟩⟩,⟨⟨Z455,Z3849,(R Z7505 u88 88),Z455⟩,⟨Z1366,Z5037,Z1366,Z1366⟩,⟨Z2170,Z5840,Z2170,Z2170⟩,⟨(R u127 Z3063 127),(R Z6794 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4360,Z7642,(R u79 Z657 79)⟩,⟨(R u90 Z1538 90),Z5192,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2365,Z6091,Z2365,Z2365⟩,⟨(R u63 Z3234 63),Z6882,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3501,(R Z7082 u88 88),(R u1 Z42 1)⟩,⟨Z940,Z4805,Z7792,Z940⟩,⟨Z1893,(R Z5478 u102 102),Z1893,Z1893⟩,⟨(R u113 Z2731 113),Z6470,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3679,(R Z7314 u88 88),(R u15 Z320 15)⟩,⟨Z1190,(R Z4925 u84 84),Z1190,Z1190⟩,⟨(R u112 Z2065 112),Z5737,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2910 u88 88),Z6716,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u90 Z495 90),Z3885,(R Z7524 u88 88),(R u90 Z495 90)⟩,⟨Z1403,(R Z5066 u84 84),Z1403,Z1403⟩,⟨Z2229,Z5867,Z2229,Z2229⟩,⟨(R Z3120 u108 108),Z6815,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z697,Z4544,Z7670,Z697⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5240 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2393,Z6143,Z2393,Z2393⟩,⟨(R u127 Z3257 127),(R Z6949 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z141,Z3547,Z7107,Z141⟩,⟨Z980,Z4848,Z7842,Z980⟩,⟨Z1930,Z5595,Z1930,Z1930⟩,⟨(R Z2775 u22 22),Z6526,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z374,Z3735,Z7367,Z374⟩,⟨(R u90 Z1265 90),Z4980,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2115,(R Z5795 u102 102),Z2115,Z2115⟩,⟨Z2971,Z6736,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z555 79),Z4080,(R Z7550 u88 88),(R u79 Z555 79)⟩,⟨(R Z1445 u84 84),Z5125,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u44 (R u36 Z2257 36) 44),Z5990,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u127 Z3166 127),Z6833,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z721,Z4668,Z7695,Z721⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5263 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z6290,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z6981,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3601,Z7131,(R u1 Z201 1)⟩,⟨(R u86 Z1058 86),Z4876,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1946,Z5650,Z1946,Z1946⟩,⟨(R u127 Z2834 127),Z6567,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z403 u88 88),Z3810,Z7451,(R Z403 u88 88)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z5009,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2144,Z5817,Z2144,Z2144⟩,⟨(R u90 Z3007 90),Z6775,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z608,Z4184,Z7589,Z608⟩,⟨Z1504,(R Z5160 u102 102),Z1504,Z1504⟩,⟨Z2331,Z6039,Z2331,Z2331⟩,⟨Z3212,Z6854,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z748 79),(R Z4742 u102 102),Z7731,(R u79 Z748 79)⟩,⟨(R u36 Z1773 36),(R Z5295 u84 84),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2607 49),(R Z6358 u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3376,Z7002,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3452,Z7058,(R u1 Z18 1)⟩,⟨(R u112 (R u79 Z793 79) 112),(R Z4773 u84 84),Z7763,(R u112 (R u79 Z793 79) 112)⟩,⟨(R u36 Z1830 36),Z5453,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2678,Z6406,Z2678,Z2678⟩⟩,⟨⟨(R Z272 u22 22),Z3649,Z7162,(R Z272 u22 22)⟩,⟨Z1153,Z4903,Z1153,Z1153⟩,⟨Z2030,(R Z5719 u102 102),Z2030,Z2030⟩,⟨Z2885,Z6651,Z2885,Z2885⟩⟩,⟨⟨Z472,Z3864,(R Z7510 u88 88),Z472⟩,⟨Z1382,Z5042,Z1382,Z1382⟩,⟨Z2180,Z5845,Z2180,Z2180⟩,⟨(R u44 Z3085 44),(R Z6798 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z669,Z4448,Z7646,Z669⟩,⟨Z1542,(R (R Z5213 u84 84) u102 102),Z1542,Z1542⟩,⟨(R Z2369 u48 48),Z6099,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u63 Z3241 63),Z6888,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3510,(R Z7087 u88 88),(R u1 Z92 1)⟩,⟨Z962,Z4810,Z7806,Z962⟩,⟨Z1911,Z5485,Z1911,Z1911⟩,⟨(R u113 Z2739 113),Z6486,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3686,Z7334,(R u79 Z335 79)⟩,⟨Z1200,(R Z4930 u84 84),Z1200,Z1200⟩,⟨Z2083,Z5742,Z2083,Z2083⟩,⟨(R u49 Z2932 49),Z6720,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u90 Z504 90),(R Z3984 u84 84),(R Z7529 u88 88),(R u90 Z504 90)⟩,⟨Z1413,(R Z5071 u84 84),Z1413,Z1413⟩,⟨(R (R Z2236 u108 108) u111 111),Z5955,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3124,Z6819,Z3124,Z3124⟩⟩,⟨⟨Z705,(R Z4600 u102 102),Z7682,Z705⟩,⟨Z1628,(R Z5246 u84 84),Z1628,Z1628⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6159,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,(R Z6955 u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3560,Z7112,(R u36 Z160 36)⟩,⟨Z990,Z4853,Z990,Z990⟩,⟨Z1934,Z5605,Z1934,Z1934⟩,⟨(R Z2779 u22 22),Z6538,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z378,Z3741,(R Z7400 u88 88),Z378⟩,⟨Z1277,Z4989,Z1277,Z1277⟩,⟨Z2131,(R Z5800 u102 102),Z2131,Z2131⟩,⟨(R Z2988 u26 26),Z6741,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z565,Z4100,(R Z7556 u88 88),Z565⟩,⟨Z1465,Z5135,Z1465,Z1465⟩,⟨Z2295,Z5999,Z2295,Z2295⟩,⟨Z3188,Z6838,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z728 15),Z4688,Z7702,(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5277 u84 84) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2534 113),Z6302,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z6986,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3614,Z7136,(R u65 Z226 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z4881,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z1978,Z5658,Z1978,Z1978⟩,⟨(R u127 Z2846 127),Z6590,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3817,(R Z7489 u88 88),(R u1 Z414 1)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z5022 u102 102),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u44 Z2148 44),Z5822,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3024 63),Z6781,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4217 u84 84) u102 102),Z7594,(R Z615 u108 108)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5165,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R Z2342 u111 111),Z6050,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3217,Z6862,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z754 79),Z4746,Z7738,(R u79 Z754 79)⟩,⟨(R Z1812 u100 100),(R Z5300 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2623 113),(R Z6366 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3393,Z7010,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3458,Z7069,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4778 u84 84),Z7767,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1834 36),Z5458,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u114 114),Z6438,(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R u86 Z281 86),Z3665,Z7170,(R u86 Z281 86)⟩,⟨(R Z1176 u88 88),Z4909,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u36 Z2036 36),(R Z5724 u102 102),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2896,Z6695,Z2896,Z2896⟩⟩,⟨⟨(R Z483 u26 26),Z3874,(R Z7514 u88 88),(R Z483 u26 26)⟩,⟨Z1390,Z5055,Z1390,Z1390⟩,⟨(R Z2184 u108 108),Z5852,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3093,(R Z6804 u88 88),Z3093,Z3093⟩⟩,⟨⟨Z688,Z4492,Z7651,Z688⟩,⟨Z1553,(R Z5217 u84 84),Z1553,Z1553⟩,⟨(R u112 Z2375 112),(R Z6115 u88 88),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u63 Z3247 63),Z6895,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3521,(R Z7094 u88 88),(R u65 Z117 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z4827,Z7815,(R (R Z966 u81 81) u84 84)⟩,⟨(R Z1918 u102 102),Z5492,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2750,Z6495,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z344 79),Z3701,Z7343,(R u79 Z344 79)⟩,⟨(R Z1204 u22 22),(R Z4935 u84 84),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2104,Z5750,Z2104,Z2104⟩,⟨(R u113 Z2947 113),Z6724,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4024,(R Z7536 u88 88),(R u15 Z519 15)⟩,⟨(R u90 Z1421 90),(R Z5093 u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2241 u111 111),(R Z5974 u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3151 127),Z6825,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z710,Z4628,Z7686,Z710⟩,⟨(R Z1653 u88 88),(R Z5253 u84 84),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u112 (R (R Z2502 u108 108) u111 111) 112),(R Z6238 u88 88),(R u112 (R (R Z2502 u108 108) u111 111) 112),(R u112 (R (R Z2502 u108 108) u111 111) 112)⟩,⟨(R u63 Z3269 63),Z6961,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z3578,Z7119,(R (R Z188 u66 66) u84 84)⟩,⟨Z1023,Z4858,Z1023,Z1023⟩,⟨Z1938,(R Z5619 u102 102),Z1938,Z1938⟩,⟨(R u86 Z2794 86),Z6546,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z386,Z3747,(R Z7409 u88 88),Z386⟩,⟨(R u90 (R u82 Z1316 82) 90),Z4995,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2136,(R Z5805 u102 102),Z2136,Z2136⟩,⟨Z2992,Z6746,Z2992,Z2992⟩⟩,⟨⟨(R u44 Z581 44),Z4120,(R Z7564 u88 88),(R u44 Z581 44)⟩,⟨Z1493,Z5141,Z1493,Z1493⟩,⟨Z2317,Z6018,Z2317,Z2317⟩,⟨Z3197,Z6842,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z735 15),Z4724,Z7709,(R u15 Z735 15)⟩,⟨Z1737,(R (R Z5282 u84 84) u102 102),Z1737,Z1737⟩,⟨(R u49 Z2542 49),Z6323,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3323,Z6993,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3618,Z7146,(R u65 Z237 65)⟩,⟨(R u86 Z1112 86),Z4886,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2004,(R Z5673 u102 102),Z2004,Z2004⟩,⟨(R u127 Z2852 127),Z6603,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3829,(R Z7497 u88 88),(R u65 Z437 65)⟩,⟨(R u90 Z1333 90),(R Z5027 u102 102),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u44 Z2152 44),Z5827,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3045 127),Z6785,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4244 u84 84),Z7604,(R u15 Z621 15)⟩,⟨(R u86 Z1528 86),Z5173,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2347 u111 111),Z6063,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3223,Z6868,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z761 15),(R Z4751 u84 84),Z7742,(R u15 Z761 15)⟩,⟨Z1817,(R Z5305 u84 84),Z1817,Z1817⟩,⟨(R u113 Z2634 113),(R Z6374 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3399,Z7015,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3464,Z7075,(R u1 Z36 1)⟩,⟨Z934,(R Z4783 u84 84),Z7774,Z934⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5463,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u49 Z2706 49),Z6455,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3671,(R Z7308 u88 88),(R u15 Z305 15)⟩,⟨Z1181,Z4919,Z1181,Z1181⟩,⟨(R u36 Z2043 36),Z5731,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2906,Z6706,Z2906,Z2906⟩⟩,⟨⟨(R u90 Z488 90),Z3879,(R Z7520 u88 88),(R u90 Z488 90)⟩,⟨Z1399,(R Z5061 u84 84),Z1399,Z1399⟩,⟨Z2189,Z5860,Z2189,Z2189⟩,⟨Z3112,Z6810,Z3112,Z3112⟩⟩,⟨⟨Z693,Z4524,Z7663,Z693⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5235 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2381,Z6130,Z2381,Z2381⟩,⟨(R u127 Z3252 127),Z6920,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3536,Z7100,(R u65 Z128 65)⟩,⟨Z976,Z4838,Z7830,Z976⟩,⟨Z1925,Z5507,Z1925,Z1925⟩,⟨Z2764,Z6510,Z2764,Z2764⟩⟩,⟨⟨Z365,Z3729,Z7355,Z365⟩,⟨(R Z1259 u26 26),Z4959,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2109,(R Z5790 u102 102),Z2109,Z2109⟩,⟨(R u113 Z2956 113),Z6729,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z544 79),Z4052,(R Z7543 u88 88),(R u79 Z544 79)⟩,⟨(R u90 Z1432 90),Z5101,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z5983,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u127 Z3162 127),Z6829,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z717,Z4656,Z7690,Z717⟩,⟨(R Z1657 u88 88),(R (R Z5259 u84 84) u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2510 49),Z6254,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3292 127),Z6975,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),Z3591,Z7127,(R (R (R Z193 u66 66) u84 84) u100 100)⟩,⟨(R u86 Z1051 86),(R Z4871 u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1942,Z5630,Z1942,Z1942⟩,⟨(R u63 Z2811 63),Z6559,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z397,Z3771,Z7444,Z397⟩,⟨(R u90 Z1321 90),Z5004,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u44 Z2140 44),(R Z5810 u102 102),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u90 Z2998 90),Z6768,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z593,Z4160,Z7578,Z593⟩,⟨Z1497,Z5147,Z1497,Z1497⟩,⟨Z2327,Z6026,Z2327,Z2327⟩,⟨Z3201,Z6847,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z743 79),Z4736,Z7722,(R u79 Z743 79)⟩,⟨Z1765,(R Z5287 u84 84),Z1765,Z1765⟩,⟨(R u49 Z2547 49),Z6346,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3328,Z6998,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z247,Z3635,Z7151,Z247⟩,⟨(R (R u86 Z1126 86) u88 88),Z4891,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2010,Z5687,Z2010,Z2010⟩,⟨Z2872,Z6619,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z447 65),Z3842,(R Z7501 u88 88),(R u65 Z447 65)⟩,⟨Z1343,Z5033,Z1343,Z1343⟩,⟨Z2156,Z5835,Z2156,Z2156⟩,⟨(R u127 Z3056 127),Z6790,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4335 u102 102),Z7635,(R u79 Z646 79)⟩,⟨(R u86 Z1534 86),Z5178,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2355,Z6075,Z2355,Z2355⟩,⟨Z3227,Z6878,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z785 79),(R Z4759 u102 102),Z7747,(R u79 Z785 79)⟩,⟨(R u36 Z1822 36),(R Z5312 u84 84),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2647,(R Z6386 u88 88),Z2647,Z2647⟩,⟨Z3418,Z7026,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3436,(R Z7054 u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z790 79),(R Z4769 u84 84),Z7756,(R u79 Z790 79)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5445 u102 102),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u36 Z2666 36),(R Z6398 u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z265,Z3644,Z7159,Z265⟩,⟨Z1136,Z4897,Z1136,Z1136⟩,⟨(R Z2027 u111 111),Z5707,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2882,Z6639,Z2882,Z2882⟩⟩,⟨⟨Z459,Z3854,(R Z7506 u88 88),Z459⟩,⟨Z1369,Z5039,Z1369,Z1369⟩,⟨Z2171,Z5841,Z2171,Z2171⟩,⟨Z3068,(R Z6795 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z658 79),Z4364,Z7643,(R u79 Z658 79)⟩,⟨(R u90 Z1539 90),(R Z5209 u84 84),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2366,Z6094,Z2366,Z2366⟩,⟨(R u63 Z3235 63),Z6883,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3505,(R Z7083 u88 88),(R u1 Z44 1)⟩,⟨Z941,Z4806,Z7794,Z941⟩,⟨Z1894,(R Z5479 u102 102),Z1894,Z1894⟩,⟨(R u113 Z2732 113),Z6479,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3680,(R Z7317 u88 88),(R u79 Z328 79)⟩,⟨Z1191,(R Z4926 u84 84),Z1191,Z1191⟩,⟨Z2066,Z5738,Z2066,Z2066⟩,⟨(R Z2911 u88 88),(R Z6717 u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u90 Z497 90),Z3930,(R Z7525 u88 88),(R u90 Z497 90)⟩,⟨Z1404,(R Z5067 u84 84),Z1404,Z1404⟩,⟨Z2230,Z5872,Z2230,Z2230⟩,⟨(R Z3121 u108 108),Z6816,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z702,Z4548,Z7671,Z702⟩,⟨Z1606,(R Z5242 u84 84),Z1606,Z1606⟩,⟨(R Z2399 u102 102),Z6147,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3259 127),(R Z6951 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z147,Z3553,Z7108,Z147⟩,⟨Z987,(R Z4850 u102 102),Z7849,Z987⟩,⟨Z1931,Z5596,Z1931,Z1931⟩,⟨(R Z2776 u22 22),Z6530,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z375,Z3737,Z7393,Z375⟩,⟨(R u90 Z1267 90),(R Z4982 u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2121,(R Z5796 u102 102),Z2121,Z2121⟩,⟨Z2977,Z6737,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z556 79),(R Z4088 u102 102),(R Z7553 u88 88),(R u79 Z556 79)⟩,⟨Z1447,Z5127,Z1447,Z1447⟩,⟨(R u44 Z2258 44),Z5991,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3175,Z6835,Z3175,Z3175⟩⟩,⟨⟨Z722,Z4672,Z7696,Z722⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5265 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2530 113),Z6291,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3297 127),Z6982,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3602,Z7133,(R u1 Z213 1)⟩,⟨(R u86 Z1059 86),Z4877,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z1948,(R Z5654 u102 102),Z1948,Z1948⟩,⟨(R u127 Z2837 127),Z6571,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z404 u88 88),Z3813,Z7458,(R Z404 u88 88)⟩,⟨(R u90 Z1326 90),Z5010,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2145,Z5818,Z2145,Z2145⟩,⟨(R u90 Z3010 90),Z6776,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z612,(R Z4196 u84 84),Z7590,Z612⟩,⟨Z1510,(R Z5162 u102 102),Z1510,Z1510⟩,⟨Z2338,Z6042,Z2338,Z2338⟩,⟨Z3213,Z6859,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z749 79),Z4743,Z7733,(R u79 Z749 79)⟩,⟨Z1791,(R Z5296 u84 84),Z1791,Z1791⟩,⟨(R u49 Z2610 49),(R Z6359 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3378,Z7006,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3454,Z7065,(R u65 Z24 65)⟩,⟨(R u112 (R u79 Z794 79) 112),(R (R Z4775 u84 84) u102 102),Z7764,(R u112 (R u79 Z794 79) 112)⟩,⟨(R u36 Z1831 36),(R Z5455 u102 102),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2694 u100 100) u114 114),Z6410,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩⟩,⟨⟨(R Z273 u22 22),Z3651,Z7167,(R Z273 u22 22)⟩,⟨Z1154,(R Z4904 u84 84),Z1154,Z1154⟩,⟨(R u36 Z2031 36),(R Z5720 u102 102),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2886,Z6663,Z2886,Z2886⟩⟩,⟨⟨(R Z480 u26 26),Z3866,(R Z7511 u88 88),(R Z480 u26 26)⟩,⟨Z1387,Z5045,Z1387,Z1387⟩,⟨Z2181,Z5846,Z2181,Z2181⟩,⟨Z3086,(R Z6799 u88 88),Z3086,Z3086⟩⟩,⟨⟨Z671,Z4464,Z7648,Z671⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5214 u84 84),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R Z2370 u48 48),Z6106,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u63 Z3242 63),Z6889,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3514,(R Z7091 u88 88),(R u1 Z104 1)⟩,⟨Z963,Z4811,Z7807,Z963⟩,⟨Z1912,Z5488,Z1912,Z1912⟩,⟨(R u113 Z2743 113),Z6490,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3688,Z7336,(R u79 Z340 79)⟩,⟨Z1201,(R Z4931 u84 84),Z1201,Z1201⟩,⟨Z2084,Z5744,Z2084,Z2084⟩,⟨(R u113 Z2940 113),Z6721,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z507 u66 66),Z3992,(R Z7530 u88 88),(R Z507 u66 66)⟩,⟨Z1414,(R Z5072 u84 84),Z1414,Z1414⟩,⟨(R (R Z2237 u108 108) u111 111),Z5959,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u63 Z3127 63),Z6820,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z706,(R Z4616 u102 102),Z7683,Z706⟩,⟨Z1629,(R Z5247 u84 84),Z1629,Z1629⟩,⟨(R u112 Z2494 112),Z6162,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨(R u63 Z3265 63),(R Z6956 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3561,Z7114,(R u36 Z161 36)⟩,⟨(R Z993 u18 18),Z4854,(R Z993 u18 18),(R Z993 u18 18)⟩,⟨Z1935,Z5606,Z1935,Z1935⟩,⟨Z2781,Z6539,Z2781,Z2781⟩⟩,⟨⟨Z379,Z3742,(R Z7401 u88 88),Z379⟩,⟨Z1280,Z4990,Z1280,Z1280⟩,⟨Z2133,(R Z5801 u102 102),Z2133,Z2133⟩,⟨(R Z2989 u26 26),Z6742,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u44 Z569 44),Z4104,(R Z7561 u88 88),(R u44 Z569 44)⟩,⟨Z1470,Z5136,Z1470,Z1470⟩,⟨Z2300,Z6003,Z2300,Z2300⟩,⟨Z3194,Z6839,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z730 15),Z4692,Z7703,(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5278 u84 84) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2535 113),Z6306,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,Z6988,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3615,Z7142,(R u65 Z227 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z4882,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1999,Z5660,Z1999,Z1999⟩,⟨(R u127 Z2847 127),Z6591,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3823,(R Z7490 u88 88),(R u1 Z415 1)⟩,⟨(R u90 Z1330 90),(R Z5023 u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u44 Z2149 44),Z5823,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3025 63),Z6782,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4219 u84 84) u102 102),Z7595,(R Z616 u108 108)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5167,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2343 u111 111),Z6054,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3218,Z6865,Z3218,Z3218⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4748,Z7739,(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1813 u100 100),(R Z5301 u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2624 113),(R Z6367 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3394,Z7012,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3460,Z7072,(R u65 Z30 65)⟩,⟨Z917,(R Z4779 u84 84),Z7768,Z917⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5459,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u114 114),Z6442,(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R u86 Z287 86),Z3666,Z7171,(R u86 Z287 86)⟩,⟨(R Z1177 u88 88),Z4910,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u36 Z2037 36),Z5727,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2897,Z6699,Z2897,Z2897⟩⟩,⟨⟨(R Z484 u26 26),Z3875,(R Z7516 u88 88),(R Z484 u26 26)⟩,⟨Z1392,Z5056,Z1392,Z1392⟩,⟨(R Z2185 u108 108),Z5854,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3099,(R Z6805 u88 88),Z3099,Z3099⟩⟩,⟨⟨Z689,Z4496,Z7653,Z689⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5219 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u112 Z2377 112),Z6118,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 Z3248 127),Z6897,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3522,Z7097,(R u65 Z118 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z4829 u102 102),Z7816,(R (R Z967 u81 81) u84 84)⟩,⟨(R Z1919 u102 102),Z5493,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2753,Z6502,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z346 79),Z3703,Z7344,(R u79 Z346 79)⟩,⟨(R Z1205 u22 22),(R Z4936 u84 84),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2105,Z5751,Z2105,Z2105⟩,⟨(R u113 Z2952 113),Z6725,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4028,(R Z7537 u88 88),(R u15 Z531 15)⟩,⟨(R u90 Z1423 90),Z5095,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z5975 u88 88),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u127 Z3152 127),Z6826,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z711,Z4640,Z7687,Z711⟩,⟨(R Z1654 u88 88),(R Z5255 u84 84),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),Z6242,(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨(R u63 Z3271 63),Z6971,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3585,Z7122,(R (R Z189 u66 66) u100 100)⟩,⟨(R Z1045 u22 22),(R Z4868 u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1939,(R Z5620 u102 102),Z1939,Z1939⟩,⟨(R (R Z2800 u102 102) u114 114),Z6547,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩⟩,⟨⟨Z390,Z3756,(R Z7410 u88 88),Z390⟩,⟨(R u90 Z1317 90),Z5000,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 Z2137 44),(R Z5806 u102 102),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2994,Z6747,Z2994,Z2994⟩⟩,⟨⟨(R u44 Z584 44),Z4144,(R Z7565 u88 88),(R u44 Z584 44)⟩,⟨Z1494,Z5143,Z1494,Z1494⟩,⟨Z2318,Z6019,Z2318,Z2318⟩,⟨Z3198,Z6844,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z739 15),Z4732,Z7710,(R u15 Z739 15)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R Z5283 u84 84) u102 102),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R u49 Z2543 49),Z6326,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,Z6994,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3619,Z7148,(R u65 Z238 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z4887,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2006,(R Z5677 u102 102),Z2006,Z2006⟩,⟨Z2855,Z6607,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z440 65),Z3830,(R Z7498 u88 88),(R u65 Z440 65)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z5028 u102 102),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2153,Z5829,Z2153,Z2153⟩,⟨(R u127 Z3049 127),Z6786,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4248 u84 84),Z7609,(R u15 Z622 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5175,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2348,Z6067,Z2348,Z2348⟩,⟨Z3224,Z6870,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z763 15),Z4753,Z7744,(R u15 Z763 15)⟩,⟨(R u36 Z1819 36),(R Z5306 u84 84),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2635 113),(R Z6375 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3412,Z7018,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3465,Z7076,(R u1 Z37 1)⟩,⟨Z935,Z4801,Z7778,Z935⟩,⟨Z1871,(R Z5473 u102 102),Z1871,Z1871⟩,⟨(R u49 Z2707 49),Z6458,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3672,(R Z7309 u88 88),(R u15 Z308 15)⟩,⟨Z1187,Z4920,Z1187,Z1187⟩,⟨Z2046,Z5732,Z2046,Z2046⟩,⟨(R Z2907 u88 88),Z6710,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z489,Z3880,(R Z7521 u88 88),Z489⟩,⟨Z1400,(R Z5062 u84 84),Z1400,Z1400⟩,⟨(R u44 Z2191 44),Z5861,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3115,Z6811,Z3115,Z3115⟩⟩,⟨⟨Z694,Z4528,Z7664,Z694⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5236 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u112 Z2386 112),Z6131,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u127 Z3253 127),Z6922,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3540,Z7101,(R u65 Z129 65)⟩,⟨Z977,(R Z4840 u102 102),Z7838,Z977⟩,⟨Z1927,Z5508,Z1927,Z1927⟩,⟨Z2765,Z6519,Z2765,Z2765⟩⟩,⟨⟨Z366,Z3730,Z7359,Z366⟩,⟨(R Z1260 u26 26),Z4963,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2110,(R Z5791 u102 102),Z2110,Z2110⟩,⟨(R u113 Z2958 113),Z6730,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z545 79),Z4064,(R Z7544 u88 88),(R u79 Z545 79)⟩,⟨(R u90 Z1433 90),Z5116,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u44 (R u36 Z2251 36) 44),Z5985,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u127 Z3163 127),Z6830,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z718,Z4661,Z7691,Z718⟩,⟨Z1659,(R Z5260 u84 84),Z1659,Z1659⟩,⟨(R u49 Z2511 49),Z6255,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z6978,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨Z194,Z3593,Z7128,Z194⟩,⟨(R u86 Z1052 86),(R Z4873 u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1943,Z5635,Z1943,Z1943⟩,⟨(R u63 Z2814 63),Z6562,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z400 u88 88),Z3773,Z7445,(R Z400 u88 88)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5005,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2141,(R Z5814 u102 102),Z2141,Z2141⟩,⟨(R u90 Z3001 90),Z6769,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z599,Z4164,Z7579,Z599⟩,⟨Z1499,(R Z5157 u102 102),Z1499,Z1499⟩,⟨Z2328,Z6027,Z2328,Z2328⟩,⟨Z3208,Z6848,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z744 79),Z4738,Z7727,(R u79 Z744 79)⟩,⟨(R u36 Z1770 36),(R Z5289 u84 84),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2549 49),Z6347,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3351,Z6999,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z249,Z3637,Z7152,Z249⟩,⟨Z1129,Z4892,Z1129,Z1129⟩,⟨Z2015,Z5690,Z2015,Z2015⟩,⟨Z2875,Z6622,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z449 65),Z3845,(R Z7502 u88 88),(R u65 Z449 65)⟩,⟨Z1344,Z5034,Z1344,Z1344⟩,⟨Z2167,Z5836,Z2167,Z2167⟩,⟨(R u127 Z3057 127),Z6791,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4344,Z7639,(R u79 Z647 79)⟩,⟨(R u86 Z1535 86),Z5181,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2356,Z6078,Z2356,Z2356⟩,⟨Z3228,Z6879,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z786 79),Z4761,Z7751,(R u79 Z786 79)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5431,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2652,(R Z6387 u88 88),Z2652,Z2652⟩,⟨Z3420,Z7031,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3437,Z7055,(R u1 Z8 1)⟩,⟨(R u112 (R u79 Z791 79) 112),(R Z4771 u84 84),Z7757,(R u112 (R u79 Z791 79) 112)⟩,⟨(R u36 Z1828 36),Z5447,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u36 Z2667 36),(R Z6399 u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R Z270 u22 22),Z3645,Z7160,(R Z270 u22 22)⟩,⟨Z1141,Z4901,Z1141,Z1141⟩,⟨(R Z2028 u111 111),(R Z5717 u102 102),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2883,Z6643,Z2883,Z2883⟩⟩,⟨⟨Z460,Z3860,(R Z7508 u88 88),Z460⟩,⟨Z1375,Z5040,Z1375,Z1375⟩,⟨Z2172,Z5842,Z2172,Z2172⟩,⟨Z3071,(R Z6796 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z659 79),Z4428,Z7644,(R u79 Z659 79)⟩,⟨(R u86 Z1540 86),(R Z5210 u84 84),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2367,Z6095,Z2367,Z2367⟩,⟨(R u63 Z3238 63),Z6886,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z88,Z3506,(R Z7085 u88 88),Z88⟩,⟨Z960,Z4807,Z7800,Z960⟩,⟨Z1896,(R Z5480 u102 102),Z1896,Z1896⟩,⟨(R u113 Z2733 113),Z6482,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3682,Z7322,(R u79 Z331 79)⟩,⟨Z1192,(R (R Z4928 u84 84) u102 102),Z1192,Z1192⟩,⟨(R u112 Z2076 112),Z5740,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u49 Z2920 49),Z6718,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z498,Z3976,(R Z7527 u88 88),Z498⟩,⟨Z1411,(R Z5068 u84 84),Z1411,Z1411⟩,⟨Z2231,Z5891,Z2231,Z2231⟩,⟨(R Z3122 u108 108),Z6817,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z703,Z4552,Z7672,Z703⟩,⟨Z1617,(R Z5244 u84 84),Z1617,Z1617⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6155,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),(R Z6952 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z158,Z3555,Z7109,Z158⟩,⟨Z988,Z4851,Z7850,Z988⟩,⟨Z1932,(R Z5599 u102 102),Z1932,Z1932⟩,⟨(R Z2777 u22 22),Z6534,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z376,Z3738,Z7396,Z376⟩,⟨(R u90 Z1268 90),Z4984,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2122,(R Z5797 u102 102),Z2122,Z2122⟩,⟨Z2982,Z6738,Z2982,Z2982⟩⟩,⟨⟨(R u79 Z557 79),Z4092,(R Z7554 u88 88),(R u79 Z557 79)⟩,⟨Z1452,(R Z5129 u102 102),Z1452,Z1452⟩,⟨(R u44 (R u36 Z2262 36) 44),Z5994,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3177,Z6836,Z3177,Z3177⟩⟩,⟨⟨Z723,Z4676,Z7697,Z723⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5266 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2531 113),(R Z6294 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z6983,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3604,Z7134,(R u65 Z221 65)⟩,⟨(R Z1075 u81 81),Z4878,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z1950,Z5655,Z1950,Z1950⟩,⟨(R u127 Z2840 127),Z6575,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z405 u88 88),Z3814,Z7465,(R Z405 u88 88)⟩,⟨(R u90 Z1327 90),Z5011,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2146,Z5820,Z2146,Z2146⟩,⟨(R Z3012 u114 114),(R Z6779 u88 88),(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4204 u84 84),Z7591,(R Z613 u108 108)⟩,⟨Z1516,(R Z5163 u102 102),Z1516,Z1516⟩,⟨Z2339,(R Z6046 u88 88),Z2339,Z2339⟩,⟨Z3214,Z6860,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z751 79),Z4744,Z7734,(R u79 Z751 79)⟩,⟨Z1808,(R Z5297 u84 84),Z1808,Z1808⟩,⟨(R u113 Z2621 113),(R Z6362 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3380,Z7007,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,Z7067,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4776 u84 84),Z7765,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5456,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R (R Z2695 u84 84) u114 114),Z6411,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩⟩,⟨⟨Z275,Z3661,Z7168,Z275⟩,⟨Z1167,Z4906,Z1167,Z1167⟩,⟨Z2033,(R Z5722 u102 102),Z2033,Z2033⟩,⟨Z2888,Z6667,Z2888,Z2888⟩⟩,⟨⟨Z481,Z3868,(R Z7512 u88 88),Z481⟩,⟨Z1388,Z5046,Z1388,Z1388⟩,⟨Z2182,Z5850,Z2182,Z2182⟩,⟨(R u44 Z3087 44),(R Z6802 u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z676,Z4472,Z7649,Z676⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5215 u84 84),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R Z2371 u48 48),Z6110,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u63 Z3244 63),Z6891,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3517,(R Z7092 u88 88),(R u65 Z115 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z4812,Z7812,(R (R Z964 u81 81) u84 84)⟩,⟨Z1913,Z5489,Z1913,Z1913⟩,⟨(R u113 Z2744 113),Z6491,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3697,Z7340,(R u79 Z341 79)⟩,⟨Z1202,(R Z4932 u84 84),Z1202,Z1202⟩,⟨Z2089,Z5745,Z2089,Z2089⟩,⟨(R u113 Z2943 113),Z6722,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z512,Z4008,(R Z7532 u88 88),Z512⟩,⟨(R Z1415 u26 26),Z5090,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R (R Z2238 u108 108) u111 111),Z5966,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u63 Z3128 63),Z6821,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z708,(R Z4620 u102 102),Z7684,Z708⟩,⟨Z1630,(R (R Z5249 u84 84) u102 102),Z1630,Z1630⟩,⟨(R u112 Z2495 112),Z6163,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨(R u63 Z3266 63),(R Z6957 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z162,Z3572,Z7115,Z162⟩,⟨Z995,Z4856,Z995,Z995⟩,⟨Z1936,Z5607,Z1936,Z1936⟩,⟨(R u86 Z2783 86),Z6542,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z380,Z3745,(R Z7403 u88 88),Z380⟩,⟨(R Z1287 u81 81),Z4991,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2134,(R Z5802 u102 102),Z2134,Z2134⟩,⟨(R Z2990 u26 26),Z6744,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z579,Z4112,(R Z7562 u88 88),Z579⟩,⟨Z1471,(R Z5139 u102 102),Z1471,Z1471⟩,⟨Z2313,Z6007,Z2313,Z2313⟩,⟨Z3195,Z6840,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z732 15),Z4700,Z7706,(R u15 Z732 15)⟩,⟨Z1712,(R (R Z5279 u84 84) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2537 113),Z6310,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,Z6990,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3616,Z7143,(R u65 Z232 65)⟩,⟨(R u86 Z1110 86),Z4883,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2001,Z5661,Z2001,Z2001⟩,⟨(R u127 Z2849 127),Z6595,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3826,(R Z7491 u88 88),(R u1 Z426 1)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z5024 u102 102),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u44 Z2150 44),Z5825,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3036 63),Z6783,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4228 u84 84),Z7596,(R Z617 u108 108)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5170,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2344 u111 111),Z6058,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3220,Z6866,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z759 15),Z4749,Z7740,(R u15 Z759 15)⟩,⟨(R Z1814 u100 100),(R Z5302 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2632 113),(R Z6370 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3395,Z7013,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3462,Z7073,(R u65 Z32 65)⟩,⟨Z922,(R Z4781 u84 84),Z7772,Z922⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5461,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2700,Z6450,Z2700,Z2700⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z3668,(R Z7293 u88 88),(R (R Z295 u66 66) u102 102)⟩,⟨(R Z1179 u88 88),(R Z4912 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2040,Z5729,Z2040,Z2040⟩,⟨Z2899,Z6702,Z2899,Z2899⟩⟩,⟨⟨(R Z485 u26 26),Z3877,(R Z7518 u88 88),(R Z485 u26 26)⟩,⟨Z1393,(R Z5058 u84 84),Z1393,Z1393⟩,⟨(R Z2186 u108 108),Z5855,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3106,Z6807,Z3106,Z3106⟩⟩,⟨⟨Z690,Z4508,Z7657,Z690⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5220 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u112 Z2378 112),Z6122,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3249 127),Z6899,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3524,Z7098,(R u65 Z126 65)⟩,⟨(R Z969 u81 81),Z4831,Z7817,(R Z969 u81 81)⟩,⟨(R Z1920 u102 102),Z5496,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2755,Z6506,Z2755,Z2755⟩⟩,⟨⟨Z349,Z3706,Z7350,Z349⟩,⟨Z1235,Z4955,Z1235,Z1235⟩,⟨Z2107,Z5752,Z2107,Z2107⟩,⟨(R u113 Z2953 113),Z6727,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z539 79),Z4032,(R Z7539 u88 88),(R u79 Z539 79)⟩,⟨(R u90 Z1424 90),Z5099,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u44 Z2245 44),Z5978,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3153 127),Z6827,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z712,Z4648,Z7688,Z712⟩,⟨Z1655,(R Z5256 u84 84),Z1655,Z1655⟩,⟨(R u112 (R Z2504 u111 111) 112),Z6246,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨(R u63 Z3273 63),Z6972,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z3587,Z7124,(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨(R Z1046 u22 22),(R Z4869 u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1940,(R Z5622 u102 102),Z1940,Z1940⟩,⟨Z2806,Z6555,Z2806,Z2806⟩⟩,⟨⟨Z392,Z3763,Z7413,Z392⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5001,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u44 Z2138 44),(R Z5808 u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u90 Z2995 90),(R Z6765 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u44 Z585 44),Z4148,(R Z7566 u88 88),(R u44 Z585 44)⟩,⟨Z1495,Z5145,Z1495,Z1495⟩,⟨Z2319,Z6022,Z2319,Z2319⟩,⟨Z3199,Z6845,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z741 15),Z4733,Z7715,(R u15 Z741 15)⟩,⟨(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),(R (R Z5284 u84 84) u102 102),(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114)⟩,⟨(R u49 Z2544 49),Z6338,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,Z6995,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3620,Z7149,(R u65 Z239 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z4888,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2007,(R Z5678 u102 102),Z2007,Z2007⟩,⟨Z2859,Z6615,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z441 65),Z3831,(R Z7499 u88 88),(R u65 Z441 65)⟩,⟨(R u90 Z1337 90),Z5029,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2154,Z5830,Z2154,Z2154⟩,⟨(R u127 Z3050 127),Z6787,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4328,Z7633,(R u15 Z634 15)⟩,⟨(R u90 Z1532 90),Z5176,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2353,Z6070,Z2353,Z2353⟩,⟨Z3225,Z6872,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z764 15),Z4756,Z7745,(R u15 Z764 15)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5310 u84 84),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2636 113),(R Z6378 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3415,Z7020,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3467,Z7078,(R u1 Z39 1)⟩,⟨Z937,Z4802,Z7779,Z937⟩,⟨Z1873,(R Z5474 u102 102),Z1873,Z1873⟩,⟨(R u49 Z2719 49),Z6462,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3675,(R Z7310 u88 88),(R u15 Z309 15)⟩,⟨Z1188,(R Z4922 u84 84),Z1188,Z1188⟩,⟨(R u36 Z2049 36),Z5735,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2908 u88 88),Z6711,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u90 Z491 90),Z3881,(R Z7522 u88 88),(R u90 Z491 90)⟩,⟨Z1401,(R (R Z5064 u84 84) u102 102),Z1401,Z1401⟩,⟨(R u44 Z2193 44),Z5862,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R Z3118 u108 108),Z6812,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z695,Z4532,Z7665,Z695⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5238 u84 84) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u112 Z2387 112),Z6135,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u127 Z3254 127),Z6929,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3542,Z7103,(R u65 Z130 65)⟩,⟨Z978,Z4842,Z7839,Z978⟩,⟨Z1928,Z5587,Z1928,Z1928⟩,⟨Z2767,Z6522,Z2767,Z2767⟩⟩,⟨⟨Z369,Z3732,Z7360,Z369⟩,⟨(R u90 Z1262 90),Z4965,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2112,(R Z5793 u102 102),Z2112,Z2112⟩,⟨Z2961,(R Z6734 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z550 79),Z4072,(R Z7545 u88 88),(R u79 Z550 79)⟩,⟨(R u90 Z1436 90),(R Z5118 u102 102),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u44 Z2252 44),Z5986,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3164 127),Z6831,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z719,Z4663,Z7693,Z719⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5261 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2515 49),Z6279,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3294 127),Z6979,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3595,Z7129,(R u1 Z195 1)⟩,⟨(R u86 Z1053 86),(R Z4874 u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1944,Z5636,Z1944,Z1944⟩,⟨(R u63 Z2815 63),Z6563,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z401,Z3774,Z7446,Z401⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5006,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2142,(R Z5815 u102 102),Z2142,Z2142⟩,⟨Z3003,Z6770,Z3003,Z3003⟩⟩,⟨⟨Z602,Z4168,Z7585,Z602⟩,⟨Z1500,(R Z5158 u102 102),Z1500,Z1500⟩,⟨Z2329,Z6030,Z2329,Z2329⟩,⟨Z3209,Z6849,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z745 79),Z4739,Z7728,(R u79 Z745 79)⟩,⟨(R u36 Z1771 36),(R Z5290 u84 84),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2594,(R Z6350 u88 88),Z2594,Z2594⟩,⟨Z3372,Z7000,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z256,Z3639,Z7154,Z256⟩,⟨Z1130,Z4893,Z1130,Z1130⟩,⟨Z2016,Z5691,Z2016,Z2016⟩,⟨Z2878,Z6623,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z450 65),Z3847,(R Z7503 u88 88),(R u65 Z450 65)⟩,⟨Z1345,Z5035,Z1345,Z1345⟩,⟨Z2168,Z5837,Z2168,Z2168⟩,⟨(R u127 Z3061 127),Z6792,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4348,Z7640,(R u79 Z648 79)⟩,⟨Z1536,Z5186,Z1536,Z1536⟩,⟨Z2357,Z6087,Z2357,Z2357⟩,⟨Z3229,Z6880,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z787 79),Z4762,Z7752,(R u79 Z787 79)⟩,⟨(R u36 Z1824 36),Z5432,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2655 36),(R Z6390 u88 88),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3432,Z7032,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3451,Z7056,(R u1 Z12 1)⟩,⟨(R u79 Z792 79),(R Z4772 u84 84),Z7758,(R u79 Z792 79)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5451,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨Z2669,Z6402,Z2669,Z2669⟩⟩,⟨⟨(R Z271 u22 22),Z3647,Z7161,(R Z271 u22 22)⟩,⟨Z1151,Z4902,Z1151,Z1151⟩,⟨(R Z2029 u111 111),(R Z5718 u102 102),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2884,Z6647,Z2884,Z2884⟩⟩,⟨⟨Z466,Z3861,(R Z7509 u88 88),Z466⟩,⟨Z1376,Z5041,Z1376,Z1376⟩,⟨Z2179,Z5844,Z2179,Z2179⟩,⟨(R u44 Z3074 44),(R Z6797 u88 88),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u79 Z660 79),Z4444,Z7645,(R u79 Z660 79)⟩,⟨(R u86 Z1541 86),(R Z5211 u84 84),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2368,Z6098,Z2368,Z2368⟩,⟨(R u63 Z3239 63),(R Z6887 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3508,(R Z7086 u88 88),(R u1 Z91 1)⟩,⟨Z961,Z4808,Z7801,Z961⟩,⟨Z1897,Z5481,Z1897,Z1897⟩,⟨(R u113 Z2738 113),Z6483,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3684,Z7333,(R u79 Z334 79)⟩,⟨Z1199,(R Z4929 u84 84),Z1199,Z1199⟩,⟨(R (R Z2079 u100 100) u102 102),Z5741,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u49 Z2921 49),Z6719,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u90 Z501 90),Z3980,(R Z7528 u88 88),(R u90 Z501 90)⟩,⟨Z1412,(R Z5070 u84 84),Z1412,Z1412⟩,⟨Z2235,Z5954,Z2235,Z2235⟩,⟨(R Z3123 u108 108),Z6818,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z704,(R Z4596 u102 102),Z7677,Z704⟩,⟨Z1627,(R Z5245 u84 84),Z1627,Z1627⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6158,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z6953 u88 88),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3557,Z7111,(R u36 Z159 36)⟩,⟨Z989,Z4852,Z7852,Z989⟩,⟨Z1933,Z5601,Z1933,Z1933⟩,⟨(R Z2778 u22 22),Z6535,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z377,Z3739,(R Z7399 u88 88),Z377⟩,⟨(R u90 Z1271 90),Z4988,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2130,(R Z5799 u102 102),Z2130,Z2130⟩,⟨(R Z2987 u26 26),Z6739,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z562,Z4096,(R Z7555 u88 88),Z562⟩,⟨Z1464,Z5131,Z1464,Z1464⟩,⟨(R (R u44 Z2265 44) u48 48),Z5995,(R (R u44 Z2265 44) u48 48),(R (R u44 Z2265 44) u48 48)⟩,⟨Z3182,Z6837,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z726 15),Z4684,Z7698,(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5267 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2532 113),Z6298,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3299 127),Z6984,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3613,Z7135,(R u65 Z225 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z4880,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1977,Z5656,Z1977,Z1977⟩,⟨(R u127 Z2841 127),Z6587,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z406,Z3816,Z7484,Z406⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5021 u102 102),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u44 Z2147 44),Z5821,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3018,Z6780,Z3018,Z3018⟩⟩,⟨⟨(R Z614 u108 108),(R Z4212 u84 84),Z7593,(R Z614 u108 108)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5164 u102 102),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2340,(R Z6047 u88 88),Z2340,Z2340⟩,⟨Z3215,Z6861,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z752 79),Z4745,Z7737,(R u79 Z752 79)⟩,⟨Z1809,(R Z5298 u84 84),Z1809,Z1809⟩,⟨(R u113 Z2622 113),(R Z6363 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3392,Z7009,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3456,(R Z7068 u88 88),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4777 u84 84),Z7766,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5457,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u114 114),Z6423,(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R u86 Z276 86),Z3663,Z7169,(R u86 Z276 86)⟩,⟨Z1168,Z4908,Z1168,Z1168⟩,⟨Z2034,(R Z5723 u102 102),Z2034,Z2034⟩,⟨Z2891,Z6691,Z2891,Z2891⟩⟩,⟨⟨(R Z482 u26 26),Z3873,(R Z7513 u88 88),(R Z482 u26 26)⟩,⟨Z1389,Z5054,Z1389,Z1389⟩,⟨(R Z2183 u108 108),Z5851,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u44 Z3091 44),(R Z6803 u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z682,Z4488,Z7650,Z682⟩,⟨(R u86 Z1546 86),(R Z5216 u84 84),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2374 u48 48),(R Z6114 u88 88),(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨(R u63 Z3245 63),Z6893,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3519,(R Z7093 u88 88),(R u65 Z116 65)⟩,⟨(R (R Z965 u81 81) u84 84),Z4826,Z7813,(R (R Z965 u81 81) u84 84)⟩,⟨Z1917,Z5491,Z1917,Z1917⟩,⟨(R u113 Z2745 113),Z6494,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3699,Z7342,(R u79 Z343 79)⟩,⟨(R Z1203 u22 22),(R Z4934 u84 84),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2090,Z5746,Z2090,Z2090⟩,⟨(R u113 Z2946 113),Z6723,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4020,(R Z7535 u88 88),(R u15 Z518 15)⟩,⟨(R Z1416 u26 26),Z5091,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R (R Z2240 u108 108) u111 111),Z5970,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u63 Z3140 63),Z6822,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z709,Z4624,Z7685,Z709⟩,⟨Z1631,(R Z5251 u84 84),Z1631,Z1631⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),Z6234,(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,⟨(R u63 Z3268 63),(R Z6958 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z172,Z3575,Z7118,Z172⟩,⟨(R Z996 u18 18),Z4857,(R Z996 u18 18),(R Z996 u18 18)⟩,⟨Z1937,(R Z5618 u102 102),Z1937,Z1937⟩,⟨(R u86 Z2788 86),Z6543,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z383,Z3746,(R Z7407 u88 88),Z383⟩,⟨(R u90 Z1315 90),(R Z4993 u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2135,(R Z5804 u102 102),Z2135,Z2135⟩,⟨(R Z2991 u26 26),Z6745,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u44 Z580 44),Z4116,(R Z7563 u88 88),(R u44 Z580 44)⟩,⟨Z1491,Z5140,Z1491,Z1491⟩,⟨Z2316,Z6015,Z2316,Z2316⟩,⟨Z3196,Z6841,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z734 15),Z4708,Z7708,(R u15 Z734 15)⟩,⟨(R u36 Z1723 36),(R (R Z5280 u84 84) u102 102),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6311,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3320,Z6992,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3617,Z7144,(R u65 Z233 65)⟩,⟨(R u86 Z1111 86),Z4884,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2002,Z5662,Z2002,Z2002⟩,⟨(R u127 Z2850 127),Z6599,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3827,(R Z7493 u88 88),(R u65 Z434 65)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z5026 u102 102),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u44 Z2151 44),Z5826,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3037 63),Z6784,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z618,(R Z4232 u84 84),Z7603,Z618⟩,⟨(R u90 Z1527 90),Z5172,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2345 u111 111),Z6062,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3222,Z6867,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z760 15),Z4750,Z7741,(R u15 Z760 15)⟩,⟨(R Z1815 u100 100),(R Z5304 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2633 113),(R Z6371 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3397,Z7014,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3463,Z7074,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z926,(R Z4782 u84 84),Z7773,Z926⟩,⟨(R u36 Z1837 36),Z5462,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2701 49),Z6454,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z300,Z3670,(R Z7307 u88 88),Z300⟩,⟨(R Z1180 u88 88),Z4914,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u36 Z2042 36),Z5730,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2902,Z6703,Z2902,Z2902⟩⟩,⟨⟨Z486,Z3878,(R Z7519 u88 88),Z486⟩,⟨Z1394,(R Z5060 u84 84),Z1394,Z1394⟩,⟨(R Z2188 u108 108),Z5856,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3108,Z6808,Z3108,Z3108⟩⟩,⟨⟨Z691,(R Z4520 u102 102),Z7660,Z691⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5221 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2380,Z6126,Z2380,Z2380⟩,⟨(R u127 Z3250 127),Z6900,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3525,Z7099,(R u65 Z127 65)⟩,⟨Z975,Z4836,Z7828,Z975⟩,⟨(R Z1922 u102 102),Z5506,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2756,Z6507,Z2756,Z2756⟩⟩,⟨⟨Z353,Z3722,Z7354,Z353⟩,⟨Z1248,(R Z4957 u102 102),Z1248,Z1248⟩,⟨Z2108,(R Z5789 u102 102),Z2108,Z2108⟩,⟨(R u113 Z2955 113),Z6728,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z543 79),Z4040,(R Z7542 u88 88),(R u79 Z543 79)⟩,⟨Z1430,Z5100,Z1430,Z1430⟩,⟨(R u44 Z2246 44),Z5982,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3154 127),Z6828,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z715,Z4652,Z7689,Z715⟩,⟨(R Z1656 u88 88),(R Z5257 u84 84),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),Z6250,(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,⟨(R u127 Z3291 127),Z6974,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),Z3589,Z7125,(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨(R Z1048 u22 22),(R Z4870 u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1941,(R Z5623 u102 102),Z1941,Z1941⟩,⟨(R u63 Z2808 63),Z6558,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z394,Z3765,Z7434,Z394⟩,⟨(R u90 Z1320 90),(R Z5003 u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u44 Z2139 44),(R Z5809 u102 102),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2997,Z6767,Z2997,Z2997⟩⟩,⟨⟨Z586,(R Z4156 u102 102),Z7568,Z586⟩,⟨Z1496,Z5146,Z1496,Z1496⟩,⟨Z2326,Z6023,Z2326,Z2326⟩,⟨Z3200,Z6846,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z742 79),(R Z4734 u84 84),Z7720,(R u79 Z742 79)⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),(R Z5285 u84 84),(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,⟨(R u49 Z2546 49),Z6342,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3326,Z6997,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z244,Z3632,Z7150,Z244⟩,⟨(R u86 (R u82 Z1121 82) 86),Z4889,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2009,(R Z5679 u102 102),Z2009,Z2009⟩,⟨Z2871,Z6618,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z446 65),Z3832,(R Z7500 u88 88),(R u65 Z446 65)⟩,⟨Z1341,Z5031,Z1341,Z1341⟩,⟨Z2155,Z5831,Z2155,Z2155⟩,⟨(R u127 Z3051 127),Z6789,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4333 u102 102),Z7634,(R u79 Z645 79)⟩,⟨(R u90 Z1533 90),Z5177,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2354,Z6071,Z2354,Z2354⟩,⟨Z3226,Z6873,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z766 15),Z4757,Z7746,(R u15 Z766 15)⟩,⟨(R u36 Z1821 36),(R Z5311 u84 84),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2645,(R Z6379 u88 88),Z2645,Z2645⟩,⟨Z3417,Z7025,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3500,Z7079,(R u1 Z40 1)⟩,⟨Z939,(R Z4804 u102 102),Z7780,Z939⟩,⟨Z1892,(R Z5475 u102 102),Z1892,Z1892⟩,⟨(R u113 Z2727 113),Z6466,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3677,(R Z7312 u88 88),(R u15 Z317 15)⟩,⟨Z1189,(R Z4924 u84 84),Z1189,Z1189⟩,⟨(R u112 Z2064 112),Z5736,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2909 u88 88),Z6713,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z492,Z3882,(R Z7523 u88 88),Z492⟩,⟨Z1402,(R Z5065 u84 84),Z1402,Z1402⟩,⟨Z2215,Z5866,Z2215,Z2215⟩,⟨Z3119,Z6814,Z3119,Z3119⟩⟩,⟨⟨Z696,Z4536,Z7669,Z696⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5239 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u112 Z2390 112),Z6139,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 Z3256 127),(R Z6947 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z139,Z3546,Z7104,Z139⟩,⟨Z979,Z4846,Z7841,Z979⟩,⟨Z1929,(R Z5589 u102 102),Z1929,Z1929⟩,⟨Z2770,Z6523,Z2770,Z2770⟩⟩,⟨⟨Z372,Z3733,Z7361,Z372⟩,⟨(R u90 Z1264 90),Z4979,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2113,(R Z5794 u102 102),Z2113,Z2113⟩,⟨Z2965,Z6735,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z551 79),Z4076,(R Z7549 u88 88),(R u79 Z551 79)⟩,⟨Z1439,Z5120,Z1439,Z1439⟩,⟨(R u44 (R u36 Z2256 36) 44),Z5987,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u127 Z3165 127),Z6832,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z720,Z4664,Z7694,Z720⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5262 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2518 49),Z6286,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),Z6980,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3598,Z7130,(R u1 Z200 1)⟩,⟨(R u86 Z1057 86),(R Z4875 u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1945,Z5641,Z1945,Z1945⟩,⟨(R u63 Z2826 63),Z6566,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z402 u88 88),Z3794,Z7450,(R Z402 u88 88)⟩,⟨(R u90 Z1324 90),Z5007,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2143,(R Z5816 u102 102),Z2143,Z2143⟩,⟨(R u90 Z3004 90),Z6772,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z605,Z4172,Z7588,Z605⟩,⟨Z1503,(R Z5159 u102 102),Z1503,Z1503⟩,⟨Z2330,Z6038,Z2330,Z2330⟩,⟨Z3211,Z6853,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z747 79),Z4740,Z7730,(R u79 Z747 79)⟩,⟨(R u36 Z1772 36),(R Z5293 u84 84),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2598 49),(R Z6354 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3375,Z7001,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z258,Z3641,Z7155,Z258⟩,⟨Z1132,Z4895,Z1132,Z1132⟩,⟨(R Z2024 u111 111),Z5692,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2880,Z6627,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z452 65),Z3848,(R Z7504 u88 88),(R u65 Z452 65)⟩,⟨Z1364,Z5036,Z1364,Z1364⟩,⟨Z2169,Z5838,Z2169,Z2169⟩,⟨(R u127 Z3062 127),(R Z6793 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4352,Z7641,(R u79 Z656 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5191,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2358,Z6090,Z2358,Z2358⟩,⟨(R u63 Z3232 63),Z6881,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z4765,Z7753,(R u112 (R u79 Z788 79) 112)⟩,⟨(R u36 Z1825 36),Z5436,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u36 Z2664 36),(R Z6391 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3433,Z7034,Z3433,Z3433⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38093 ok38093)
