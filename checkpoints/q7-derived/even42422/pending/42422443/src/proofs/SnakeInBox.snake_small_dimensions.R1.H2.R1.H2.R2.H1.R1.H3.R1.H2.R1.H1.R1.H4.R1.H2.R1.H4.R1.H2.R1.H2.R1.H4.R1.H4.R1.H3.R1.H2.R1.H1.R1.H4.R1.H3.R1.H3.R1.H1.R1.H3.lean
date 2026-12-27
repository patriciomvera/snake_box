import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s14739 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 91262015406088) (lf 90119) (lf 90119)) (lf 11585104751532957843482) (lf 8255135803) (lf 9150404799263056248856)) (node (node (lf 10182981046451145187346) (lf 7785480204) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 62127843434513) (lf 3326221) (lf 1116998268757737512)) (node (node (lf 6509830169) (lf 828760191729549360) (lf 6509830169) (lf 6509830169)) (lf 138003407855819) (lf 3539287) (lf 123158187999296)) (node (lf 35737416605737) (lf 62129722712109) (lf 702640709660016656) (lf 14966161428))) (node (node (node (lf 1812045835) (lf 93465468026888) (lf 1812045835) (lf 1812045835)) (lf 516143) (lf 1056879) (lf 9150666008041444212760)) (node (node (lf 1269787) (lf 6979715092) (lf 1269787) (lf 1269787)) (lf 102158438020456222141603906) (lf 3522845) (lf 819750793317302316)) (node (node (lf 1368103) (lf 120952453627952) (lf 1368103) (lf 1368103)) (lf 12839492374438441861204) (lf 3178857) (lf 123159664394326)) (node (lf 3825623061) (lf 1974385) (lf 1134986279256391696) (lf 12818743344))) (node (node (node (lf 11745239183) (lf 7785185288) (lf 11745239183) (lf 11745239183)) (lf 680003) (lf 8658067577) (lf 116558702215196)) (node (node (lf 51129237020685) (lf 120954064437268) (lf 51129237020685) (lf 51129237020685)) (lf 51132995510293) (lf 3424565) (lf 14362001452)) (node (node (lf 1400875) (lf 97863783481394) (lf 1400875) (lf 1400875)) (lf 778319) (lf 3375481) (lf 14965792788)) (node (lf 1515577) (lf 17181843694) (lf 8265006115321614434320) (lf 945864779774967878))) (node (node (node (lf 10738606222) (lf 828755793682972684) (lf 10738606222) (lf 10738606222)) (lf 12175328519692063694914) (lf 17248952545) (lf 136347495268392)) (node (node (lf 1319067) (lf 828753597881057318) (lf 1319067) (lf 1319067)) (lf 2040021) (lf 3260741) (lf 116559910174766)) (node (lf 131403384971431) (lf 843843) (lf 10200834072) (lf 6980100108)) (node (lf 8120639513) (lf 8121147447) (lf 8264843990133075312664) (lf 114356457824336)))) (node (node (node (node (lf 1543577607) (lf 6979485704) (lf 1543577607) (lf 1543577607)) (lf 9224227823600260169882) (lf 138555311210682) (lf 8265006119719660945432)) (node (node (lf 5838675991) (lf 945847186716147732) (lf 5838675991) (lf 5838675991)) (lf 1513271052884099088) (lf 3490065) (lf 14630469672)) (node (node (lf 10805813401) (lf 990889780730806320) (lf 10805813401) (lf 10805813401)) (lf 9224371956382669815962) (lf 3277149) (lf 9150539929242110165056)) (node (lf 62126769446957) (lf 1639371844329750572) (lf 8855139796094808195088) (lf 105014769516586))) (node (node (node (lf 2885902347) (lf 114354578391048) (lf 2885902347) (lf 2885902347)) (lf 1564847) (lf 115457138689183988937637950) (lf 1080949679992406044)) (node (node (lf 3959644179) (lf 101162317971476) (lf 3959644179) (lf 3959644179)) (lf 119861130461395) (lf 3522847) (lf 1080959575597105196)) (node (node (lf 12215238823) (lf 945864778902454320) (lf 12215238823) (lf 12215238823)) (lf 139103053766869) (lf 3244397) (lf 131956428636256)) (node (lf 169328549183508) (lf 70926084186217) (lf 927820693310373904) (lf 108858027065412))) (node (node (node (lf 1187857) (lf 7785480200) (lf 1187857) (lf 1187857)) (lf 178126521409602) (lf 8658034801) (lf 131951865233436)) (node (node (lf 10478164980977407000588) (lf 765703199339659302) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 14765695186) (lf 3391803) (lf 1008919572671741996)) (node (node (lf 12483674283) (lf 936849884811231288) (lf 12483674283) (lf 12483674283)) (lf 1827023) (lf 3506553) (lf 4228251656)) (node (lf 8120639543) (lf 17181843664) (lf 117657408552976) (lf 108858631249990))) (node (node (node (lf 114359947894926) (lf 6979715084) (lf 114359947894926) (lf 114359947894926)) (lf 14631420107) (lf 3162371) (lf 927837185984806952)) (node (node (lf 1269911) (lf 91267250290726) (lf 1269911) (lf 1269911)) (lf 2039961) (lf 3260743) (lf 105565330604086)) (node (lf 1071961176664260750) (lf 7986815079) (lf 360483) (lf 14965669908)) (node (lf 66524279021593) (lf 70926621122665) (lf 10200875032) (lf 120953259155548)))) (node (node (node (node (lf 22541129293831) (lf 91262686642184) (lf 22541129293831) (lf 22541129293831)) (lf 16980123805) (lf 14020102025499227619436) (lf 116558433779736)) (node (node (lf 13745439023113) (lf 97859890708500) (lf 13745439023113) (lf 13745439023113)) (lf 123709085573265) (lf 3424537) (lf 16912449576)) (node (node (lf 10805780625) (lf 101159633616944) (lf 10805780625) (lf 10805780625)) (lf 53332555816989) (lf 3440993) (lf 123159127523406)) (node (lf 62125695639569) (lf 7584211023) (lf 864770297587630096) (lf 12818350128))) (node (node (node (lf 1206988890464952330) (lf 7785021448) (lf 1206988890464952330) (lf 1206988890464952330)) (lf 11806492703664705503264) (lf 2056439) (lf 1080949679992438812)) (node (node (lf 12550643867) (lf 7785185300) (lf 12550643867) (lf 12550643867)) (lf 1744981) (lf 3424553) (lf 12885426220)) (node (node (lf 26940786663433) (lf 114356994572336) (lf 26940786663433) (lf 26940786663433)) (lf 1135030266232520916) (lf 3408241) (lf 138555109113976)) (node (lf 93696104730989123407757334) (lf 70926084153393) (lf 1116971880478507024) (lf 115455096930372))) (node (node (node (lf 18143082815497) (lf 114354578161676) (lf 18143082815497) (lf 18143082815497)) (lf 12027664488512300269574) (lf 8657969217) (lf 100059182366760)) (node (node (lf 120957017759898) (lf 91264028901414) (lf 120957017759898) (lf 120957017759898)) (lf 12618104422856248573974) (lf 3440961) (lf 1117009263874179116)) (node (node (lf 26941055131661) (lf 115455700910148) (lf 26941055131661) (lf 26941055131661)) (lf 12987084341976450695200) (lf 3391869) (lf 6980100104)) (node (lf 31339772715033) (lf 66528306159701) (lf 138548129792016) (lf 122608835002438))) (node (node (node (lf 5570207763) (lf 101162049536012) (lf 5570207763) (lf 5570207763)) (lf 44535523139655) (lf 3293443) (lf 1080963973643681832)) (node (node (lf 8191210140627507527822) (lf 91267250618406) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 67626206978131) (lf 3244369) (lf 116560447045686)) (node (lf 26941189365777) (lf 66527500754985) (lf 5756068777307456864272) (lf 122609103093780)) (node (lf 136902151184537) (lf 13872528070710259515448) (lf 864774695634173976) (lf 14966161512)))) (node (node (node (node (lf 1188972292932182022) (lf 91266444738568) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 16913006748) (lf 17249050845) (lf 131951596797976)) (node (node (lf 10330428900450345598984) (lf 111055640854548) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1080987069898670224) (lf 3375389) (lf 1080981565829988392)) (node (node (lf 15101075617) (lf 101162317971504) (lf 15101075617) (lf 15101075617)) (lf 68725987057749) (lf 3539297) (lf 123159530176596)) (node (lf 12483739827) (lf 16175194319) (lf 963849490866176016) (lf 6979838000))) (node (node (node (lf 1140973579) (lf 101162049536008) (lf 1140973579) (lf 1140973579)) (lf 1153027620231119008) (lf 1958111) (lf 105563585773596)) (node (node (lf 1286173) (lf 990907372917112852) (lf 1286173) (lf 1286173)) (lf 64327135158341) (lf 3359023) (lf 1080969471201902636)) (node (node (lf 57727649128457) (lf 7248609328) (lf 57727649128457) (lf 57727649128457)) (lf 1826911) (lf 3506545) (lf 8043744303011894837332)) (node (lf 135802102669479) (lf 111225898279995991998988336) (lf 8855220860888101011472) (lf 12818677828))) (node (node (node (lf 44533509398537) (lf 91262686642188) (lf 44533509398537) (lf 44533509398537)) (lf 14362984647) (lf 17249050849) (lf 113254932512808)) (node (node (lf 221207) (lf 91266444820518) (lf 221207) (lf 221207)) (lf 1843415) (lf 3547567) (lf 1117024657037197356)) (node (node (lf 1433647) (lf 990907374527807570) (lf 1433647) (lf 1433647)) (lf 17248821469) (lf 3506557) (lf 6375899148)) (node (lf 4362543129) (lf 8121131093) (lf 9150666003643397701648) (lf 111057922941002))) (node (node (node (lf 1946361877) (lf 945870276460675084) (lf 1946361877) (lf 1946361877)) (lf 8781650092016033906830) (lf 3293449) (lf 954868679756480552)) (node (node (lf 4362346525) (lf 93465468076074) (lf 4362346525) (lf 4362346525)) (lf 67626072694811) (lf 3342675) (lf 113262583201856)) (node (lf 62125695688745) (lf 1621361843598311464) (lf 83572547584016) (lf 122610311200788)) (node (lf 136351858475160) (lf 17249018041) (lf 95667712540696) (lf 3221323784))))) (node (node (node (node (node (lf 155659) (lf 3221389320) (lf 155659) (lf 155659)) (lf 12550824107) (lf 16980599003) (lf 102264782405656)) (node (node (lf 1677910035) (lf 7785512972) (lf 1677910035) (lf 1677910035)) (lf 62128917192721) (lf 3375377) (lf 13825065000)) (node (node (lf 4362346513) (lf 97861098684464) (lf 4362346513) (lf 4362346513)) (lf 8191345281055680184474) (lf 3359067) (lf 131954281152576)) (node (lf 26941055115281) (lf 68726792478765) (lf 7084252365015470014480) (lf 14966226964))) (node (node (node (lf 2885787659) (lf 97859890708488) (lf 2885787659) (lf 2885787659)) (lf 1581247) (lf 1007735) (lf 85764860084252)) (node (node (lf 1946378259) (lf 7248150548) (lf 1946378259) (lf 1946378259)) (lf 102158438002440724053245970) (lf 3359007) (lf 837765192095219756)) (node (node (lf 30239724216359) (lf 6979878960) (lf 30239724216359) (lf 30239724216359)) (lf 12839492372788973043740) (lf 3211625) (lf 131955757547606)) (node (lf 7852204083) (lf 62129856946281) (lf 783705503087034384) (lf 7785406512))) (node (node (node (lf 13892722831) (lf 114356457701384) (lf 13892722831) (lf 13892722831)) (lf 178126521409602) (lf 8658067569) (lf 117658213859356)) (node (node (lf 10477894764999764770828) (lf 7248609300) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 64327672045589) (lf 3359031) (lf 15033172012)) (node (node (lf 32438747504683) (lf 97864320352306) (lf 32438747504683) (lf 32438747504683)) (lf 1843423) (lf 3408249) (lf 122608834625599)) (node (lf 4362543159) (lf 16175186128) (lf 8855301925681393827856) (lf 1004418178912763974))) (node (node (node (lf 114359947894926) (lf 97859890708492) (lf 114359947894926) (lf 114359947894926)) (lf 12175256455500754599946) (lf 17248952513) (lf 138546786959400)) (node (node (lf 1319063) (lf 828753598149492774) (lf 1319063) (lf 1319063)) (lf 1745049) (lf 3293509) (lf 123156980039726)) (node (lf 131403384938639) (lf 843811) (lf 10469269532) (lf 14966128652)) (node (lf 35737953443865) (lf 16712130743) (lf 83565836828696) (lf 115455701016658)))) (node (node (node (node (lf 2617319431) (lf 7247921160) (lf 2617319431) (lf 2617319431)) (lf 12953542813) (lf 2072701) (lf 8855301930079440338968)) (node (node (lf 12282175639) (lf 91266444738580) (lf 12282175639) (lf 12282175639)) (lf 15101206735) (lf 3522833) (lf 15033172008)) (node (node (lf 10805813393) (lf 97863514603568) (lf 10805813393) (lf 10805813393)) (lf 1810525) (lf 3318163) (lf 9298167925027583557696)) (node (lf 62125695672337) (lf 1639378441399517228) (lf 79167790317584) (lf 122606955855914))) (node (node (node (lf 24740152582155) (lf 120952453464072) (lf 24740152582155) (lf 24740152582155)) (lf 11806208975238511067168) (lf 2105591) (lf 864776894657429532)) (node (node (lf 6107127819) (lf 115454224400404) (lf 6107127819) (lf 6107127819)) (lf 14363033811) (lf 3162407) (lf 1008906378532012076)) (node (node (lf 12215238823) (lf 108858631045168) (lf 12215238823) (lf 12215238823)) (lf 139103053766813) (lf 3342701) (lf 136354475212896)) (node (lf 169332575764500) (lf 62129722695761) (lf 954842291477250064) (lf 122608834625604))) (node (node (node (lf 9346855575561) (lf 7785512968) (lf 9346855575561) (lf 9346855575561)) (lf 1630279) (lf 8658034785) (lf 136349911810076)) (node (node (lf 10478164982626875768844) (lf 765703203097755686) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 47834326425623) (lf 3350935) (lf 1080977167783411756)) (node (node (lf 12483674283) (lf 101162318364728) (lf 12483674283) (lf 12483674283)) (lf 1843297) (lf 3539321) (lf 12818186248)) (node (lf 35737953558569) (lf 7852679251) (lf 123154966773776) (lf 122608834904134))) (node (node (node (lf 13959954577) (lf 7248150540) (lf 13959954577) (lf 13959954577)) (lf 1687755) (lf 3187075) (lf 1080959575597105192)) (node (node (lf 1269903) (lf 945847188998209574) (lf 1269903) (lf 1269903)) (lf 1117015867253227672) (lf 3162443) (lf 8043645207327418089526)) (node (lf 1071961176664227982) (lf 7047274567) (lf 12885426211) (lf 6375899156)) (node (lf 106115288719513) (lf 66528306077753) (lf 954846689523728408) (lf 122610311299164)))) (node (node (node (node (lf 22541666164743) (lf 801731996492808200) (lf 22541666164743) (lf 22541666164743)) (lf 12886425756) (lf 14020102025499227619420) (lf 117657945423896)) (node (node (lf 18143619751945) (lf 101158828245012) (lf 18143619751945) (lf 18143619751945)) (lf 16175079633) (lf 3473689) (lf 1080977167783411752)) (node (node (lf 12953329817) (lf 936849882931986480) (lf 12953329817) (lf 12953329817)) (lf 68725718605909) (lf 3473761) (lf 131955220676686)) (node (lf 62126769446929) (lf 7584210991) (lf 9664004112) (lf 6375899184))) (node (node (node (lf 1206988891270258698) (lf 97863514603528) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 96718788228421268019740704) (lf 2056431) (lf 95667980976156)) (node (node (lf 14698127515) (lf 114356189265940) (lf 14698127515) (lf 14698127515)) (lf 51132995625029) (lf 3522857) (lf 927847081589604396)) (node (node (lf 57727649128487) (lf 115456506216496) (lf 57727649128487) (lf 57727649128487)) (lf 1008927827197329564) (lf 3441009) (lf 8043735292514105196622)) (node (lf 101717107957927) (lf 62129454063665) (lf 1134986279256424464) (lf 120952655151172))) (node (node (node (lf 26939175837705) (lf 120952453234700) (lf 26939175837705) (lf 26939175837705)) (lf 12027736546106338197510) (lf 8657838145) (lf 102258474057768)) (node (node (lf 270363) (lf 891803990382477350) (lf 270363) (lf 270363)) (lf 14430134471) (lf 3473729) (lf 1135023662652096556)) (node (node (lf 59926672416811) (lf 115456506216516) (lf 59926672416811) (lf 59926672416811)) (lf 106390194929471084095471648) (lf 3416479) (lf 14966128648)) (node (lf 66524279136297) (lf 8121131123) (lf 8855364976076177129488) (lf 936859779543466058))) (node (node (node (lf 3422773267) (lf 101162317971468) (lf 3422773267) (lf 3422773267)) (lf 43435743043599) (lf 3350935) (lf 1116992771199516712)) (node (node (lf 1318945) (lf 801734195516145706) (lf 1318945) (lf 1318945)) (lf 51133398278171) (lf 3260753) (lf 117659958689846)) (node (lf 62125695688749) (lf 66528037642281) (lf 684626310882066448) (lf 114355585286164)) (node (lf 105565532897432) (lf 13872496543863466164280) (lf 10200907800) (lf 7785480287)))) (node (node (node (node (lf 1188972293469052934) (lf 91266713174024) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 532543) (lf 140754468946140) (lf 136349643374616)) (node (node (lf 12416393367) (lf 114354578391060) (lf 12416393367) (lf 12416393367)) (lf 1728595) (lf 3391773) (lf 1080987063388209192)) (node (node (lf 319523) (lf 101162854842416) (lf 319523) (lf 319523)) (lf 53332555767837) (lf 3162467) (lf 131955623329876)) (node (lf 1491123) (lf 16175194287) (lf 1008885487810969616) (lf 12818645040))) (node (node (node (lf 3154255887) (lf 101162317971464) (lf 3154255887) (lf 3154255887)) (lf 565315) (lf 1958079) (lf 7822284264148849655836)) (node (node (lf 15944730714125) (lf 115455700910100) (lf 15944730714125) (lf 15944730714125)) (lf 46734814781461) (lf 3408175) (lf 1116998268757737516)) (node (node (lf 57728185999369) (lf 7785480240) (lf 57728185999369) (lf 57728185999369)) (lf 794719) (lf 3539313) (lf 8265123246295321624660)) (node (lf 9076653869361651925142) (lf 111225898279995991730552880) (lf 8855256889685120040976) (lf 7248535620))) (node (node (node (lf 82208726765350394861289480) (lf 828753594659684364) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1712327) (lf 17249050817) (lf 116553870049320)) (node (node (lf 221199) (lf 91266713255974) (lf 221199) (lf 221199)) (lf 2040023) (lf 3178821) (lf 1135043453861691436)) (node (node (lf 26941189349415) (lf 115456506396754) (lf 26941189349415) (lf 26941189349415)) (lf 9445746397716005126304) (lf 3359103) (lf 108858027065356)) (node (lf 8120705081) (lf 8389566549) (lf 9298239956233342550032) (lf 945870277333106768))) (node (node (node (lf 46731190542357) (lf 114356457701388) (lf 46731190542357) (lf 46731190542357)) (lf 1712209) (lf 3326217) (lf 963875879145439272)) (node (node (lf 6509830173) (lf 93466273382442) (lf 6509830173) (lf 6509830173)) (lf 104576584825608357357961242) (lf 3359063) (lf 116561118134336)) (node (lf 35737416622097) (lf 1621361844068098088) (lf 8855121781696298680336) (lf 6980100116)) (node (lf 136352328261784) (lf 140754200477880) (lf 7084369463003828371480) (lf 101158827950088))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 4563566600) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12550824091) (lf 16980598971) (lf 105563317338136)) (node (node (lf 1677910023) (lf 91262686642196) (lf 1677910023) (lf 1677910023)) (lf 1513271053890756686) (lf 3440913) (lf 14227767336)) (node (node (lf 6509830161) (lf 891810587452260400) (lf 6509830161) (lf 6509830161)) (lf 9224371956933029675162) (lf 3490139) (lf 136352327729216)) (node (lf 62125695672361) (lf 68727060930605) (lf 85771570872336) (lf 860285396503117862))) (node (node (node (lf 5033271307) (lf 101158828245000) (lf 5033271307) (lf 5033271307)) (lf 1564859) (lf 1007727) (lf 864776894657396764)) (node (node (lf 3959660571) (lf 7785021460) (lf 3959660571) (lf 3959660571)) (lf 102158438020455122562727954) (lf 3440927) (lf 864786790262095916)) (node (node (lf 88859811084653856798556166) (lf 7248314416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139103322218715) (lf 3309929) (lf 123159932829786)) (node (lf 7852154901) (lf 62129856946257) (lf 864770297587662864) (lf 105015306387506))) (node (node (node (lf 13892968591) (lf 115456506216456) (lf 13892968591) (lf 13892968591)) (lf 21743837250) (lf 8658067553) (lf 119857237147676)) (node (node (lf 10478164982626875818004) (lf 7785480212) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 64327135043605) (lf 3424567) (lf 16107044908)) (node (node (lf 90068884478223274941366282) (lf 97864320385074) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1827035) (lf 3424633) (lf 14966128703)) (node (lf 3825655849) (lf 140753663541456) (lf 113259361976336) (lf 990900776048754758))) (node (node (node (lf 13959831694) (lf 101158828245004) (lf 13959831694) (lf 13959831694)) (lf 12175328513094792527882) (lf 17248821441) (lf 864786790262095912)) (node (node (lf 1319055) (lf 945847186716393510) (lf 1319055) (lf 1319055)) (lf 2040033) (lf 3342661) (lf 131953073193006)) (node (lf 855780147877691534) (lf 13060808272824844697634) (lf 10469531676) (lf 7248535564)) (node (lf 66524816023593) (lf 16577650871) (lf 819738698689347608) (lf 122609640210514)))) (node (node (node (node (lf 4764803079) (lf 7784792072) (lf 4764803079) (lf 4764803079)) (lf 16980123835) (lf 70926889558125) (lf 9150449835259330035736)) (node (node (lf 14429905047) (lf 91267250044948) (lf 14429905047) (lf 14429905047)) (lf 16174948559) (lf 3326229) (lf 16107044904)) (node (node (lf 12953329821) (lf 97863783039024) (lf 12953329821) (lf 12953329821)) (lf 53332555817045) (lf 3375457) (lf 9150666030031676768320)) (node (lf 35737416572945) (lf 7584211051) (lf 783705503087001616) (lf 105015306240048))) (node (node (node (lf 24740957921293) (lf 6979715080) (lf 24740957921293) (lf 24740957921293)) (lf 11806492703664705568816) (lf 2105583) (lf 10469343260)) (node (node (lf 6107389979) (lf 120952453627924) (lf 6107389979) (lf 6107389979)) (lf 14631469267) (lf 3309863) (lf 1116992771199516716)) (node (node (lf 1425575) (lf 108859436351536) (lf 1425575) (lf 1425575)) (lf 139103322218653) (lf 3285391) (lf 138553498501216)) (node (lf 1499191) (lf 62129722695729) (lf 1008885487811002384) (lf 111057050353732))) (node (node (node (lf 26939175854093) (lf 3221389324) (lf 26939175854093) (lf 26939175854093)) (lf 47834057990151) (lf 8658034753) (lf 138548935098396)) (node (node (lf 14832345243) (lf 801731996492890150) (lf 14832345243) (lf 14832345243)) (lf 12618104422856248672326) (lf 3375425) (lf 1008922871206674476)) (node (node (lf 1425579) (lf 101162855268408) (lf 1425579) (lf 1425579)) (lf 12987084341976450695248) (lf 3187075) (lf 6375899144)) (node (lf 35737953558553) (lf 7852679219) (lf 131951059927056) (lf 108858899685446))) (node (node (node (lf 1543675923) (lf 7785021452) (lf 1543675923) (lf 1543675923)) (lf 1786059) (lf 3219847) (lf 864791188308672552)) (node (node (lf 1237135) (lf 91266713714726) (lf 1237135) (lf 1237135)) (lf 1794139) (lf 3178833) (lf 8855301946572114755638)) (node (lf 26941189365801) (lf 7047274535) (lf 12885450816) (lf 14965833748)) (node (lf 136902151184567) (lf 13872528070710259515496) (lf 1080947480969150488) (lf 120953527591004)))) (node (node (node (node (lf 22541666230281) (lf 828753594659684360) (lf 22541666230281) (lf 22541666230281)) (lf 16913006778) (lf 14020102025499227553884) (lf 119856968712216)) (node (node (lf 84626873552489231146975240) (lf 4563795988) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 15101206673) (lf 3490073) (lf 1080980466318344232)) (node (node (lf 12953329809) (lf 990893079265738800) (lf 12953329809) (lf 12953329809)) (lf 51133398294557) (lf 3490145) (lf 117661971955796)) (node (lf 1466419) (lf 7449960495) (lf 927820693310341136) (lf 122608834625584))) (node (node (node (lf 1206988891270283277) (lf 97863783038984) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 12953526433) (lf 2056415) (lf 7084369465202851627036)) (node (node (lf 14698373275) (lf 114356457701396) (lf 14698373275) (lf 14698373275)) (lf 64327672045651) (lf 3162411) (lf 954868679756480556)) (node (node (lf 57727112241161) (lf 120953259130928) (lf 57727112241161) (lf 57727112241161)) (lf 1135030266232520860) (lf 3457393) (lf 8265096221399022469198)) (node (lf 101717107957911) (lf 111225898279995991999184944) (lf 7084333429808762830864) (lf 6980100164))) (node (node (node (lf 44531361882121) (lf 6979485708) (lf 44531361882121) (lf 44531361882121)) (lf 12027736550504384708614) (lf 17249050873) (lf 105557411594280)) (node (node (lf 270359) (lf 936839987327270950) (lf 270359) (lf 270359)) (lf 9076798001593970114710) (lf 3506497) (lf 1080987063388209196)) (node (node (lf 59926403964941) (lf 120954064437316) (lf 59926403964941) (lf 59926403964941)) (lf 12987084341976450596896) (lf 3441021) (lf 6375505932)) (node (lf 66524279136281) (lf 68727597867093) (lf 8855391997673941401616) (lf 111057654505546))) (node (node (node (lf 5570256915) (lf 101162854842380) (lf 5570256915) (lf 5570256915)) (lf 8781650092566125297862) (lf 3178761) (lf 12482723880)) (node (node (lf 2214830105) (lf 828755793683021866) (lf 2214830105) (lf 2214830105)) (lf 67626072694859) (lf 3162451) (lf 9150666024534118629430)) (node (lf 35737416622121) (lf 1621361844068098150) (lf 684626311150501904) (lf 122609505796116)) (node (lf 136352328261814) (lf 13872528070710259417144) (lf 1008889885857513496) (lf 14966227048)))) (node (node (node (node (lf 1188972293469110281) (lf 91267250044936) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 516155) (lf 1056891) (lf 138548666662936)) (node (node (lf 12416458905) (lf 115454224236564) (lf 12416458905) (lf 12416458905)) (lf 50033618231379) (lf 3440925) (lf 1117024657037197352)) (node (node (lf 352291) (lf 114354578554928) (lf 352291) (lf 352291)) (lf 68725987057693) (lf 3260771) (lf 136353669906516)) (node (lf 1523891) (lf 16040714415) (lf 1080943082922639376) (lf 6980100144))) (node (node (node (lf 5301739535) (lf 115454224400392) (lf 5301739535) (lf 5301739535)) (lf 581699) (lf 9445859000902036996286) (lf 8265006121918684200988)) (node (node (lf 51129237069845) (lf 115456506216468) (lf 51129237069845) (lf 51129237069845)) (lf 64327135158293) (lf 3440943) (lf 13825065004)) (node (node (lf 10920724719606218145800) (lf 7785513008) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 778331) (lf 3277173) (lf 8855419056655101018196)) (node (lf 9076653869361651826838) (lf 111225898279994892218925104) (lf 9150404794865009737744) (lf 7785406532))) (node (node (node (lf 82209907429036952849072140) (lf 91266444738572) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1704134) (lf 17249018097) (lf 123151745122344)) (node (node (lf 188431) (lf 91267250126886) (lf 188431) (lf 188431)) (lf 1761433) (lf 3195205) (lf 105564793733166)) (node (node (lf 91277957943850287122169870) (lf 7785513064) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 876647) (lf 3383707) (lf 122608834625548)) (node (lf 3825541145) (lf 13724936103172250681428) (lf 7084252369413516525592) (lf 990906273606893648))) (node (node (node (lf 5704458261) (lf 114356994572300) (lf 5704458261) (lf 5704458261)) (lf 62128917192783) (lf 3178765) (lf 1008911876090232872)) (node (node (lf 2214797329) (lf 828755797172748330) (lf 2214797329) (lf 2214797329)) (lf 104576584825608357357895706) (lf 3424599) (lf 117660629778496)) (node (lf 62126769446959) (lf 7315742795) (lf 9150269686876188377104) (lf 14966128660)) (node (lf 1531963) (lf 8389615707) (lf 100065759117336) (lf 6979420168))))) (node (node (node (node (node (lf 1006706695) (lf 115454224007176) (lf 1006706695) (lf 1006706695)) (lf 16845856939) (lf 16846119099) (lf 7822284261949826400280)) (node (node (lf 3691192343) (lf 91264028819476) (lf 3691192343) (lf 3691192343)) (lf 1513262256791076880) (lf 3457297) (lf 14362001448)) (node (node (lf 6510092321) (lf 936846584397054000) (lf 6510092321) (lf 6510092321)) (lf 9224371956933029609626) (lf 3244381) (lf 138551351017536)) (node (lf 35737416605713) (lf 1639378441600868458) (lf 8264843985735028801552) (lf 105014501474342))) (node (node (node (lf 5033287691) (lf 4563795976) (lf 5033287691) (lf 5033287691)) (lf 1564855) (lf 974959) (lf 10469310492)) (node (node (lf 6107144219) (lf 101162049536020) (lf 6107144219) (lf 6107144219)) (lf 119861130461395) (lf 3490079) (lf 11677319212)) (node (node (lf 88859811120682653817520134) (lf 7785185328) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 123709890977949) (lf 3178861) (lf 138553095848026)) (node (lf 7852204053) (lf 62129856913489) (lf 9664036880) (lf 122607492726834))) (node (node (node (lf 113261375783055) (lf 7248609288) (lf 113261375783055) (lf 113261375783055)) (lf 178126521409602) (lf 8658067521) (lf 123155772080156)) (node (node (lf 10478164982626875817996) (lf 7785512980) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 14832804051) (lf 3359035) (lf 16643981356)) (node (node (lf 90068884532266470469812234) (lf 936849884542795832) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 1827031) (lf 3449251) (lf 14965440520)) (node (lf 3825655833) (lf 140753663541456) (lf 116557896908816) (lf 1004423676470984774))) (node (node (node (lf 114359947894926) (lf 4563795980) (lf 114359947894926) (lf 114359947894926)) (lf 12175328519691862294538) (lf 9482761497348356702400) (lf 11677319208)) (node (node (lf 1826977) (lf 91266444984358) (lf 1826977) (lf 1826977)) (lf 1843353) (lf 3162439) (lf 8265069182209072152622)) (node (lf 1071961176664260774) (lf 7449944167) (lf 138546786926627) (lf 105014500835348)) (node (lf 66524816023577) (lf 2039929) (lf 864774695634141208) (lf 115455969452114)))) (node (node (node (node (lf 13745036271623) (lf 765703198936973320) (lf 13745036271623) (lf 13745036271623)) (lf 16980074653) (lf 68727329366109) (lf 113259898847256)) (node (node (lf 1253401) (lf 93461709930516) (lf 1253401) (lf 1253401)) (lf 14027448465) (lf 3375385) (lf 16643981352)) (node (node (lf 15100813469) (lf 97864319909936) (lf 15100813469) (lf 15100813469)) (lf 68725987057755) (lf 3408225) (lf 116562057658446)) (node (lf 62126769446953) (lf 7584211047) (lf 819734300642836496) (lf 105015708942384))) (node (node (node (lf 1206980094371930122) (lf 7248150536) (lf 1206980094371930122) (lf 1206980094371930122)) (lf 11806492703664705568800) (lf 2105567) (lf 1008892084880769052)) (node (node (lf 85232590957988797898440714) (lf 6979878932) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 14631485651) (lf 3326247) (lf 1135007169977434156)) (node (node (lf 1491111) (lf 114356189265968) (lf 1491111) (lf 1491111)) (lf 139103053717661) (lf 3375473) (lf 136355548954736)) (node (lf 93696104730989123407855638) (lf 62129722499121) (lf 1080943082922672144) (lf 114355585286212))) (node (node (node (lf 26939175854089) (lf 101158828015628) (lf 26939175854089) (lf 26939175854089)) (lf 12027736550504854511682) (lf 8657969249) (lf 95660598984744)) (node (node (lf 14832378013) (lf 828753594659766310) (lf 14832378013) (lf 14832378013)) (lf 12618104422856248672278) (lf 3408193) (lf 1080980466318344236)) (node (node (lf 1523883) (lf 990907372917112900) (lf 1523883) (lf 1523883)) (lf 12986944728738600452128) (lf 3219847) (lf 122608834625544)) (node (lf 66524816023607) (lf 8255332435) (lf 136349106503696) (lf 122608834936902))) (node (node (node (lf 3422724115) (lf 97863514603532) (lf 3422724115) (lf 3422724115)) (lf 1695823) (lf 3285391) (lf 12214255656)) (node (node (lf 1826959) (lf 91267250585638) (lf 1826959) (lf 1826959)) (lf 51133398278219) (lf 3211601) (lf 9150449851752004452406)) (node (lf 35737416622125) (lf 66528037642343) (lf 15033172003) (lf 122608834625556)) (node (lf 136901614297241) (lf 113643749955258445950943288) (lf 1116976278524985368) (lf 7248609375)))) (node (node (node (node (lf 1188963496839159814) (lf 91264028819464) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 16912957596) (lf 16980599005) (lf 123155503644696)) (node (node (lf 10330428900450345598996) (lf 108856349163540) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 16174948497) (lf 3326235) (lf 1117009263874179112)) (node (node (lf 15100813457) (lf 101162049536048) (lf 15100813457) (lf 15100813457)) (lf 68725718605853) (lf 3514795) (lf 119860995244116)) (node (lf 3959873587) (lf 7449731119) (lf 954842291477217296) (lf 114355585286192))) (node (node (node (lf 1171471) (lf 97864319909896) (lf 1171471) (lf 1171471)) (lf 17248559289) (lf 2023663) (lf 100066027552796)) (node (node (lf 119859250954395) (lf 114356994572308) (lf 119859250954395) (lf 119859250954395)) (lf 51132995624981) (lf 3309867) (lf 1008911876090232876)) (node (node (lf 57728186064937) (lf 120954064437296) (lf 57728186064937) (lf 57728186064937)) (lf 1135030266232471708) (lf 3482023) (lf 8855392031758801862734)) (node (lf 101717107859607) (lf 111225344864161882050265136) (lf 95667175669776) (lf 14966128708))) (node (node (node (lf 44533509398541) (lf 7784792076) (lf 44533509398541) (lf 44533509398541)) (lf 14430101703) (lf 17249050865) (lf 360488)) (node (node (lf 270351) (lf 990883183661023270) (lf 270351) (lf 270351)) (lf 1761493) (lf 3522881) (lf 1117015860944044076)) (node (node (lf 59926672416781) (lf 7785480260) (lf 59926672416781) (lf 59926672416781)) (lf 15101305041) (lf 3473789) (lf 14965440524)) (node (lf 4362543145) (lf 8389599349) (lf 8855446040869469945872) (lf 122609103339594))) (node (node (node (lf 1677893651) (lf 114354578554892) (lf 1677893651) (lf 1677893651)) (lf 8781650092566125265038) (lf 3211529) (lf 12885426216)) (node (node (lf 2214830097) (lf 93463052156970) (lf 2214830097) (lf 2214830097)) (lf 50033349713947) (lf 3277139) (lf 116560715481146)) (node (lf 26941189333009) (lf 1621357445551800360) (lf 6715299469142098378768) (lf 122609640030228)) (node (lf 1116998273120780440) (lf 13872528070710125199416) (lf 1116976278525018136) (lf 91262015340552)))) (node (node (node (node (lf 1006739467) (lf 93461709930504) (lf 1006739467) (lf 1006739467)) (lf 516151) (lf 1056887) (lf 9150539907251877609496)) (node (node (lf 101165808427158) (lf 120952453464084) (lf 101165808427158) (lf 101165808427158)) (lf 50033618214931) (lf 3490077) (lf 1135039055815114792)) (node (node (lf 417827) (lf 115454224400432) (lf 417827) (lf 417827)) (lf 68725718556701) (lf 3309923) (lf 138552693194836)) (node (lf 12483739827) (lf 131957436039342) (lf 1116971880478474256) (lf 7248273456))) (node (node (node (lf 5301985295) (lf 6979878920) (lf 5301985295) (lf 5301985295)) (lf 614467) (lf 2105473) (lf 113260167282716)) (node (node (lf 18143888187405) (lf 120953527566356) (lf 18143888187405) (lf 18143888187405)) (lf 64327672045637) (lf 3391797) (lf 14227767340)) (node (node (lf 10920940896786848227366) (lf 97864320057394) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 778327) (lf 3252619) (lf 9298276037806919712880)) (node (lf 9076653868811560468630) (lf 140753663541456) (lf 105562780467216) (lf 909835982755938374))) (node (node (node (lf 82209907429036952849072136) (lf 91267250044940) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 50033081278475) (lf 17249018049) (lf 131948911886376)) (node (node (lf 86441664369572614215221262) (lf 801732000116785190) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 1843413) (lf 3227973) (lf 8855301942174068244526)) (node (lf 91277957943850287122137102) (lf 942183) (lf 3441023) (lf 114355585286156)) (node (lf 8120639529) (lf 8121147479) (lf 85772107743256) (lf 122609505992784))) (node (node (node (lf 5704491029) (lf 7248609292) (lf 5704491029) (lf 5704491029)) (lf 53331750412305) (lf 3293453) (lf 1080969471201902632)) (node (node (lf 4362346521) (lf 828755797709619242) (lf 4362346521) (lf 4362346521)) (lf 121510733439179) (lf 3490135) (lf 119859653066816)) (node (lf 62125695688721) (lf 7315742763) (lf 702640709391581200) (lf 7248535572)) (node (lf 11585104751532957909018) (lf 8389615675) (lf 8855256894083166552088) (lf 7784726536))))))
set_option maxRecDepth 524288 in
private def p14739 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd544d78098882b113c20a897c93a700b44e949d5829e05924b2c96506a9274e0c5803b028601744cf89d1932a120a29ac31d0a69273e20383088a6b03ec141818b005a25f429a851301b6121c02e49cd846226fc02e40ad815a100410049cb811606f24e4c41506a526264c480c69327022404c4985821e0cb41ad453581f6264a297c9a7077110861ff85350726050c2978995098e26140ae43bd816a101c18343b7877a10841db49c781f227024e2c9bb1387135428a83549383114411849bf891213524dec04102d126ee2298230932725f44c980c6937301044af49b788a608c44c08352936b147c1dd49b389ae14ea4d3c97106a9267624a84d4930b036c100498387220eea4b8c5150a71257e1cd816891130e740b4415f872e057a245c05f09160eea2e1c46f09c10bee1fe82fa882b10542afc51d0a1d15764b2805e8473088c11c455b89aa1454444455389c612922a8c91911ea244412488648a9f044c4c5448b891614ea2a6c03d00bd151e15c88948a7f1fe44178155103d14f6434893902aa23e214bc2970785058e11481628a430cec2904537847625c200bc23b002d0d4622583508a6b110c4ce452d82f22612291c21b1305145e0c085c28a1708844d344478436111a282c23d0a4508ce10d823282bb08840ae4147823a051a0a2c11d02890d4e19d8352849f08f41274255847a09520d8c21f0361049e08d8126824b046c092415f8442057a132c23f04c9136610d895e845f086c117422d843608b2115c21b04550a8e12082a284a308f41284253847a094a150c24105410bf619e82fc8947136425144d789b2135a259c4d90965122e26c848a81bf145c06f449f8a2e127a265c5170a09122628b8488892b145c24a40af899602ba240c4cb090111ee265847a800b142c002447f8a1611fa28fc5370a6913062a384c089fb151c27e451d8aa61542264c553099112fe2a984be8953157425444718aba11c2281c55d0a0513ee2ae84fa898f157426344c38aba130a28dc52d0a79142629685088a0f14fc28344f18a7e13c2277c54f09dd129e2a684a688d3153423444f58a9a13d2214c55f085112a62ad842886cb14741b244a78a360d92252c51f06c9037e25380de894712a406f4497894a037a238c4a301bd02be24b80ae800b11c4002446988d20012100c21d04010bee19e82fa859b0cfc16642cf867e0b3a168c33f05a1098e11f826284cf08fc1334261847e0982152c2410549266e19d8350869b0cec1a6434f86760d3a444c10711110c161a283048473046411c497d820a266a4b5c45312f9239611d896a83ff08740ff46ef86561bba0b3c22902cd09d61a4827484ef0d2413b41bd844e06f20dfc227037d0826112820885ab0d1c16a41bb844e06ea184c34506110c0e1a28302860f0d14183435b86860d6a0f7c1ef11c926c604b89af8a2212462a38490935b0c644ac49a39346090a258c547096113fe28b84fe898b151c26249ab87360f02446c0151049221e443888c82c710f40b180f091cb089c1f1808b0375222619d845306a1170e0c181850b85221e4438889058a2392443c2bd0572221a4d4c31b12b1253e15e894e92a30b1415e8950894303ec28c80c509b212824acc10713510d5619d835492ab14442a2c5470a8923ae19d80fb06360d42474c8c112aa0aec4ac4431885610c420d488d911a23ac15d88e89267249c45282bb126526a619d845306a2260411842eb868e0d0c1754969868a0d1c15344798a4a142c23c44b992d212e24d3c03b02bd269622083d7082505ae114816a848708ec12148d1823a008c0a3424982aa092211cc4650471217609c813110b9206e40d882f0266211a25ac8d1026a248a124c37f047604740118147096a0922271c50b09c5268e272848d899612324d0c07f0189267e1c9822102fe00ec0ae499d87260e141dc4447888e08ba4cdc33b089e0a0c1a94245847609124ccc349068e09624c7c117131d01ae36183850e59019603580e500c9018e0218062835f087c0d74017848a005c23bc47709b925f610d897c932f011412c41b3836604ba2e2c28304fa17124cac55d0971264e287849b8aa6126a4c8c115131f0104034498d8446117c0f682389317088c11c498981b601724c3c39302f20eea4c2c3930246057a4c1c33b020e25f41a9898189aa145628b851492ff0454034497d820e08ca0ffc401015a07fa4bdc041022a0182293c3650a4e0e2a4bcc1e303a21ba223bc54f08ed25de22b841a92eb13ec2ae848e92e711ac26d45278a4e153428d4971848a0e2c4b6c4df0a5314fc29444b592da12d24b7c203033913ae275896d8a9a136a4b5c2c50491148607d80df06a2128c2ae850c895f02241ef809907ea0f2624a85170a910f161cc83c4860b100c18243c3878610b41e444ab8a4212aa0b4c22902d109e61a4839d04f111ce23984ae92d3157429744e78a9a13aa235c46b09cd14862a6852089ef153425a446f88de13da291c36b04a511b6236852282cb08a40b249678a9a12aa4b2c513090f14dc24346ef880602cc1824231843608c2306c60d03b6070c0eb86728c1b183437781c50d0118360e481df0cd917ee4b2860d03c207242fd460d92ca1bbc0e3860c92cb076c0e181d90c01258e1d983af129525864b0890d076625024b0c3af0756242a4afc107045d) (q (ReplayFast.packedGroup 6 0xd1c1a4875c84e7259c23a4271823a286a134c097133a08ba013c75704d2009a133c1fd049109561a3834906d608fa129c4e5090200c2126c36d001604d4092423f84b21f3a033c10708a6156c119402784ce1dc414f80270eea09c43ba8001087203bc21780e70692019c3b440278eda091426f852909ca12040128343068a0d240138333066202e42058781005e0df421a8386804f1db4000824509ba11b4270851b09ca1204012873706160d0c1a2834905620b1c3c187770796009c1ba83dd0742102c14c8335009202e401740278eda0914272848109b611ac012823f0e6e1d041a1833907d60fa43a3800d04a6095413982cb05c61cd412682f705ea15bc2b08521004d0a7e1a48347053d099e3b887830ef21db415f824309b6139c01282ef04ce0df43c042ef868e0d1417782af0eed1cde1a3834906d60a7e12c876e849b0a7c12684688e6b0d0c1a2872513f61852399c27f007a013a281c34706920dac275c2590f5512be1a3834904b21f4221ac04907420a62206c34706920dac12c87c6877f139c510403380660bf62408a2885d725c41dc426582aa1e144fb824280031edc3fa873d0fea000412184e10a3609941df83cb0efa01c417583dd034e01e421a82fd081a1fc221ac7f5086a1faa17ec40b0486136c27a82a309ca0d0c1a2833106160ff4000808909021d1419c876305fa009c17b82690fad0bf61a182e10e55009e080899b0a221434248850308e2026417e8027009600ba175c0010fea0efc1e5824309b613d43be807105460a6c047834307ce0f7c17582c90616069c1eb8079095e0404225899b12aa0fd2257c72d065e191a21ac40f0fe10efe1a383450f1509961a3834504ca1e2a1d2c4fd092d09963fa824309b613d41e582a500e21df2063c089020211144d8899a800707a4257400184d21f5c3f8837d0f6e00043f58a3d0fca0bbc15980c70fea0f2c152800304ce097e2758242818f11bc27082428003031c1858439085e10d43ef83bf146a1ccc00087f10f6e09a43eb837d068e0d2412284db09ce099413882590f95000651a87f10f6e09a43eb83430692000412f87350e6e0e941d7897d002e1d4a21ac27b08691cf6162877c886b1d8c1a2834306660cc418587f10f6e09a43eb837d004a10d40ab82110efa28cc38c89b70df51cce1a483450e660d0c39d8439085e1f7c1df873c8f170abc3f2473d84fa1cf2063c2e3018d10d620587f10172278a063c345086a0d0c063840b066a02e419882b1058e1df43db87e500e207fe4d18080818f0d0c30b843512d2187419785df01f60d1430a80a7056228e43f8830b0fea0d3c3be87b70a1a143c12184c70936069426d80c70f4e07fc27b860311a2080c3c54969946e0d1430a8611053a25a43f24a39887210bc1a1827b077e28e430b8a3f84fa186251cc3490c1d10d651c8435085e106a51ec347068a0aba51cc7eb068628e430b8a3b861e187251cc3450c2928de1a38a370c2509a61a2834904d1278601f89e0946f0b8c51b8a35946a1eda51bc3470e2928d63be8a33858a1fd24dac9b5046525f6227828312fa28c64b883ba936b26d4269475d84b21d72517c11303e2262a516c28d04ed287619d831907aa0d444aa83f08a0b27c41bb409d82722872010c02108d1026e04e809b01e1094e1b5800d04a513a615284e90a0923461bf815511a1049e1b68126811b0f940464a2b889a08bc50f83f093d303e44f44a1f89ae152a3b3c44d046511ce23984e48ba7090c4b68388896f0dac1bb4067878e019c1d980570ba511fe25b847f0f0904a609487668a4b287c2924a2989ca0912094c227045204a2513c4c5092d05ee327817b0ca928961e480969447003400d41f7811e07da018c0230061288626d8244943f138c1224a1d875a0dda50dc37f094d1e1e27f82d089d311bc274424f86d6093a3c2c023006507de1f381f68ecf28643c28787034a1d9a50cc225044e0662501c3931405087610e83ff0951285e22881030326273250ac42b086e0f02509c3df01120b42508c00b003611dc12149fb87be02242258101012e123c24884fb0a220b441aa824b04f609724dfc9bf0465046608c89fa93cf041413f89e6941f02241ef82ce941b075404383e1036101ae035872893070f7c50485490a2a13fc1aa80d5059d0b561b98982811b023416a49af935e0d52505c101013128261ef83f0940f187418e85de8de7021c04486f293e7112c4ebc10113ad26ee193835a93130e7402282768463080411884c9099d25964f982448e5f041c4dd45cf8b9e1cac141872e893b029c18a89a0893303dc244849f1311013e082896500bd0136052821d01ee013c061804d00a6125c2488094809f127424c849108e2013c04a41278016049a4ffc39d13fd28164fe8298940705fc1dc455f863204042af4a018322062c330455f9336157c20949c9888a27224ffc04502d527f60a7888893f711941ad4889808a22224fcc03113ef120427249f5828e002c00284b693e70de44f8c46d09b927be075806893db12444f5c4d1046526de08389b693d308c4063849f09a9279e01e805c930b11644c249e589f614341aa49df872600ec2868513132a121c28f899f13be01724f1c033071614ae240852a93c30e5c0ae49df82aa0ee24eec03b02f601724edc463078d27660a1820093af) (ReplayFast.packedGroup 6 0x6143324209816a08222d9c68d03021c0a281c5030cfe05bc3354595830a062433b451b870a1a4223ac00b08e912ae34a81830ba90e7e1b6824d09560dda0d5c18b031216420b2c1ab02ca1654147839f12f6146a2cac065035505960b282db05c20194147839f086610b421d837b12f609ac155810b06120864199841a835706ac2e6804d03061a322c0c523073a09622a1c8c702ae215a2a0c1830d3617b434e86930d2a09fc03e83d9116d148e291859d02da16e2291c171030619aa25fc10107c2021c22584be8a0706040b686de89b3136428b859c835706ac02644bf86aa14441d7c491098a15140d78097034a0fc211ac23507660ebc4614235916a0eb445941ab830a05cc0c581890382140c2918235087616342cf839d0b2a150422482e705ba0b8c2cd85990b2e09f41ec8077130615242a18515097e0d3415b81aa8a8316542cf81c10ae615d42cb854105be166a2bac07d07b223141d688c68a831124080827d06aa144426085450a82165c16b859913f628241eb80790b4208442bf454180fa0f640d545238b22146e29181fa8a07070417282db05c20ba4281823503da10ec2c7858d0b36165c2b98087073a113c080807d0b2a025c13e89ae8a07164433e867b0cf2179c032844f0202022403e827b0add1236225810106a9059614a816487d7021c4eb4165822e263c281404d8d8a1504216843702ca0fec026898b0762044c086857107d6146c2c585750b02077c03c88a6809b059402683af0a8211dc31d855f008201840798111021618bc0f088a700f218ac24685b28c7710dc21683fb0d8d18be2f1818f0be105962a081648b67042c08b862e8adf26c41aa416582ca08d42b7843b0b660fae424880907ae06941f588330c0f08340ce45b38a3610ec2d3451b8322014c440851b07ae0674106866282cb11dc29181648adf08d421d857103da066c2b785b1906621240d288088ae328042d8456f825e066c28d80530b1604c4206888b0ac3069446f451b910221540d2886e82cb10dc23b81f306f610ec071810b0426146c0df896f02ca157e2af817d031e193a2afc65502f21a922adc1070919150602683ad0d89148e088843a836f0694409404d809a06dc291895c8a5b076c35845239296069c46141b783822574461887f108e014c0db837b00ca10ec13d80f3022a042c08b82130a3623b40988655091a197228dc43306c206cc10441b78b1604c40d288ed03662502026c04d036e197c09bc137027220ea0dbc04d036d10ee21d850581da0182281c06900860e7a168c98105a1123622989c305a111e623c8018836f140c32f404d809a10b40db848d076304544c541b7886e10b41fd852d076611dc2c5817f0c9e0e7411c858b053221ec0298842816f1b4c1eb86d0809b0ec411a804d025a1484291404d809a0ec411a83b3086610b421b815912f614b4330851b07d6106c108820d033a02dc28289d507b203b432d81bf05c607e205bc623073a10cc21c842d086e04bc0db81eb02c6178c05b8079064a0a6445a452d83220dcc2d8451b8cc2162c1eb888300a6212a026c3b1046a07040f681f1025e148432885e3010e148c1ce897b0a3619642c583eb0682084410686230ca601e40264523873e193c0bf858b0086018228dc1590a361412290c1391035146e1ed82e10cb514164788883109604cc0298272876307041d883b308ee14140be818f0c9e010403080f3022e08bc4e1865c8a0b1954281c1391096202c40d81a5036620d2280c1910b0110ee21d837b00c20954020839e89d70f841fa44d9830e060c33f44af84fe1b2a23bc4770b4a063c2c5448d8d62063c32b44778322064c32a4475803210d623b8244885325541aa440d91de04c442443eb8cc606442d943e98a8a14ca0b2c04102c90f7634e81890d010e961ed83d90db50dee07080eb00c109ce005824d04e600621b4c50504890d9e085806086c7063435c436182c204b21afc18b13bd0d4608189cc868f110450e4345888a157a19cc10313b90cc619d835085f30884296414582aa051217bc4631315049e09a812685df0e64516410f821e26ea168c45309b10b2e1a286ee85471a0c13f868a828b008c1bf8144853f0bfc13641af87c206ba074c0e901c6034212ac349008603c2123c0ff012d08fe07c810301fe15c20ccc19900fe01e430341998bba01f431d40ab88a6148a04ec189138d024e21684330835024622f8a2e810308340cc407788962822013c44b02022794507401f87820a6200ec19100bd004e27d8540800f009c00383310025001e009823b0596091c26e846d1332001c00e809d0f2900761a38349047d004e1a3834909d5001e1b582cb004e0dac257850305ee0da41af834306720d14162824309b6139427084f5091a11ec28d8a3d05de001c03882a301020a9405c80a7003a0dc41ee840b062e0cd4206400786d612bc51e82ef0a060b1412184db09ea0d7c03b82a501260dac28184af058a01dc00382f701220ce41b4835f0486136c27a8a3d05de0a8c1688501094613f426e846d06ce0d841b180ab05f211a4214801307d209541d4837a800f090c26d836b06c20d8c0038469003e0a7a00ec01d003603dc0048007074a0b42198c2c5095d0bde1a3834904b21d0a17ac4df0a520e1a177c347069209643e142cb868e0d2412c874e853f))) (q (ReplayFast.packedGroup 6 0x1a4c0f383df08a6041c19d821b04fa0ecc1d3806704661344266849109fa12a41238a13141e0f3c1788071001a13a2349c1e708a6041c4f98a0b076627b204bc453020a025c2b7849100b227aa1dcc39105020ee233fc1030cfd1a060818015031a19fe4df805e8cfb064c312467b81120f7c226823309a2124427e8545048e283c15e83f08cdb117c1d8466b933a1892283c44f0a0d12e612b898885f30dcc224803b130e12e417c462188920a0c28385110a26151428f83ed0a77109c1dd4507820a0a0c1aa44c983ce25aa04fc2c311ca141c191408b8116027a15dc2bb12ad12ee32f8921126e0b1444f42318502285a100c4510a76135c116416f820e188206bc08b03f5034e0b7814308a20e4c069815d01ae036c11840d38976265426484cd0402034c4e0439d801a0eb409c839c884305cc21045b7889616da183c403060d06be0ea81ae8c5f18bc1ee461f83c6079430f463b8c7619b433587048cdb07940f4860486b7045c1ad425384a60912335c1e30c35199635e86c304fa1b122cbc3210a0f141c26f42bb92b60aec46245478b2e151c499465f8cbe229415f88948cbf0b0c160892685d7113c1754659904a245c09a88ce839b17a433b81cd0cdd194e33b80ab0d1505d608081748c47188c4e0447788ee1952311c9b30c45193e38d871904fa1c3a31dc5e90d1e079c33b4273826a09ca00bc00d002d18c63188805100e0ae440646318c620b1415d88448c63210415e883c8b2f24cc15e82c5123d0fce1b983f2885310a42cb462f889e28c22d9c3110e2d165e2d9859687e711341f982328c57050c4f0462991720ae4456462588a208ca311c4510771151e2a3889c8c43270c4b5452f889e14ba175c2eb069d0fa61f483b48c13041c22989c48bf7147c1da45e188a20ed2166c3df059910a62d980ff01f2178203bc44b085201da2f3c32908350fce50f83f28b6f11342db444787ae110408181db088e177650f8a088aff04142bf45db864a106a2ecc2830e050386070835a8b7b262c07181bc8b6f1104385437982020de22d9c10701f604042ee450581c614122d0c0e30b65165e30480f50c790a8e151859289b31364346431f81c227ba03dc07b063e1114287454182e6061433343f781120f7c0f083f6875f021c1f083ae8a0307e44c54189831215020acc1590a0113ae275818503161682255c597095508be082827f06a9031603c80f5018a08ba2dac07b01fe0c7c22380c589a21354248849f018916ce07680688b47168c3534581814a2682287c0f5133614442878491093603160628096897f075425f441f88820f541f8426983b203fc13443f780fa0f642c0426980f209a204cc1010afe026428843f387ee107c1f945a987be0fd22b8c5710db1104e1ea84128b0703ec2c1434d88960f5c1a645a38cae05dc2d3434d869a144428785450a3a0fc421189a482f705ec2d3459f87b21cc22cec07d0d09164616b82588afb076c0f085f0809b013414b857c868f0a4c1e1434582020d1c1ea8423068916362df816f0b6d16260c381710db9160651283f08aff112c1aa417b84fe1af20bac9b1069d05b60bd857f02ea06040b685b482eb16940ba85a28aff05ec2c5858d02de16420bdc17b030606340bb86a482f705ec0c381710cc915f6026857d0cae169c026839b02ee1a9a2bec39b0afa060c0b685b68afb0e6c2c981710ccd0a8e1a582a28aef145c34d45418a8218a2275c69f0306176a04cc0870922151404c813909d5128613f871286a712841a945038506140a2afc1ed07f5150631881830b11145e2eb81830da9140e13e85a882b315c40c281588a031a740c185d889b305b437244c382160952260c975013106be04381ae88ef156c32e41ab88a606aa21dc99d048d0f7622783548793040430241b18362123a183c325060d032e06585030abe1ae40ba86a8873b11e425b437988960d8e04c83c907e10d8605c82188363130c0d842d18caa07642f141ab85a20d4a065c5030abe197a064c0c901a6032a0d4c1f305d207d2062c0d9018906260c481850a0106262bf818b0c4505960d584770cbe0d8c2d7415186f227c412140f382a2062c310404d82ca03cc026415182a207840e4857682a316f40e3857c81e7054407941598b3e062c34e4151885a0ec426c839d1316044c11c843707f605640a88361053210dc21683b11316044c1fd8159026e13641ce80e5047216cc12e858113aa083416b85410bb20f5c2ed415982b206240c185ed03c21a720c4c59d0bb207a42bd4159831606142cf81e10ae505460d4887302a223f209bc87502ae2532079c1ab0876045c085811101c603cc2818159009218bc13d842d086e0fec1ee81890c5604dc1b0851702ae1fec42d887110ba09ca09bc1370353055c0a98860831306240c284490c4a179c33e83550a2213042628545035206ec2fd866d07c228341fa8121075a145a0d4c19500f207840d4462f80ca06aa310c62103c207242ff46218dea071c3104597831606142cb45b392c625241d689468b2b16542d9462b8c5606040f4860a8c5717b40f3867e826f252c09b868c8a47148c41c81331029148e09c813111c1145e4a5883b0a4209cc47143dd87ba06040c2870c89b3148c0c58173030a16320d5c4d90a2e06aa2eac71b070a1c7a2dcc3850e0d140e281818902e6) (q (ReplayFast.packedGroup 6 0x1e4217416b831625ec1e1825d025e090416d804d132e05aa120c12f009a05ac0728241026f13ac0ac80f303f20f5c09b424188b6140205ac337066a0b1c05a418b831606060c0824083170a5c2ca40c780f20c74265818b0d32031c33844cb8b1e1664063c1c7018d11e62b9818b0bd910f62cd818b0d350b0616082b288730acc16288e8882709fc37c42598c620164029869482e309744fe825882a723fc0a9894c82af104c0b88157087225720b8c88102e21ffa21cc8f102e2212a217c84f02ae22a2209c8f102ae217a139c85302ae22fa0b9c13906d105c6139817302e10e7e2c4858c85130a24122437785a60962139c171031609ca120c5af0b2505c6005836d02720e7c1bb817108f108f611e824112510d260ce83bd055d0d0e246898109910ace1a182b3117a0afc45542b385660ad445843438c522302022c04505dd058e11181b9000103c61f1855e80030004305409b8002026a077c00102c5039e000843c80e30004078401f8882104a003c1e700e1000600f80070001007e00f824b04b9007e21c80ef085e0d0c073834900c2007a18bc055054905f60be8622862328ec30a430f861e1cb439283170c8d0c3e188864d061e1912188c311063a1c9a1adc35b063616ca1adc645061a1902192c32506b508060f2837304010bee2ac84cb0aaa13f417d447d82ba10944ec40d781ae06fa1a8c47d0f090176082805c830f00b40c383508bcf0f0421b842d07f510ee03e81d9011210ec11544d386e6134a04fc0c1013d0266225809884ef100c2f3421b820e09da0bbc1770435022e0f5808a8cfb040c33e405780ae1dca372c0570f2d1b7e02b87ae8db3015c3ee46d380ae1d7a368c0570fc11b2e02b87d2875f015c3ed435381f60d4a0eac1c9075d02660ea8098818b0764062449d81f21272354c88904b10d5622283548cff0dcc1dd43f181fa005422783f08bc300f433f4201840217822aec0ff03c61572102c10304091a060f186808cd7110c1c28410812b03f400a8094802716a40098a1285eb0d7417a43c7851a0e6422e83c68b8304d4443430981f603e407b85c086070c241818403066d08fe11f822a8abb11444da424781fe19ac123416f88a605ba1f8c03d04fe157411741bd87c606f20afc3d903b6057a17dc29d059e036417d41cf87c2073c1f8422583ca089234ac87710f20ae443e456f820215ba1afc10506bd08161c88204886b061c01689e887130e244b68244803710d400d401d81fa005400e448b889200f4140839103220dcc24540a7889e029c03c86948d4b07844fd46a388920dcc00146a1872214ba02fc10500be1a7e24385130a0d09d61cc827484f3011413c4181830606042df469d8226118c0f5898a85e304544c6428985e20a2234ac0fb06220d4a0bcc6a70cae05e43624693863a03ec4e44571810e0754505415982b215c22d7c657030e19da257c5af095e1b52305c207046e10f22ffc5ff038e070c305459d8b3a17a22ffc5ff03b21bb233dc04304d517761b683688b87115c1e3459f8cae1ac40c685a6898302242608a128a7701040b544f588ae26aa279c04d078113c617f82ac88ff11fc46844ef84ae0a3c12844ed927a21b40aa88fa8117044c04544e9810e289c0d7415b82b60512273c2bf048508160c982810c45067e102819e89a7112426884d30a8a147c29d83f48947087c04384a28953185c1f9ca3f0c1d08c601e823082ff05fc1c983bf889e141c1418a3086bf113c283828306bd0ed607b89d2874f0e9c1ed859e85fb03fc33d403585fa00d20ddc3e3037508960c783f2832f065c11282290295065e3dc87910f120ed40a9822704521a8411286a31432065c3d243b58252056c3c4438b86fe0e2a1cec6410e3e0c7438c4321823a008c234430780a60e72152c9f904890a861e582a4850f118c1e04285882210941da42778a0e260433e4263864a0c1205ac0b5139d038622c832501c20c1a128c04304ed02a61df814680af0c843ac83210f7602a419d834100ae0a1c27684e704a21eb427a8263053e1ec415082bd0ed5015e190805684c70c843da832101521ecc3dd834106760eac14284f30a12098c161876a864302a419084a904c2091426d84dd08d613bc12784f10fda1f9c3e682bf05a613a2278c34106760eac14244e9867e1c5419f833b05be1c82254c32101520d0419d84a904c2091426d84dd08d6139c277824f028e0a141d587e70f9a1f6417f82d3058e0a9a254c0a906420d0419d876507560a1427784dd11ca1d520a3c341067a051a190c32101510f3e15f826286431d441e787e9057e0c8402c879c879f09843f184a90ef60b1416383ce89530bfc3ea824509b6139c12887ee879f0cf419f833b0e720b6439d4263867a0cec13142a1867a0cfc1e582a086430d0419d828705e2090a02bc0570f25098619e833f05720f2c130824284c7103c19042618b860a82128c341067a0df413040a981521ef2127c341067e093a054c24506820cec26e84ef050a02a43f94147804a098a054c3b30f4500360068250805313dc0148147015211a20d5c1070355000e07e80150005081e103814e874f1c7c1eb871c872f118c1cd8293078d0bc627884de82bf040c22685dd046500fe01f815e84370e5c091850a80e3114c083823309a215141ef83f509aa14541aa867b0112) (ReplayFast.packedGroup 6 0x26ac0a58211038204b4079807108f2060409a86070bad01c62d385f30cae00542e0402785c20b8c16b828d052609ec23189ab09e601c414d82c7062a009c05a820b04d60d241de830f0b5902d60a5819d08f206040b8858f026a04b42e94071859201c4105826b016901c618581f908c626ac27982230382052c10b812d069a0b040da804700e10b060c585d70b7611e40b88135058116ee2d380150b75178609a893a869b185c30e834d0c35009e2f48687004e1a3a2ecc84d10da069443145d791ba22142e9c1a511991716413805510cd170636186bd0b4e14ec36345ad8b5a24da0f0c6310b8207822dec7f9026a21622ddc65d0cc20d34331439d868a0e7438045b987ae25922dac05310a10c3618686fa8b5b227c0d289088a070e4437344af895e140c2d682810d9116ce2f8816f0be916be2ec85be8b570cac1564583820a160a08ec03b02390ede1b983b68b3f04d44424237846e119a239c1330272207213cc26d04f10fa623981268317200c41181a5106103ce079818a83eb0b8c0fd40d781ae07d21dbc44907d2054a01ac05500690c36380830d0dfd0be620182a685770dcc1db42b989d61b842e386f10e3a1c6c17c868483c30aec4a888bb057222ba09bc13705d20782296c6b102de1b0a1cfc00b003507860f081370a5a0e7a2cdc5cb005a191a296ca15139618320f0c407026d057e36385a70d821ac40af86be839314b436341c5838a072209bc13703c11666313802d0b25163e03d858e83c30e7c31d8463073e28542de81e08b2b213402a889a8b1f228c447815510990e7e1cf858f00f6195a2c7c39f0742244446785dd122d16362d2816f0b5916261bf85d2880b1014109453b88961cca0bdc17b0d850da632a86090cb90bd612282f506d1078629d81e08afb01744f3803b0cd10fd61fa861f0c2207a438445778d8a122c35e41c98cc2072432841c583be071435645758b721c0a245c01501fa122a2acc0ff0c4907860f085ef039217920f0c1e10ae914be1c9852e8a87150c0ee81df0bed0b462ac82d08a37146c346453b83ba077c2bb439d873a185a067c27d0d41033603f807d0bbd01c606780cd00e10ade15b8916809b0a5c065804d0a750d6e1d588a2856f0eac48c42b386b60acc16182b6804f009c345457b914224ec0d2890a8aef0714300457583ba071c33945739126246c0d289008abf099447a455983ba075c2f8454f88a217822a1c66103c2178a2a0c45507f514fe172863a8a4707740eb860489431284291453d89760bfc2a343f7889203f41fb44a18b8a12842e6417980f605e2276c07b09d9145e28b85aa8a4b15e430c82830c2d148e2e5871105021ca228bc6cd05061b3a280c6c70be61ac41a186c289db169c32b81910d8905a60758168839b246c44982c51221072e0e581cc89d71c642e382830e3513a6346859305061a2a26cc6490c7e09f432344cb8c920dcc32544ab8a8e11fe38e868506e61c6a189c07b0b3d08060c7820085f70c4c17d447980f614f20e7c44d039d10f603d89a8864b1164192421f889623aa000c2230001047610f84e88053047401442d588920b5221dc15508fd0a8e151868a887319dc0ec85e8885f195c36185a70d621af413f818d831a05ba20bc7050e0e0f5437d44098e321c3c13f85c6880f118c2a742c18d1e0f5c34841cb92f2072a0edc2c103b6075c34742c18cee077c38242b7856e0b044a943f58d2e19e40f385ea839718140e585fc873f148c32c439d8e5a191c2da871886b723a421c894f05650d161a5839d06320c6c32643378afa17dc0ec86ba866b26ac0964327873604aa18ac6c70d8617cc01386c085fb078c0b742d381fe10ea139c52506e9096637d86090e3109061ad87250e320c54323420983ce0bf20c5c5e90d1e1a2c4fd8686831324c444d81a5120d061634586090ced060e47b886702aa24920c0c07b0a7d05c603d84ec82d701ec0acc8f51232055443241578e3202ac37d415388920fd2077c407041101ee03d815301de0134143839e82a70a5c077413788ba179a077c07b09b201ec2a040ed8216034203dc16b00f602661cd828680f701340ab816b01320844106845b00f622244de816702d2062407580e501da262c0f581b9026e03bc03c8417080609cc0a9829905be12ac15682b282a705c411a811906b615da04cc16b02ae022c0b5815701e205ac03d804d137a13ac09b815903c20f5c04c823702a5026603d804d137a13ac0b480e501d6055c0b38159026e05ac4448229131606e407381810132082c0688409064e0a620c0c1e100f6097435482d305ae0b64255857504b20d142eb417185ae05c20b5c07b02d626e40c0416b80f6059402689bc82af01ec026812f02cd04de23c8183030a15ea079c5e900f2189a03dc18b00f6022c0c5807b01220134143897b02b2031c27583d7025e055a03dc18b009a0a1c0c5807b01e603c622f80f081e7062c4bd8159018e03cc04cc4eb031204dc0c18185013215ea09bc18909d611e404cc3d700f2150a03dc18b12f605ac13d809908be26ac06384eb00f603ce105814e818f08340a7407b8312031c0c181850af616ec0e882e105ca12ac03d8516818f11e4172843d03120b6c0634099809a0a1c0ac81f9047204dc0798183030a145c2dd80990af504de108813681e711e40fc818901e6)))) (q (q (ReplayFast.packedGroup 6 0x8441e0812f0012053c0b380ca806b03b4108803502ca057c2794035841e03b410880ad017202d40fa814f006a1adc2d28655001204b427a888905d21ae435983f10be100d60a785d90392162c1b4818b006a17120e4c1d7001204b427a888905d212bc2c6816f0b6609ac36480150a9d02d605a82b10a8e16ac25d40b5842203b405681c90cb6002409684f5016907d6107819c8393084410781c903ea06742b9420385a20ba40e441f985060aea0a3c1330be61b0c35881d902dd03b60a3837b01d9051e032827b042202b4195832f041e04cc12c8547028e0a9c16d82f8828f005c2a3819d054e15cc16d863a80af04cc280400d801a1d643aa800d03f20b14111825b0eb6080c3b0400d801a07e436880570db2103c10286de80af00340fc8057044e0ebc16384f1028d015e0068056844f098436f40a985b21c52006c00d04b61eec3d487b50e9a0c1c3c9400d801a096c11381f901521f3410182c50efd02a6054824509b613842358509049e1efc11483cf0f8908a619e833b05fe0d5c392400d84b61f243a8824512e60032113c1f904c2091426d846b044e096c3e04227849e1f8a111c1330dc9051e36986cb0dbe0b140a34205867a0cec27382bf0b2d051e12f81468407090c4b9824e801b0d0419f800c83f304cc3d141f7851a276a0dbc07b136d063e213815280e31a1403881b703c20a5c0c780170e320bf430841e1852a01920c7c07b0d9e063c32d41c3819a19020dbc6e112f61bea0cbc07b070a0baa0c9c5f30d8e15dc2d3404d809a130a0bcc04d04a9039e02680e682b71614325863f0a76191a0a8c1930506182205ac5170169052e30280150ced031e063847881eb040407a864681f30b9c23340f781ee03e430280170b7d04e61708640826704cc09c846309e504e614b8312826b01041b3413389da04cc03d86c50cae063c4bd86b0826705e414b807b0b4504c606683a702d9033605c8079019a1842094c55b00e309ec0324053897e1ba2018c08908a609a2004c00900f604d40a5803100a604cc03883ad0b12203c400820512de06da029c009006220640a58129026a01c412184db09ee056c410896f0b6100c60048205001204e409881350252052c029888b00f6090c27284810062232c0a782030ac1052e09a800902a204e4098814b1115054609a800902a2052c4044151826a0024099880102970b141024135801204d409c813111cd04d6004883f0266205a094c12900121ff409987f682532174004c12910d204a43cc879d02a212d40cb8939029604d447c8479001104d6094896f0af5002600482648253052c0a8813510b204a40a884b5032e04d446d81a5119a25bc0ce82671191065e0a582c502510546418882d104e052c16285bd105e05441e68823033a07f4124896f103d0546416814b1022209c162823b06da090c26d8271103e06944b78822825320c42f088dc80db01b420840d38cee070418781c3139619ba065c0cb01a6053410782910d22195c096892511b605c423c836d0b71034e02686670cee1a3432b80cb042a19d4056814301a61a2c200872f0d1213340598995133e27842c986830a0a130a026c04d0f420134094878f034628643c64129809a04a40a8836d032e089c111874b001604d44b281f7003505463cd804d825204841148223009904761ae8374804f009c14c4019848a139423d84db12ce0db409a800b049a049c0a88a11023a00620a2c2e1066502fe224867e80db10740fc400980460c5c11d837f017e02ec29b8389048a0a9422184db009613dc0a28393077614e406f806d00120c820bdc665052e05ea0cfc0ff05a9026e22c809a820f041c1a58429002e160a04dc4030bb5011e34e8287064e0ef420382dd0732118c4d58223052e13cc023809b033e0b8c15581e10de21b8409185d6877b0b7423182e309e60aac2a3868483e7005c0f9416d901a231c45288c502da22c219bc05508e90cb64818895034a249a17cc01703f50abe16b82ae85a7061403d833708ed033e08080ce85970b64323422b85060b9432341739286243c4a28837127e05b61d6807b02e60d741c4404d809a05b2102c4730819057e22d845702c902b64c28293077a0b7c16c80ad08b20cb417c841a815b261414a82e505b20b7c173832d0596083c108815f0c7601ec16983f7020608ac26682b3098e1c5c38d86f70e1e02b4118815504090fde1fb870285a7171c2e4857905a616fa1fbc7050c0a1bec1fb86fc82bf1ac42d386c50326057a1e4c6110e361c3c38e85c709161a121dec28b13090e2e48c88650abe24421a6c7850a560e2a013c297004d013e06e804e869300540ee431583c6063216ac18f03c608ca13ec44f04fa269c16a430f8a4610e20eec1dd14150c0e181870101fe185a181c10707910b0608a806284d709ac36a42918a36195a038c52100e109ae2ad86b8822f045c021829100d1055e1ab84ba8223194c0f08156802f0ba403282e302220b7414b804906ce010412d82ab02f212ac00b41f988460fba0dac95502a5052e450859f1005005e0478923105a005c495411185d20b9c14b811100c201041bd82e305ba0aac33d830306660904159817908fe24d2079c405083502d636686090d6901c649c8847026223b2013c3c3004e0b840fa402788c6009c10684f305c20b8c16b828d0526) (q (ReplayFast.packedGroup 6 0x13f4033861b04ba092c166829b0591033616b8612818f17a406680c703da025a063c5f30092186430d8373018d033611c82110006116c02486190266083430185f3076215e429283b5021228142fc4067806a019c301820d0c0a0b9430b80030be60b8421e861080cf0b9401a8617000603ec05280490c32113c09982e10c220c6c066858106a6126c13d85250952133c021872f12fe1812024c04908c617a419a80088093012403382e10c75019e1a386170c0a04cc3088067135a1872033c3470c22185c3028133006a26a400140498c0a0d1c30b8453052e15e4099896b09aa14540b7822f04f6183c1cc85c3068e185c302813300ce0a5c2bc861d0632184417082d70c36111c309401d80920e84292801d06e617a20a1c13308c6061209cc1330d8e1b0435f86b1041217ca095c215006a084a091c07b0c5501164ca84c7008904460998824816f0e9405b4109925e247441481110212062412184db12ce066c0d981ad024e2352088c89b123a0b1449841099226226c0d3893081ff0fa412140f583320282076c107061218f2071c6050c3215e4118860e81af115413b40d3825a0022057c3f9046d00460088320814304cc4494097825e0022046c9ab0256002203ac00901e204ba02dc2c512450116052814308f900ae1ea801d85ca186a003c2df0c21000e31680e30bbe00740038643011a0a5c2c28627002a025c07e8993091e13ec507829b0922144424984870982092c04483df07ce158c2b281330142191c0ad833105de0114185803701d618cc02d82210056034c2258379056a01d400182f307960a841b8864509f211bc18280af06ca19341ca80d6814304cc00e8097011a0a5c2c280e30bbe03f400386430c4e00544c9849109a21d9c31c848f09f6283c14d84950a9202241ef83970c660b7c110803b0c82034c20f829d01421934131864481c70234071863905ce191c099809702de03a613d83c281c7011c046c01d07ce189c2658649012e001c32183df02a6152428a80e30b0a1a8c283808d0bbd038e3248097003a001c32183df07ce189c26581530a96135c07186390a9213fc28a80170bbe283c0748647091a09ec16084d881d300743138097000e190c1ef813305be0a543208991053a18cc3228393064a0edc32683850c59038e04b81330cfa15640718584812f00740ef8626811b0b9c3234007803a04cc003858505b2191c074863905ba177c0f383430436019c13d827f0c9218fc12b8275011a025c31b408d84ae0e641f2808d05ae09041ce830108ae039a04bc0070b0a0b6432380e90c72007409982dd0bbe132426885450922079c0338571010e073c04b82c305ae1902074c0e908c60b6432380070b0a00741f381330c4e03b42ef801502b60e641468257097209d431980f50c6e0f9404680e7060209b207ac1e907c215c40438123036103b602380e981d20b742ef40e98c920b6432380070b0a007400c8626800f0a5c0748007085a13bc16c84d8800f03a414b82d909b213bc219827b003a005c2ef864701ea192422480ed06620c2c16086390836001a076c0170bbe0074099851909ae1324160863881d3007414b8649002e177c1f3813301d20b64323848d0a2215143138111017d03a600b85df003a14e428a848d059500760748585003a038e00b85de803b038c324801d0c72053c325401d81d2161407180ff0696045400e827b00c6136200ec0e30c9203fc00e864b03da18dc04381c1089e15bc03e813881d300740e080ff01c61924227864b0506086c0748638803b056432580e30c9204240ac864b01da03fc07186490696051c2ef80f507ba144c24385110922189c00a801d01ba07720acc1470c72192c2ef80e30c92053e17082db0c82190c04481d9026601f4123414785d2192a071c14701c618fc072c39903ed038e0a380e30c4e0a5c2c28015008e177a071c64b028e053c14b858501fe09fc08281330a9a120c4ca862702b218dc17b813301c603940de81bb024200fc319896f12bd056609982f70226177c0e88824829f051c07f82970b0a192c0f881ed0bbe18dc3138015029e0a5c2c2810502660e6c1cc86330c7e05dc13f89d10a99053e14b8585028e192c31381f10bbe00540f68637010e070407f8a0b0926121c0828133029e15341e3863e829f051c13d89da828f051c31f83c70c95051e14b858501fe09fc31c81330c1103fe32382e50c95001e07f813303ce189426a85150c8e266c003834505ae190a088c64b03d20e84265818e80db110c088854500da0fbc2ab84270bf5044622185330aaa0a12084c22b01db19b42c240e9838207c40f685df0c6e189c00a83ea80b30fec1f1812a809f165402c85b480330644141844b002a07a402789f2801b003400c40df801a128a06bc00d0439034e00684968197003406f40b5801a11c2049c17b028d00d601a820f0422024c215842d08aa106403d814f033a163c0b881a702b207ec06b8109025a05a40684093806a01ec10780ed042202b40a7819d0b1e05c40c0809306160cac19782ad0a8e171c38c86fb034e176402a80aa8127083c0ce814f016a00d403d80ed015a03a40498431078206fc096888909420a640c440b5816a00d40768211015a024c185832b065e04bc00480cb04f613a41e282a28197002421b807b055a034c08840b5841e) (ReplayFast.packedGroup 6 0x154c122404d83c62232023c3d50151011603d890d10c60554479404180f6060a01bc2e3016d001604180850009005e0328041008a005c01b82f900c2001a020c045008e04cc020803704f61154029804d0155014e0208455006e014c026c30b0099014e0208035008e005c0038297052a1ca422880c50005013601a80f2808f00dc14a8701002e001c0208035009a010422a8037008e0c2c079404780a6113c023804d07c6010401b801700d6035c0cc854100060704287406b809a0a540a2804108aa00dc0794053852e00dc381404d806e0a5c381810104f604cc01b8295002e0a3c38286f904fa0b4a023c03704f6011c0298704808f00dc0f98047006e005c0e58041006e005c02640478082035c030803704f6005c14b8035038e011c2ff80a70dd50186020803500da0282026c03501e901060998041008b00dc00b830e808300dc02282150162005c14a8037060609ec14b850506ce0134020806b01260104030830b018d01ae380872900d60272030c017052a00dc181827b052e06ac2ba870301660baa022c219006f045403080370a0a0dec0bc897b0186025c14a827b002e04cc003868f0d16195c0678667091a0834108850d0cea011400140cf802e001c09982970d1a1a2c14880cf0d05030e004897b0259025e08a898d012e19b417082db038204544c6829504f6005c09980070d16004c2ce86f30cbe05d2059c3930db902a61ef8a2a813b0274281862280e3001c036c079000501a62b98067834e068c448404783b2071c31a404385be004a01fc5470025007e060801e80630db44b2402b8566004a00cc2810a99004e021801305ca00ac00986850266006437d8031007e0a5c033403f8e32001c2e3831509d60f1c20440198056006438f8031806a04cc06c40198d0a004c01885c708be1c640158133088a01b400c8109051a1ccc387402b80261a140218007002a171c01586fb00630bc404b402b8d0a00243428043000e00542e382970e3600ac266899500e2004c17287190266048401f870f051e168418f82db009a1c54018800280870ba4009c68500260a5c2e3813300860424149871900d2005400380470df6030c0c640698e3a04cc08482930e32112c146870f052e1ccc2e3404381d2004a00cc27b052e0f1420440138e3a1a14009827b00321c64275864f002e010c003806903d2045409486fa80330b9c009827b0e361c743428007003201941e44019822e171c35180a880270064009813302120a5414583c880330b9c009c71b08fe1a1438c8019002e171c00986fb0186086a009c13302121a1438d847f0032005c14c80130226262c0f582b9025e27fa009c68501d61c6c23f801301aa006400b80e300da116c38f40198e321c7409980070032040431780b30b8d035600980eb08fe1c6c342813308ca1bec07180070aba0e4406d870e802703ac23f871b085a10fc38e86850026119437d80e307ea035426885450b5202a2009c27b09d6193c00b8251000e092c12b81e900261c52075c4610e32118c37d80c301d2156a071c6fb01861c742268133002e171c081823309aa1454071871f08b21c64275857e81c7102c07c40db85160422036c40b00da171c34281330122001c00a806780ce20ba06cc1c3100501b623f871d0266102c38d80d9047207041d3806700d9036623f85c70e361c6438e840b02660e9c31040d5805603461738006819b1c8c2e482830e410326099818a818f042c07580d081871a140f2871c81670e4c038409d872605f2033c5d50d7d018e28589f502b9016e426886d058a219a024c93b00b62282015c451033d007e0aa834c803b00b42e683850ba1001e099801d000e185c0158605003e281c4ac401f800e0124031810b003e04cc0158605000e182430b40638af21864015860502a2185a015c5f3000e185c00e861d0092186401585790a6a000c1c280630c060ffc20a830b062202cc08680d080c717cc0038617003a18740248619005615e429a820b000500ae0158003026a018c0158003003a187402486190be6019c2fc4063822a007a015c115003a187402486190be6001c30b801f01f60c741c28197084a1a4a00fc0070c2e012413d806307e5001e172801f0006007400382b10261007e00382e50056027400f86050bd2012430c82010c3500ae015801f0c0a17a40248619003a1874221842707220e4c30785f905160b644c482e50c26092c30d863b044a282406a87870a91027600e861d009218641c285f280570074015861c803f007430e82df0c220f6c00f828b0c1e00742f981e10af2012430c861d08860e1409983b9013a14c2033c42100cd007e23282df0c22007430e82e502320b64087861b0616184c30a83df07fa0bec00f409d803a187402486190a3a19ac1ff80678416180a00ec5f3009218640638605019a02b4001809d09aa127c00e8295064a0b7c30a849d0c2100762f980c70c0a012430c80cd015a000c04e84d5093e13442a284fd01ee019c30d8451026615e401680e305160b6416f86130c220f7c06d801d07da030c21a80c901b20af416740c385860ad406180d9059d036e016849f030e126443e80db0586030a066c0670c3600d400186170be6031c30280490c32027426a8515043e184409989590c120c2c066827b0be6031c30280490c3200d4001809d09a2))) (q (ReplayFast.packedGroup 6 0x151c06b805b053e001c03d801112de01f444a8899112208ec122837d004a047c1e684e509c61294240836b005e225c12d804e804701ec005401f92de05aa001c003006a01c2001c40b000601ec010800b0b1e25bc2bd88951122091408f83cd09ba137c2368529003e004c1c383d90239007e03d889500420e04063805306d6096c44b4019803e0064016800903660cb200fc9230033042400f802d004e008c00c402d821200841d58018804f20b4434833711b1007e004801f004706cc084896100420eac06381a51275007e084825d001206cc06485d900460154144826f0b220ddc2a380b6803b0f5c1394019804e1a3200bc0270d890046013801c801b009c061400587560082001c02705be005c035827b0266003417080110006096c1718279047a009c36286c30d4e01842b480048007009c16f801700d609ec099800d00220b24185825b05c609e401a80030032001c10680790292163a00bc02702660b7c01a810900060b5c170801705c6024c00380790d4a031c3944011855e0036099800d04ee116c4b7802c801b0ca4006892100160bb420582b1065a00840ce81fd003e219a006c2b1065209dc22d812b001603bc0cd81ad007200840fe8035013601b4176840b048600cc27085090646002c01081950022213443481b3017a1fe400688588073227c0d38915036624d441588d701fe248200fc033112a007c47b40338492027c447402d85c20b8c00581fb00d1008e00d81570085006e01380210016042416f80130a8e01241ec83db07560b6417282a90e7e14f407040118aa2069c44a884d0492223a005c00b11f605b4010837f124e21b40b88011004614dc0fe8033081602e410b4011924e21b4124807f0875002e0b6896f02e60684037891b02820044493893b02da08ec0108831005a237408d800b048a177401884750036136c1d183a901fa01f44b3846901fe093401c81d5097a0572016c027106200840088927127604bc096868d037205841d5824502c6042410384e501ce11ec01f8a2304b624b2008c027124e05b4004802d02e60684037886d123620c4008814d025e05840dc8163040e039c01e803f03fe12ec1ac8419015d00fe04783f903f500f60b680b90182086420c85ac802321b412284db047605c447d801104a500b6004893b0366246c09d8830804324e401e802d105e00fc48681b311b60024010886a807b00b401e81b3121a00fe45181a5127900f6492882f11b6002423a402d914624640d3893c80430db4025805100aa002c08d879f124a08ec4b282450bba006c22484db12ce049c0928087140614cc29c84c5019606bc0398020804f0f0c149803d08ba00b41e0839913560f0c0e08027002600fc32b80a701e2023201fc14d01ad00f6099802d03820f0c13d803f007a05bc007809901a500f601f83470e56033c04183c304f600b40e08711007a034c04c84f5001e16dc39681030d02001c16e82e30e42011c009403f878604cc32b803f05261a2a01fc68f010a0f0c13d802d03820d2c0b7857f0286003c2868513135603944ca84870cce035434181230162082c33a402d805a04dc04c812c805b0d1c09b83c304f600fc216839b009a016401682d2809b04cc01d403f868e04cc1e1827b078211740a1802d00770b7417182ab007d00b60078133000e18ec026816f010500a605480150b65006631d800f00ae025c0db84d509121b0c04186e301560ce2007c00f01a2003c01480ad0032000a014c05f005a1bf404480650cee005407e800f0e0e00ec38283df088201741b1401980ca00a437c803d005a1bf40448677002a04cc3a4805f0032018c3fc401980ca19dc00a813300521be407e800f00320d1c381406381fa12142418491016a02ec04a405f811e14fc007402980ca19dc01686fd001e033c38186a30051017616f841680770b94007402d85b2003a014c2e50e09003e0168705001e00a406786f900ee004a007c2e3001d00b6174800e8053003c174870505c6004c38180650e0202cc099867706e618840168416801f027400380650e02041409980b3001e1be42a684870a26123438280650e0202cc08283dd06aa0d3c3818707061625dc17084030619003e38080650cee001c067870301660274082813307ba017c28880dd09220d22002c007072600ec110810507ba017c1af852f02fe01742868519001e26544cf850b06fe008c002802900c60d42002c0df016a049c00284ac80c700ec05280a300c501de380844b00ca04cc3998077013900b6032857f0a26147c33b840b0ad615b4099870306e602fc0628621071a0e3c1e884a50a4e138c01a8003005a0914433407787ce019417381db07b21c0408282dd0dfa01dc059c413019e02ca06dc36f00a503661df83dd084e06d206bc0410b1e0b140b8408d88ba023206ac1330af903160c881f8813b052c032405d85061a7c02e406d813a041c03680c480bf0a0c02f40c7846a031c45040cf851a0f0a066c37302a5031e1ad810880db040c0364017802e033200ec0170039031600b80ec8187005c0c94027802e009a05bc017081102ce00b85ae8163005c2cc40ab802e166a054c0170b19029e00b842e813b005c1844097802e08fa049c0170b9d021600b85928107005c2e5406d802e161a035c0170531019600b85be80c3005c2d340538476) (q (ReplayFast.packedGroup 4 0x3c00b8451045a1344258801904f606a40b784770012134c09081b30dae04f409f81ef0009009609980010406005c15b852c801b0004172800c800b000400b80050266008409d8028803b00740e6896f0715008e488839f119d008600086568027000400982e505b20b9c16f81330272006411c401385be004c0998156801b0a2c006401f87c2074c066401b80360d5c16f809b055a0b7c015400d801a195a00dc13300350076034800a8023000400b400587660012001c0170bee17d41b9810501b1000603d8001008225bc196400180f60004450893b08f206940134001800201ec0178011048613742368021070a00b400c825b000606cc0048031096e234a001c38300f6000c005811f079a014c1b581a5112d000e1c2807b02e624141b5801c800301ec01280030012007c097812d005e06cc0dc802303f601ec00580010b1e0694022400182c20002008c07b00220082001c07b0042008c17a8381005e000c03d85670d1e002c1e980da806301ec2ee803106da046c12184db047600841c084a707a6002a017c07b007500b603d8025003f028448d81a5003e2402012c0250b1e25bc03d806702d9009603d8024804f25bc4854025834e002a011c07b00420ba417080130023008c03d801110060b144134011804601ec00180490976) (ReplayFast.packedGroup 3 0x13000201840088001000a000c0998091011e001c0f5800f0a0e14442a2800b001a04bc040800901920cb41cf85d6801700140008003012204cc20580370015003e00280110002000c00381eb03820244099865d0dae1aac1b9801f0a9612cc09f81210011001e0028001012204cc047808b038a209409780090045000e0108003000e03240d9800880070044000800f0a8600840998111056e000a007c00500ea0082003c015000d003600b86db001a198a001c0150005003600f86ae800b0014173800f026600640068004801f001400d8001040604cc1b0801c800b009400082030266)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14739 : (runProg 6 (evenMask 217) (s14739,get4 s14739 0) p14739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h82 h84 h86 h88 h90 h94 h100 h102 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u66 := (R (R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86) u90 90)
  have u114 := (R (R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86) u90 90)
  have u98 := (R u114 (R u100 (R u66 Z1754 66) 100) 114)
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u114 (R u113 (R u82 Z2571 82) 113) 114)
  have u118 := (R u114 (R u113 (R u82 Z2574 82) 113) 114)
  have u122 := (R u114 (R u113 (R u82 Z2576 82) 113) 114)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have good : Claims4 f s14739 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6732 u68 68) u74 74),(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z1471 u30 30),(R u63 Z3140 63),Z4989⟩,⟨⟨(R Z481 u2 2),(R (R (R Z7035 u70 70) u116 116) u122 122),(R Z481 u2 2),(R Z481 u2 2)⟩,Z2040,Z3380,(R Z5266 u84 84)⟩,⟨⟨(R u15 Z765 15),(R Z7489 u88 88),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2338,Z3724,(R (R Z5721 u38 38) u102 102)⟩,⟨Z1193,Z2757,(R Z4752 u86 86),(R (R Z6164 u74 74) u118 118)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z6790 u68 68) u116 116),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u63 (R u15 Z1573 15) 63),(R u63 Z3234 63),Z5054⟩,⟨⟨Z618,(R (R (R Z7092 u74 74) u88 88) u116 116),Z618,Z618⟩,Z2104,Z3458,(R Z5314 u86 86)⟩,⟨⟨Z917,(R (R Z7527 u88 88) u98 98),Z917,Z917⟩,(R Z2369 u38 38),Z3793,(R (R Z5803 u38 38) u102 102)⟩,⟨(R u26 Z1291 26),Z2859,(R Z4783 u84 84),(R (R Z6398 u88 88) u122 122)⟩⟩,⟨⟨⟨(R u79 Z334 79),(R (R (R Z6847 u68 68) u98 98) u122 122),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u49 (R u1 Z1679 1) 49),(R u63 Z3265 63),(R (R Z5158 u38 38) u102 102)⟩,⟨⟨Z689,(R (R Z7169 u74 74) u122 122),Z689,Z689⟩,Z2154,Z3566,(R (R (R Z5384 u38 38) u86 86) u102 102)⟩,⟨⟨Z1023,(R (R Z7630 u116 116) u118 118),Z1023,Z1023⟩,(R u63 (R u15 Z2421 15) 63),Z3858,(R Z5882 u74 74)⟩,⟨Z1394,(R (R (R Z2907 u88 88) u116 116) u118 118),Z4855,Z6579⟩⟩,⟨⟨⟨(R (R (R Z400 u68 68) u70 70) u88 88),(R Z6934 u70 70),(R (R (R Z400 u68 68) u70 70) u88 88),(R (R (R Z400 u68 68) u70 70) u88 88)⟩,(R Z1892 u38 38),(R u127 Z3298 127),(R (R Z5206 u84 84) u86 86)⟩,⟨⟨(R u79 Z742 79),(R Z7340 u116 116),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u108 (R u100 Z2282 100) 108),Z3637,(R (R Z5474 u38 38) u102 102)⟩,⟨Z1168,(R u49 Z2516 49),(R (R Z4085 u38 38) u102 102),(R (R Z6091 u70 70) u116 116)⟩,⟨(R u26 Z1410 26),(R u63 Z3025 63),Z4917,(R Z6647 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R (R (R Z6745 u68 68) u74 74) u116 116),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1499,(R (R Z3175 u117 117) u121 121),Z5008⟩,⟨⟨(R u15 Z519 15),(R Z7062 u74 74),(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R Z2053 u36 36) u38 38),Z3397,(R (R (R Z5280 u38 38) u84 84) u102 102)⟩,⟨⟨(R u79 Z785 79),(R Z7497 u88 88),(R u79 Z785 79),(R u79 Z785 79)⟩,Z2347,Z3746,Z5736⟩,⟨Z1197,(R (R Z2776 u38 38) u50 50),Z4765,(R Z6310 u98 98)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z6799 u68 68) u88 88),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u127 (R u79 Z1599 79) 127),(R u63 Z3247 63),(R Z5070 u84 84)⟩,⟨⟨(R u15 Z630 15),(R (R Z7116 u74 74) u118 118),(R u15 Z630 15),(R u15 Z630 15)⟩,(R (R Z2131 u73 73) u97 97),Z3467,(R Z5324 u86 86)⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u84 84),(R Z7533 u88 88),(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,Z2380,Z3813,(R (R Z5811 u38 38) u102 102)⟩,⟨(R (R u26 (R Z1309 u18 18) 26) u30 30),Z2870,(R Z4791 u86 86),(R Z6535 u98 98)⟩⟩,⟨⟨⟨Z353,(R (R (R Z6882 u68 68) u116 116) u122 122),Z353,Z353⟩,(R (R (R Z1737 u2 2) u38 38) u50 50),(R u63 Z3269 63),(R (R Z5162 u38 38) u102 102)⟩,⟨⟨(R Z696 u30 30),(R Z7293 u88 88),(R Z696 u30 30),(R Z696 u30 30)⟩,(R (R (R Z2187 u74 74) u98 98) u122 122),Z3591,(R Z5393 u86 86)⟩,⟨⟨(R (R (R Z1070 u69 69) u81 81) u86 86),(R Z7671 u118 118),(R (R (R Z1070 u69 69) u81 81) u86 86),(R (R (R Z1070 u69 69) u81 81) u86 86)⟩,(R u127 (R u79 Z2447 79) 127),Z3863,(R (R Z5973 u68 68) u88 88)⟩,⟨(R u26 Z1398 26),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R Z4870 u38 38) u102 102),(R Z6591 u116 116)⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u88 88),(R (R (R Z6956 u70 70) u88 88) u116 116),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,(R (R (R Z1918 u97 97) u102 102) u117 117),Z3317,(R Z5214 u84 84)⟩,⟨⟨(R u79 Z747 79),(R (R Z7361 u98 98) u122 122),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u108 (R u100 Z2288 100) 108),Z3647,(R (R Z5599 u38 38) u102 102)⟩,⟨(R Z1179 u88 88),(R u49 Z2596 49),(R (R (R Z4277 u38 38) u86 86) u102 102),(R (R Z6116 u74 74) u88 88)⟩,⟨Z1414,Z3082,(R (R (R Z4928 u38 38) u84 84) u102 102),(R Z6691 u116 116)⟩⟩⟩,⟨⟨⟨⟨Z147,(R (R Z6765 u68 68) u88 88),Z147,Z147⟩,(R u94 Z1542 94),(R Z3199 u30 30),(R (R Z5022 u38 38) u102 102)⟩,⟨⟨Z567,(R (R Z7082 u74 74) u88 88),Z567,Z567⟩,Z2065,Z3434,(R (R (R Z5284 u38 38) u84 84) u102 102)⟩,⟨⟨(R u79 Z789 79),(R (R Z7502 u88 88) u98 98),(R u79 Z789 79),(R u79 Z789 79)⟩,Z2352,Z3760,(R (R Z5792 u38 38) u102 102)⟩,⟨Z1201,(R u63 Z2814 63),(R Z4773 u84 84),(R (R Z6362 u88 88) u98 98)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u38 38),(R (R (R Z6805 u68 68) u88 88) u122 122),(R (R Z270 u2 2) u38 38),(R (R Z270 u2 2) u38 38)⟩,(R Z1630 u30 30),(R u127 Z3253 127),(R Z5085 u86 86)⟩,⟨⟨(R u79 Z647 79),(R (R (R Z7136 u74 74) u98 98) u122 122),(R u79 Z647 79),(R u79 Z647 79)⟩,Z2136,Z3510,(R (R (R Z5364 u38 38) u86 86) u102 102)⟩,⟨⟨Z976,(R (R Z7551 u88 88) u122 122),Z976,Z976⟩,(R Z2395 u102 102),Z3827,(R (R Z5816 u38 38) u102 102)⟩,⟨Z1366,Z2877,(R Z4797 u86 86),(R Z6547 u98 98)⟩⟩,⟨⟨⟨Z364,(R (R Z6894 u70 70) u74 74),Z364,Z364⟩,(R Z1787 u36 36),(R u63 Z3273 63),(R (R Z5195 u84 84) u86 86)⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R (R Z7310 u88 88) u98 98),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,(R Z2214 u44 44),Z3616,(R Z5401 u86 86)⟩,⟨⟨Z1079,(R (R Z7756 u98 98) u116 116),Z1079,Z1079⟩,(R Z2477 u44 44),Z3874,(R (R Z6019 u68 68) u116 116)⟩,⟨Z1402,Z2968,(R (R Z4875 u38 38) u102 102),(R Z6600 u122 122)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R Z6979 u70 70) u116 116),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1978,Z3325,(R Z5244 u84 84)⟩,⟨⟨(R u79 Z757 79),(R (R Z7397 u118 118) u122 122),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2301,Z3691,(R (R Z5618 u38 38) u102 102)⟩,⟨Z1185,Z2656,Z4733,(R Z6140 u74 74)⟩,⟨Z1439,(R Z3094 u44 44),(R Z4941 u86 86),(R (R Z6704 u116 116) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u36 36),(R (R Z6776 u68 68) u116 116),(R (R Z164 u2 2) u36 36),(R (R Z164 u2 2) u36 36)⟩,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 Z3219 94),(R (R Z5026 u38 38) u102 102)⟩,⟨⟨(R Z590 u44 44),(R (R Z7087 u74 74) u88 88),(R Z590 u44 44),(R Z590 u44 44)⟩,(R Z2080 u102 102),Z3451,(R Z5300 u84 84)⟩,⟨⟨(R u79 Z794 79),(R (R Z7510 u88 88) u118 118),(R u79 Z794 79),(R u79 Z794 79)⟩,Z2360,Z3764,(R (R Z5798 u38 38) u102 102)⟩,⟨(R (R (R Z1283 u81 81) u90 90) u121 121),(R u127 Z2840 127),(R Z4778 u84 84),(R (R Z6389 u88 88) u116 116)⟩⟩,⟨⟨⟨(R u15 Z302 15),(R (R Z6826 u68 68) u116 116),(R u15 Z302 15),(R u15 Z302 15)⟩,(R Z1657 u88 88),(R u127 Z3260 127),(R (R Z5139 u38 38) u102 102)⟩,⟨⟨Z671,(R Z7159 u74 74),Z671,Z671⟩,Z2144,Z3536,(R Z5370 u86 86)⟩,⟨⟨Z989,(R (R (R Z7564 u88 88) u116 116) u118 118),Z989,Z989⟩,Z2401,Z3831,Z5838⟩,⟨Z1376,Z2883,Z4810,(R (R Z6562 u98 98) u118 118)⟩⟩,⟨⟨⟨Z372,(R (R Z6918 u70 70) u88 88),Z372,Z372⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),(R u127 Z3293 127),(R (R Z5200 u84 84) u86 86)⟩,⟨⟨(R u15 Z731 15),(R (R Z7317 u88 88) u116 116),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u108 (R u100 Z2273 100) 108),Z3620,(R Z5415 u86 86)⟩,⟨⟨Z1129,(R Z7839 u122 122),Z1129,Z1129⟩,(R u108 Z2492 108),Z3878,(R (R Z6063 u70 70) u98 98)⟩,⟨(R u26 Z1406 26),(R u26 Z2981 26),Z4901,(R Z6623 u118 118)⟩⟩,⟨⟨⟨(R u26 Z471 26),(R Z7016 u70 70),(R u26 Z471 26),(R u26 Z471 26)⟩,Z2029,Z3357,(R Z5261 u84 84)⟩,⟨⟨(R u15 Z761 15),(R (R Z7408 u88 88) u116 116),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2314,Z3706,(R (R Z5717 u38 38) u102 102)⟩,⟨Z1189,(R (R Z2671 u36 36) u50 50),(R (R Z4742 u38 38) u102 102),(R Z6156 u74 74)⟩,⟨(R (R Z1444 u84 84) u90 90),(R u108 Z3116 108),(R (R Z4957 u38 38) u102 102),(R (R (R Z6717 u68 68) u70 70) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z6734 u68 68) u74 74) u88 88),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u94 Z1478 94),(R u127 Z3153 127),(R (R Z4993 u38 38) u102 102)⟩,⟨⟨(R u15 Z513 15),(R (R (R Z7036 u70 70) u118 118) u122 122),(R u15 Z513 15),(R u15 Z513 15)⟩,Z2050,Z3392,(R (R (R Z5277 u38 38) u84 84) u102 102)⟩,⟨⟨(R u15 Z766 15),(R (R Z7491 u88 88) u98 98),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2343,Z3733,(R (R Z5722 u38 38) u102 102)⟩,⟨Z1194,Z2762,Z4757,(R (R Z6168 u74 74) u122 122)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z6793 u68 68) u88 88),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u127 (R u79 Z1589 79) 127),(R u63 Z3237 63),(R (R Z5057 u84 84) u86 86)⟩,⟨⟨(R u15 Z619 15),(R (R (R Z7093 u74 74) u88 88) u118 118),(R u15 Z619 15),(R u15 Z619 15)⟩,Z2107,Z3460,(R Z5315 u86 86)⟩,⟨⟨Z922,(R (R (R Z7528 u88 88) u98 98) u116 116),Z922,Z922⟩,(R Z2373 u38 38),Z3794,(R (R Z5804 u38 38) u102 102)⟩,⟨(R u26 Z1292 26),Z2860,(R Z4784 u86 86),(R (R Z6399 u88 88) u122 122)⟩⟩,⟨⟨⟨(R u79 Z335 79),(R (R Z6867 u68 68) u118 118),(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R (R Z1734 u2 2) u36 36) u38 38),(R u63 Z3266 63),(R (R Z5159 u38 38) u102 102)⟩,⟨⟨(R Z692 u30 30),(R (R (R Z7170 u74 74) u116 116) u118 118),(R Z692 u30 30),(R Z692 u30 30)⟩,Z2155,Z3572,(R (R (R Z5386 u38 38) u86 86) u102 102)⟩,⟨⟨Z1025,(R (R Z7631 u116 116) u122 122),Z1025,Z1025⟩,(R u127 (R u79 Z2437 79) 127),Z3859,Z5918⟩,⟨(R u26 Z1395 26),(R (R (R Z2908 u88 88) u116 116) u118 118),Z4856,Z6580⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),(R (R Z6946 u70 70) u88 88),(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,(R Z1893 u38 38),(R u127 Z3299 127),(R (R Z5207 u84 84) u86 86)⟩,⟨⟨(R u79 Z743 79),(R Z7341 u118 118),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u108 (R u100 Z2283 100) 108),Z3639,(R (R Z5477 u38 38) u102 102)⟩,⟨Z1174,(R u49 Z2517 49),(R (R Z4153 u38 38) u102 102),(R (R Z6092 u70 70) u116 116)⟩,⟨Z1411,(R u127 Z3051 127),(R (R Z4921 u84 84) u86 86),(R Z6663 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R (R Z6746 u68 68) u74 74) u118 118),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u94 Z1529 94),Z3177,Z5009⟩,⟨⟨(R u79 Z544 79),(R (R Z7065 u74 74) u116 116),(R u79 Z544 79),(R u79 Z544 79)⟩,(R u100 Z2061 100),Z3399,(R (R (R Z5281 u38 38) u84 84) u102 102)⟩,⟨⟨(R u79 Z786 79),(R (R Z7498 u88 88) u116 116),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2348,Z3756,Z5749⟩,⟨Z1198,(R (R Z2778 u38 38) u50 50),(R (R Z4768 u84 84) u86 86),(R Z6340 u116 116)⟩⟩,⟨⟨⟨Z250,(R (R Z6802 u68 68) u88 88),Z250,Z250⟩,(R Z1627 u30 30),(R u127 Z3249 127),(R Z5077 u86 86)⟩,⟨⟨(R u15 Z633 15),(R (R Z7131 u74 74) u98 98),(R u15 Z633 15),(R u15 Z633 15)⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3498,(R Z5348 u86 86)⟩,⟨⟨(R (R (R Z965 u81 81) u84 84) u115 115),(R (R Z7536 u88 88) u116 116),(R (R (R Z965 u81 81) u84 84) u115 115),(R (R (R Z965 u81 81) u84 84) u115 115)⟩,Z2384,Z3817,(R (R Z5812 u38 38) u102 102)⟩,⟨(R (R u26 (R Z1314 u18 18) 26) u30 30),Z2871,(R Z4792 u86 86),(R Z6536 u98 98)⟩⟩,⟨⟨⟨Z354,(R (R (R Z6883 u68 68) u118 118) u122 122),Z354,Z354⟩,Z1765,(R u63 Z3270 63),(R (R Z5163 u38 38) u102 102)⟩,⟨⟨(R Z697 u30 30),(R Z7304 u116 116),(R Z697 u30 30),(R Z697 u30 30)⟩,Z2204,Z3613,(R Z5394 u86 86)⟩,⟨⟨(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R Z7685 u116 116) u118 118),(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R (R Z1071 u81 81) u86 86) u117 117)⟩,Z2454,Z3864,(R (R Z5974 u68 68) u88 88)⟩,⟨Z1399,(R u49 Z2920 49),(R (R Z4872 u38 38) u102 102),(R Z6592 u116 116)⟩⟩,⟨⟨⟨(R (R (R Z405 u68 68) u70 70) u88 88),(R (R (R Z6957 u70 70) u88 88) u118 118),(R (R (R Z405 u68 68) u70 70) u88 88),(R (R (R Z405 u68 68) u70 70) u88 88)⟩,(R (R (R (R Z1920 u69 69) u97 97) u102 102) u117 117),Z3318,(R Z5219 u84 84)⟩,⟨⟨(R u79 Z748 79),(R Z7387 u122 122),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u108 Z2291 108),Z3661,Z5603⟩,⟨(R Z1180 u88 88),(R u49 Z2597 49),(R (R Z4517 u38 38) u102 102),(R (R Z6131 u74 74) u98 98)⟩,⟨Z1426,Z3086,(R Z4930 u84 84),(R Z6692 u116 116)⟩⟩⟩,⟨⟨⟨⟨Z149,(R Z6766 u68 68),Z149,Z149⟩,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R Z3200 u30 30),(R (R Z5023 u38 38) u102 102)⟩,⟨⟨Z576,(R (R Z7083 u74 74) u88 88),Z576,Z576⟩,(R u100 Z2073 100),Z3436,(R Z5289 u84 84)⟩,⟨⟨(R u79 Z790 79),(R Z7505 u88 88),(R u79 Z790 79),(R u79 Z790 79)⟩,Z2354,Z3761,(R (R Z5793 u38 38) u102 102)⟩,⟨Z1202,(R u63 Z2815 63),(R (R (R Z4775 u38 38) u84 84) u102 102),(R (R Z6363 u88 88) u98 98)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),(R (R Z6815 u68 68) u116 116),(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,Z1631,(R u127 Z3254 127),(R (R Z5093 u38 38) u102 102)⟩,⟨⟨(R u79 Z648 79),(R (R Z7155 u74 74) u116 116),(R u79 Z648 79),(R u79 Z648 79)⟩,Z2141,Z3515,(R Z5365 u86 86)⟩,⟨⟨Z977,(R (R Z7556 u88 88) u122 122),Z977,Z977⟩,(R Z2396 u102 102),Z3828,Z5818⟩,⟨Z1369,Z2878,(R Z4798 u86 86),(R Z6555 u98 98)⟩⟩,⟨⟨⟨Z365,(R (R Z6897 u70 70) u74 74),Z365,Z365⟩,(R Z1788 u36 36),(R u63 Z3274 63),(R (R Z5196 u84 84) u86 86)⟩,⟨⟨(R u15 Z726 15),(R Z7311 u88 88),(R u15 Z726 15),(R u15 Z726 15)⟩,(R u108 Z2217 108),Z3617,(R Z5402 u86 86)⟩,⟨⟨Z1080,(R (R Z7758 u98 98) u122 122),Z1080,Z1080⟩,Z2478,Z3875,(R (R Z6020 u68 68) u116 116)⟩,⟨Z1403,(R u26 Z2969 26),Z4880,Z6603⟩⟩,⟨⟨⟨(R u1 Z423 1),(R (R Z6980 u70 70) u118 118),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1990,Z3328,(R Z5245 u84 84)⟩,⟨⟨Z758,(R Z7398 u88 88),Z758,Z758⟩,Z2302,Z3692,(R (R Z5619 u38 38) u102 102)⟩,⟨Z1186,Z2665,(R Z4734 u84 84),(R Z6143 u74 74)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z3095 u44 44),(R (R (R Z4943 u38 38) u86 86) u102 102),(R (R Z6707 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u36 36),(R (R Z6777 u68 68) u118 118),(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,(R u63 (R u15 Z1563 15) 63),(R (R Z3224 u118 118) u122 122),(R (R Z5027 u38 38) u102 102)⟩,⟨⟨(R u108 Z601 108),(R (R Z7088 u74 74) u88 88),(R u108 Z601 108),(R u108 Z601 108)⟩,Z2083,Z3452,(R Z5307 u84 84)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z7511 u88 88) u122 122),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2361,Z3765,(R (R Z5799 u38 38) u102 102)⟩,⟨(R (R (R (R Z1285 u73 73) u81 81) u90 90) u121 121),(R u127 Z2841 127),(R Z4780 u84 84),(R (R Z6390 u88 88) u116 116)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z6827 u68 68) u118 118),(R u15 Z308 15),(R u15 Z308 15)⟩,(R u49 (R u1 Z1669 1) 49),(R u127 Z3261 127),Z5141⟩,⟨⟨Z676,(R (R Z7160 u74 74) u116 116),Z676,Z676⟩,Z2145,Z3538,(R Z5371 u86 86)⟩,⟨⟨Z990,(R (R (R Z7565 u88 88) u116 116) u122 122),Z990,Z990⟩,(R u63 (R u15 Z2411 15) 63),Z3832,Z5843⟩,⟨Z1390,Z2884,Z4835,(R (R Z6563 u98 98) u118 118)⟩⟩,⟨⟨⟨Z374,(R Z6920 u70 70),Z374,Z374⟩,(R u108 (R u100 Z1849 100) 108),(R u127 Z3294 127),(R (R Z5201 u84 84) u86 86)⟩,⟨⟨(R u15 Z732 15),(R (R Z7318 u88 88) u118 118),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u108 (R u100 Z2276 100) 108),Z3632,(R Z5417 u86 86)⟩,⟨⟨Z1130,(R (R Z7841 u116 116) u122 122),Z1130,Z1130⟩,Z2504,Z3880,(R Z6067 u70 70)⟩,⟨(R u26 Z1407 26),(R u26 Z2984 26),Z4902,Z6631⟩⟩,⟨⟨⟨Z472,(R (R Z7020 u70 70) u118 118),Z472,Z472⟩,Z2030,Z3359,(R Z5262 u84 84)⟩,⟨⟨(R u15 Z762 15),(R (R Z7410 u88 88) u122 122),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2318,Z3716,(R (R Z5718 u38 38) u102 102)⟩,⟨Z1190,(R (R Z2673 u36 36) u50 50),Z4748,(R (R Z6159 u74 74) u116 116)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z3119 u116 116) u122 122),Z4980,(R (R Z6719 u68 68) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R Z6738 u68 68) u74 74) u98 98),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u94 Z1479 94),(R u127 Z3154 127),(R (R Z5003 u38 38) u102 102)⟩,⟨⟨(R u15 Z517 15),(R (R Z7054 u74 74) u88 88),(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R Z2051 u36 36) u38 38),Z3394,(R (R (R Z5278 u38 38) u84 84) u102 102)⟩,⟨⟨(R u15 Z767 15),(R Z7492 u88 88),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2344,Z3739,(R (R Z5723 u38 38) u102 102)⟩,⟨Z1195,Z2768,(R (R Z4759 u38 38) u102 102),Z6242⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z6794 u68 68) u88 88),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u127 (R u79 Z1595 79) 127),(R u63 Z3238 63),(R Z5062 u84 84)⟩,⟨⟨(R u15 Z621 15),(R (R (R Z7094 u74 74) u88 88) u122 122),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2108,Z3463,(R Z5316 u86 86)⟩,⟨⟨Z940,(R (R (R Z7529 u88 88) u98 98) u118 118),Z940,Z940⟩,Z2377,Z3799,(R (R Z5807 u38 38) u102 102)⟩,⟨(R u26 Z1298 26),Z2862,(R Z4788 u86 86),(R Z6410 u98 98)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R (R Z6873 u68 68) u122 122),(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50),(R u63 Z3267 63),(R (R Z5160 u38 38) u102 102)⟩,⟨⟨(R Z694 u30 30),(R (R (R Z7171 u74 74) u116 116) u122 122),(R Z694 u30 30),(R Z694 u30 30)⟩,Z2156,Z3575,(R (R (R Z5387 u38 38) u86 86) u102 102)⟩,⟨⟨Z1046,(R (R Z7632 u118 118) u122 122),Z1046,Z1046⟩,(R u127 (R u79 Z2443 79) 127),Z3860,(R Z5942 u116 116)⟩,⟨(R u26 Z1396 26),(R (R Z2909 u88 88) u118 118),(R (R Z4868 u38 38) u102 102),Z6587⟩⟩,⟨⟨⟨(R (R (R Z402 u68 68) u70 70) u88 88),(R (R Z6947 u70 70) u88 88),(R (R (R Z402 u68 68) u70 70) u88 88),(R (R (R Z402 u68 68) u70 70) u88 88)⟩,(R Z1894 u38 38),(R u127 Z3300 127),(R Z5211 u84 84)⟩,⟨⟨(R u79 Z744 79),(R Z7356 u98 98),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u108 (R u100 Z2285 100) 108),Z3641,(R (R Z5478 u38 38) u102 102)⟩,⟨(R Z1176 u88 88),(R (R u49 Z2524 49) u50 50),(R (R Z4155 u38 38) u102 102),(R (R Z6095 u70 70) u118 118)⟩,⟨Z1412,(R u127 Z3063 127),(R Z4924 u84 84),(R Z6664 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R (R Z6747 u68 68) u74 74) u122 122),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u94 Z1530 94),Z3188,Z5010⟩,⟨⟨(R u79 Z557 79),(R (R Z7067 u74 74) u122 122),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u100 Z2062 100),Z3420,(R (R (R Z5282 u38 38) u84 84) u102 102)⟩,⟨⟨(R u79 Z787 79),(R (R Z7499 u88 88) u118 118),(R u79 Z787 79),(R u79 Z787 79)⟩,Z2349,Z3758,Z5750⟩,⟨Z1199,(R u63 Z2808 63),(R Z4769 u84 84),(R Z6350 u88 88)⟩⟩,⟨⟨⟨Z261,(R (R (R Z6803 u68 68) u88 88) u116 116),Z261,Z261⟩,(R Z1628 u30 30),(R u127 Z3250 127),(R (R (R Z5079 u38 38) u86 86) u102 102)⟩,⟨⟨(R u15 Z634 15),(R (R Z7133 u74 74) u98 98),(R u15 Z634 15),(R u15 Z634 15)⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3505,(R Z5350 u86 86)⟩,⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u115 115),(R (R Z7538 u88 88) u122 122),(R (R (R (R Z966 u67 67) u81 81) u84 84) u115 115),(R (R (R (R Z966 u67 67) u81 81) u84 84) u115 115)⟩,Z2390,Z3823,(R (R Z5813 u38 38) u102 102)⟩,⟨Z1341,Z2872,(R Z4795 u86 86),(R Z6539 u98 98)⟩⟩,⟨⟨⟨Z356,(R (R (R Z6887 u70 70) u74 74) u88 88),Z356,Z356⟩,Z1783,(R u63 Z3271 63),(R (R Z5164 u38 38) u102 102)⟩,⟨⟨(R u94 Z707 94),(R Z7307 u88 88),(R u94 Z707 94),(R u94 Z707 94)⟩,(R Z2210 u44 44),Z3614,(R Z5399 u86 86)⟩,⟨⟨(R (R (R (R Z1072 u69 69) u81 81) u86 86) u117 117),(R (R Z7687 u118 118) u122 122),(R (R (R (R Z1072 u69 69) u81 81) u86 86) u117 117),(R (R (R (R Z1072 u69 69) u81 81) u86 86) u117 117)⟩,(R Z2475 u44 44),Z3866,(R (R Z5991 u68 68) u98 98)⟩,⟨Z1400,(R u49 Z2921 49),(R (R Z4873 u38 38) u102 102),(R Z6595 u118 118)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R (R Z6958 u70 70) u88 88) u122 122),(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R (R Z1922 u69 69) u97 97) u102 102) u117 117),Z3320,(R Z5236 u84 84)⟩,⟨⟨(R u79 Z751 79),(R (R Z7395 u116 116) u118 118),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2295,Z3689,Z5605⟩,⟨Z1183,(R u49 Z2598 49),(R (R Z4519 u38 38) u102 102),(R (R Z6132 u74 74) u98 98)⟩,⟨Z1427,(R Z3092 u44 44),(R Z4934 u84 84),(R Z6695 u118 118)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z6767 u68 68),Z158,Z158⟩,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R Z3201 u30 30),(R (R Z5024 u38 38) u102 102)⟩,⟨⟨Z586,(R (R (R Z7085 u74 74) u88 88) u98 98),Z586,Z586⟩,(R u100 Z2074 100),Z3437,(R Z5295 u84 84)⟩,⟨⟨(R u79 Z792 79),(R Z7508 u88 88),(R u79 Z792 79),(R u79 Z792 79)⟩,Z2355,Z3762,(R (R Z5796 u38 38) u102 102)⟩,⟨Z1235,(R u63 Z2821 63),(R Z4776 u84 84),(R Z6368 u88 88)⟩⟩,⟨⟨⟨(R (R Z273 u2 2) u38 38),(R (R Z6816 u68 68) u118 118),(R (R Z273 u2 2) u38 38),(R (R Z273 u2 2) u38 38)⟩,(R u94 Z1644 94),(R u127 Z3255 127),Z5116⟩,⟨⟨(R u79 Z660 79),(R (R Z7156 u74 74) u118 118),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2142,Z3517,(R Z5366 u86 86)⟩,⟨⟨Z980,(R (R Z7561 u88 88) u116 116),Z980,Z980⟩,(R Z2398 u102 102),Z3829,Z5819⟩,⟨Z1370,Z2881,Z4802,(R (R Z6559 u98 98) u116 116)⟩⟩,⟨⟨⟨Z366,(R (R (R Z6898 u70 70) u74 74) u116 116),Z366,Z366⟩,(R Z1789 u36 36),(R u127 Z3291 127),(R (R Z5197 u84 84) u86 86)⟩,⟨⟨(R u15 Z727 15),(R Z7313 u88 88),(R u15 Z727 15),(R u15 Z727 15)⟩,Z2241,Z3618,(R Z5412 u86 86)⟩,⟨⟨Z1086,(R (R Z7765 u98 98) u122 122),Z1086,Z1086⟩,(R Z2479 u44 44),Z3876,(R (R Z6031 u70 70) u74 74)⟩,⟨Z1404,Z2977,Z4886,(R Z6619 u116 116)⟩⟩,⟨⟨⟨(R u1 Z424 1),(R (R Z6981 u70 70) u122 122),(R u1 Z424 1),(R u1 Z424 1)⟩,Z2024,Z3351,(R (R (R Z5249 u38 38) u84 84) u102 102)⟩,⟨⟨(R u15 Z759 15),(R Z7399 u88 88),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2312,Z3697,Z5650⟩,⟨Z1187,(R (R Z2668 u36 36) u50 50),(R Z4735 u86 86),(R Z6144 u74 74)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z3096 u44 44),(R Z4948 u86 86),(R (R Z6708 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R Z167 u2 2) u36 36),(R (R Z6778 u68 68) u122 122),(R (R Z167 u2 2) u36 36),(R (R Z167 u2 2) u36 36)⟩,(R u63 (R u15 Z1569 15) 63),(R u63 Z3232 63),(R (R Z5028 u38 38) u102 102)⟩,⟨⟨(R u108 Z610 108),(R (R Z7089 u74 74) u88 88),(R u108 Z610 108),(R u108 Z610 108)⟩,Z2084,Z3454,(R Z5310 u84 84)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z7524 u88 88) u98 98),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2364,Z3771,(R (R Z5800 u38 38) u102 102)⟩,⟨(R (R (R (R Z1286 u73 73) u81 81) u90 90) u121 121),(R u127 Z2852 127),(R Z4781 u84 84),(R (R Z6391 u88 88) u116 116)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z6842 u68 68) u98 98),(R u15 Z309 15),(R u15 Z309 15)⟩,(R u49 (R u1 Z1675 1) 49),(R u127 Z3263 127),Z5144⟩,⟨⟨Z678,(R (R Z7162 u74 74) u122 122),Z678,Z678⟩,Z2146,Z3539,(R (R (R Z5382 u38 38) u86 86) u102 102)⟩,⟨⟨(R Z991 u18 18),(R (R (R Z7566 u88 88) u118 118) u122 122),(R Z991 u18 18),(R Z991 u18 18)⟩,(R u63 (R u15 Z2417 15) 63),Z3847,Z5844⟩,⟨Z1392,Z2885,Z4836,(R (R Z6567 u98 98) u122 122)⟩⟩,⟨⟨⟨Z377,(R (R Z6929 u70 70) u116 116),Z377,Z377⟩,(R (R u100 (R (R Z1867 u68 68) u98 98) 100) u116 116),(R u127 Z3295 127),(R (R Z5204 u84 84) u86 86)⟩,⟨⟨(R u15 Z735 15),(R (R Z7319 u88 88) u122 122),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u108 (R u100 Z2277 100) 108),Z3633,(R (R Z5455 u38 38) u102 102)⟩,⟨⟨Z1153,(R (R (R Z7852 u116 116) u118 118) u122 122),Z1153,Z1153⟩,(R u49 Z2514 49),Z3881,(R Z6068 u70 70)⟩,⟨(R u26 Z1408 26),(R Z2986 u50 50),Z4910,Z6639⟩⟩,⟨⟨⟨(R u26 Z475 26),(R (R Z7021 u70 70) u122 122),(R u26 Z475 26),(R u26 Z475 26)⟩,Z2038,Z3372,(R Z5264 u84 84)⟩,⟨⟨(R u15 Z763 15),(R Z7432 u118 118),(R u15 Z763 15),(R u15 Z763 15)⟩,Z2319,Z3719,(R (R Z5719 u38 38) u102 102)⟩,⟨Z1191,(R u49 Z2706 49),Z4749,(R (R Z6160 u74 74) u116 116)⟩,⟨Z1447,(R u63 Z3127 63),(R (R Z4982 u38 38) u102 102),(R (R (R Z6728 u68 68) u70 70) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),(R (R Z6742 u68 68) u74 74),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u94 Z1482 94),(R u127 Z3166 127),Z5005⟩,⟨⟨(R u15 Z518 15),(R (R Z7058 u74 74) u98 98),(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R Z2052 u36 36) u38 38),Z3395,(R (R (R Z5279 u38 38) u84 84) u102 102)⟩,⟨⟨(R u15 Z768 15),(R Z7494 u88 88),(R u15 Z768 15),(R u15 Z768 15)⟩,Z2345,Z3745,(R (R Z5724 u38 38) u102 102)⟩,⟨Z1196,(R (R Z2774 u38 38) u50 50),Z4764,(R Z6290 u122 122)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R Z6796 u68 68) u88 88) u98 98),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u127 (R u79 Z1598 79) 127),(R u63 Z3241 63),(R (R (R Z5064 u38 38) u84 84) u102 102)⟩,⟨⟨(R u15 Z622 15),(R (R Z7115 u74 74) u116 116),(R u15 Z622 15),(R u15 Z622 15)⟩,(R (R Z2130 u97 97) u121 121),Z3465,(R (R (R Z5318 u38 38) u86 86) u102 102)⟩,⟨⟨Z941,(R (R (R Z7530 u88 88) u98 98) u122 122),Z941,Z941⟩,Z2378,Z3810,(R (R Z5810 u38 38) u102 102)⟩,⟨(R u26 Z1304 26),Z2865,(R (R (R Z4790 u38 38) u86 86) u102 102),(R Z6440 u116 116)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R (R Z6881 u68 68) u116 116) u118 118),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R (R (R Z1736 u2 2) u36 36) u50 50),(R u63 Z3268 63),(R (R Z5161 u38 38) u102 102)⟩,⟨⟨(R Z695 u30 30),(R (R (R Z7172 u74 74) u118 118) u122 122),(R Z695 u30 30),(R Z695 u30 30)⟩,(R u108 Z2163 108),Z3589,(R (R (R Z5388 u38 38) u86 86) u102 102)⟩,⟨⟨Z1048,(R Z7670 u116 116),Z1048,Z1048⟩,(R u127 (R u79 Z2446 79) 127),Z3861,(R (R Z5960 u68 68) u74 74)⟩,⟨(R u26 Z1397 26),(R (R Z2910 u88 88) u116 116),(R (R Z4869 u38 38) u102 102),Z6588⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u88 88),(R (R (R Z6949 u70 70) u88 88) u98 98),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,(R Z1896 u38 38),Z3316,(R (R (R Z5213 u38 38) u84 84) u102 102)⟩,⟨⟨(R u79 Z746 79),(R (R Z7359 u98 98) u116 116),(R u79 Z746 79),(R u79 Z746 79)⟩,(R u108 (R u100 Z2286 100) 108),Z3642,Z5484⟩,⟨(R Z1177 u88 88),(R u49 Z2595 49),(R Z4249 u84 84),(R Z6106 u74 74)⟩,⟨Z1413,Z3071,(R Z4926 u84 84),(R Z6667 u118 118)⟩⟩⟩,⟨⟨⟨⟨Z146,(R Z6764 u68 68),Z146,Z146⟩,(R u94 Z1536 94),Z3194,(R (R Z5021 u38 38) u102 102)⟩,⟨⟨Z565,(R (R Z7068 u74 74) u88 88),Z565,Z565⟩,(R u100 Z2063 100),Z3432,(R (R (R Z5283 u38 38) u84 84) u102 102)⟩,⟨⟨(R u79 Z788 79),(R (R Z7500 u88 88) u122 122),(R u79 Z788 79),(R u79 Z788 79)⟩,Z2351,Z3759,(R (R Z5789 u38 38) u102 102)⟩,⟨Z1200,(R u63 Z2811 63),(R Z4771 u84 84),(R Z6354 u88 88)⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u38 38),(R (R (R Z6804 u68 68) u88 88) u118 118),(R (R Z269 u2 2) u38 38),(R (R Z269 u2 2) u38 38)⟩,(R Z1629 u30 30),(R u127 Z3251 127),(R Z5084 u86 86)⟩,⟨⟨Z643,(R (R (R Z7134 u74 74) u98 98) u116 116),Z643,Z643⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3506,(R Z5351 u86 86)⟩,⟨⟨(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115),(R (R Z7549 u88 88) u116 116),(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115),(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115)⟩,Z2393,Z3826,(R (R Z5814 u38 38) u102 102)⟩,⟨Z1364,Z2875,(R Z4796 u86 86),(R Z6543 u98 98)⟩⟩,⟨⟨⟨Z359,(R (R Z6889 u70 70) u74 74),Z359,Z359⟩,(R Z1786 u36 36),(R u63 Z3272 63),(R (R Z5193 u84 84) u86 86)⟩,⟨⟨(R u94 Z713 94),(R Z7308 u88 88),(R u94 Z713 94),(R u94 Z713 94)⟩,(R Z2212 u44 44),Z3615,(R Z5400 u86 86)⟩,⟨⟨(R (R (R (R Z1074 u69 69) u81 81) u86 86) u117 117),(R Z7755 u98 98),(R (R (R (R Z1074 u69 69) u81 81) u86 86) u117 117),(R (R (R (R Z1074 u69 69) u81 81) u86 86) u117 117)⟩,(R Z2476 u44 44),Z3868,(R Z5996 u68 68)⟩,⟨Z1401,(R u49 Z2929 49),(R (R Z4874 u38 38) u102 102),(R Z6596 u118 118)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z6968 u70 70) u116 116),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1977,Z3324,(R (R (R Z5238 u38 38) u84 84) u102 102)⟩,⟨⟨(R u79 Z755 79),(R (R Z7396 u116 116) u122 122),(R u79 Z755 79),(R u79 Z755 79)⟩,Z2300,Z3690,Z5606⟩,⟨Z1184,Z2652,(R (R Z4605 u38 38) u102 102),(R Z6136 u74 74)⟩,⟨Z1430,Z3093,(R Z4935 u84 84),(R (R Z6703 u116 116) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u36 36),(R (R Z6769 u68 68) u98 98),(R (R Z163 u2 2) u36 36),(R (R Z163 u2 2) u36 36)⟩,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 Z3213 94),(R (R Z5025 u38 38) u102 102)⟩,⟨⟨(R Z588 u44 44),(R (R Z7086 u74 74) u88 88),(R Z588 u44 44),(R Z588 u44 44)⟩,(R u100 Z2075 100),Z3449,(R Z5296 u84 84)⟩,⟨⟨(R u79 Z793 79),(R (R Z7509 u88 88) u116 116),(R u79 Z793 79),(R u79 Z793 79)⟩,Z2358,Z3763,(R (R Z5797 u38 38) u102 102)⟩,⟨(R u26 Z1236 26),(R u63 Z2826 63),(R Z4777 u84 84),(R Z6375 u88 88)⟩⟩,⟨⟨⟨Z300,(R (R Z6817 u68 68) u122 122),Z300,Z300⟩,(R u94 Z1645 94),(R u127 Z3257 127),(R (R Z5118 u38 38) u102 102)⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z7157 u74 74) u122 122),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z2143,Z3524,(R Z5369 u86 86)⟩,⟨⟨Z988,(R (R Z7563 u88 88) u122 122),Z988,Z988⟩,(R Z2400 u102 102),Z3830,Z5820⟩,⟨Z1375,Z2882,(R (R Z4804 u38 38) u102 102),(R (R Z6560 u98 98) u116 116)⟩⟩,⟨⟨⟨Z369,(R (R (R Z6900 u70 70) u74 74) u122 122),Z369,Z369⟩,(R u100 Z1796 100),(R u127 Z3292 127),(R (R (R (R Z5199 u38 38) u84 84) u86 86) u102 102)⟩,⟨⟨(R u15 Z728 15),(R Z7316 u88 88),(R u15 Z728 15),(R u15 Z728 15)⟩,(R u108 (R u100 Z2270 100) 108),Z3619,(R Z5413 u86 86)⟩,⟨⟨Z1092,(R (R (R Z7767 u98 98) u116 116) u122 122),Z1092,Z1092⟩,(R u108 Z2491 108),Z3877,(R (R Z6032 u70 70) u74 74)⟩,⟨(R u26 Z1405 26),(R u26 Z2978 26),Z4898,(R Z6620 u116 116)⟩⟩,⟨⟨⟨(R u26 Z462 26),(R (R Z6994 u70 70) u98 98),(R u26 Z462 26),(R u26 Z462 26)⟩,Z2028,Z3352,(R (R (R Z5259 u38 38) u84 84) u102 102)⟩,⟨⟨(R u15 Z760 15),(R (R Z7401 u88 88) u98 98),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2313,Z3703,(R (R Z5673 u38 38) u102 102)⟩,⟨Z1188,(R (R Z2670 u36 36) u50 50),Z4738,(R Z6148 u74 74)⟩,⟨(R Z1443 u90 90),(R Z3097 u44 44),(R Z4950 u86 86),(R (R Z6715 u68 68) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),(R (R Z6779 u68 68) u88 88),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u63 (R u15 Z1572 15) 63),(R u63 Z3233 63),Z5040⟩,⟨⟨(R (R Z612 u68 68) u74 74),(R (R Z7091 u74 74) u88 88),(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,Z2096,Z3456,(R Z5311 u84 84)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z7525 u88 88) u98 98),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2367,Z3773,(R (R Z5801 u38 38) u102 102)⟩,⟨(R (R (R Z1287 u73 73) u81 81) u121 121),(R (R Z2855 u115 115) u117 117),(R Z4782 u84 84),(R (R Z6393 u88 88) u118 118)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R (R Z6845 u68 68) u98 98) u116 116),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u49 (R u1 Z1678 1) 49),Z3264,(R (R Z5157 u38 38) u102 102)⟩,⟨⟨Z682,(R (R Z7168 u74 74) u118 118),Z682,Z682⟩,Z2153,Z3564,(R (R (R Z5383 u38 38) u86 86) u102 102)⟩,⟨⟨(R Z992 u18 18),(R (R Z7596 u98 98) u122 122),(R Z992 u18 18),(R Z992 u18 18)⟩,(R u63 (R u15 Z2420 15) 63),Z3854,Z5872⟩,⟨Z1393,(R (R Z2906 u116 116) u118 118),(R (R Z4850 u38 38) u102 102),Z6571⟩⟩,⟨⟨⟨Z378,(R (R Z6931 u70 70) u122 122),Z378,Z378⟩,Z1886,(R u127 Z3297 127),(R (R Z5205 u84 84) u86 86)⟩,⟨⟨(R u15 Z741 15),(R Z7329 u116 116),(R u15 Z741 15),(R u15 Z741 15)⟩,(R u108 (R u100 Z2279 100) 108),Z3635,Z5461⟩,⟨Z1154,(R u49 Z2515 49),Z3883,(R Z6075 u70 70)⟩,⟨(R u26 Z1409 26),(R u63 Z3024 63),(R (R Z4912 u38 38) u102 102),(R Z6644 u116 116)⟩⟩,⟨⟨⟨(R u26 Z478 26),(R (R (R Z7034 u70 70) u116 116) u118 118),(R u26 Z478 26),(R u26 Z478 26)⟩,Z2039,Z3378,(R Z5265 u84 84)⟩,⟨⟨(R u15 Z764 15),(R Z7433 u122 122),(R u15 Z764 15),(R u15 Z764 15)⟩,Z2326,Z3722,(R (R Z5720 u38 38) u102 102)⟩,⟨Z1192,(R u49 Z2707 49),(R Z4751 u84 84),(R (R Z6163 u74 74) u118 118)⟩,⟨(R Z1470 u30 30),(R u63 Z3128 63),Z4988,(R (R (R Z6730 u68 68) u70 70) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14739 ok14739)
