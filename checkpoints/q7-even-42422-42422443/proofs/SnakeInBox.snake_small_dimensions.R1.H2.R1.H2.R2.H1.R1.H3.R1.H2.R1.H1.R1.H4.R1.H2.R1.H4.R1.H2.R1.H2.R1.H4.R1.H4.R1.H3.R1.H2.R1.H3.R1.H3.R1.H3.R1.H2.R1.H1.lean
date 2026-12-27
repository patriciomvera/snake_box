import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s38827 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 9002983962463372509196) (lf 57349)) (node (lf 1319055) (lf 10939662400) (lf 129756465823826) (lf 1319055)) (node (lf 59929625469003) (lf 1474624) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727060930637) (lf 134153237332004) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2885902347) (lf 3162451) (lf 11945787428) (lf 2885902347)) (node (lf 25841409253391) (lf 12482723856) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804250415255) (lf 138550948364346) (lf 135804250415255) (lf 135804250415255)) (node (lf 9298276040563618513076) (lf 1004418179181199434) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12013723795) (lf 3375481) (lf 7453331375972059414570) (lf 12013723795)) (node (lf 102816351084699) (lf 83570400428056) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555702301) (lf 9298276018015710412876) (lf 53332555702301) (lf 53332555702301)) (node (lf 68727732019293) (lf 1098959680723648520) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1946378259) (lf 89620667170844) (lf 12617318460) (lf 1946378259)) (node (lf 47834057990151) (lf 9298077833243826683932) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990887) (lf 105012755988492) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 1098997064119549960) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1335431) (lf 3359031) (lf 81370840088596) (lf 1335431)) (node (lf 6509830173) (lf 1135020366734786638) (lf 8707854113463434182744) (lf 6509830173)) (node (lf 121509793800333) (lf 1135019268364009548) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211023) (lf 891806191083634730) (lf 7584211023) (lf 7584211023))) (node (node (lf 42332338626571) (lf 3391835) (lf 13288128548) (lf 42332338626571)) (node (lf 133603213615283) (lf 14362001424) (lf 133603213615283) (lf 133603213615283)) (node (lf 66526963769417) (lf 1117005965339246656) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130743) (lf 14765514844) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516339626131) (lf 3408255) (lf 134151828045866) (lf 99516339626131)) (node (lf 1423205656265465884) (lf 119856968712216) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 139103322218653) (lf 14630649946) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067049149) (lf 945849385739436040) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12550627467) (lf 13087146030) (lf 7969903274725300846660) (lf 12550627467)) (node (lf 7896134315035445444742) (lf 1008892085954936860) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6778560549) (lf 105012756545548) (lf 6778560549) (lf 6778560549)) (node (lf 3482023) (lf 882782497342259212) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 8707745989688981749780) (lf 4630814725)) (node (lf 1400995) (lf 1135026963804553306) (lf 1400995) (lf 1400995)) (node (lf 131405532684431) (lf 138550545711216) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986913395) (lf 1004410481660166204) (lf 7986913395) (lf 7986913395))) (node (node (lf 918820095354028164) (lf 3539297) (lf 118754235842596) (lf 918820095354028164)) (node (lf 16443220149) (lf 7379400274593406222360) (lf 16443220149) (lf 16443220149)) (node (lf 1117015867454570696) (lf 112163608428616) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13872528070710259417176) (lf 1062964973599031378) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 3691175955) (lf 13087703056) (lf 107764085456946) (lf 3691175955)) (node (lf 516143) (lf 900818891990171676) (lf 516143) (lf 516143)) (node (lf 1827023) (lf 105014769737770) (lf 1827023) (lf 1827023)) (node (lf 1056887) (lf 103361072824328) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736280076) (lf 12080930928) (lf 8707854102468317904964) (lf 85837127663781805736280076)) (node (lf 119310502125765) (lf 112155286831150) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642343) (lf 14966489108) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440913) (lf 97865930522636) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13745036271623) (lf 3293511) (lf 990873288862040084) (lf 13745036271623)) (node (lf 10994736874783047434250) (lf 85766202163216) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1089990970954113218) (lf 12214730806) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9224480056519836713138) (lf 1004423676336767044) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1224988445433233416) (lf 3309933) (lf 13288128550) (lf 1224988445433233416)) (node (lf 1499289) (lf 963869286505037848) (lf 1499289) (lf 1499289)) (node (lf 121510733373595) (lf 113263388508236) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255332411) (lf 9395339272) (lf 8255332411) (lf 8255332411))) (node (node (lf 48929945346057) (lf 13087146000) (lf 8707836078174203740210) (lf 48929945346057)) (node (lf 1613893) (lf 10469507100) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 122608163454984) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 990902974870536200) (lf 2023663) (lf 2023663))) (node (node (lf 6936696433977169445004) (lf 1008908582051905594) (lf 115462277578826) (lf 6936696433977169445004)) (node (lf 99740291233317385788735498) (lf 917550) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040960235) (lf 103360468844580) (lf 16040960235) (lf 16040960235)) (node (lf 3440925) (lf 9002893890470824935436) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 90119) (lf 3162411) (lf 1062926485121990668) (lf 90119)) (node (lf 1269903) (lf 13422362659) (lf 129756868477016) (lf 1269903)) (node (lf 51132458639373) (lf 138550545711168) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429788191944845590604) (lf 122608834625574) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9597722763) (lf 3293523) (lf 891816085010481188) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 123151745286160) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798002144061571270) (lf 918844280247222336) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135043461982748852) (lf 1062960575552520266) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14161436819) (lf 3506553) (lf 107763548586026) (lf 14161436819)) (node (lf 9224227824150620029098) (lf 109961363914776) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12839366271999406604316) (lf 13825343566) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 70926889558077) (lf 118753161674760) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 3959644179) (lf 981874339434151964) (lf 8117540273311982485564) (lf 3959644179)) (node (lf 98531217821732469624815622) (lf 8265069172313467502620) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990819) (lf 882810539720867852) (lf 1990819) (lf 1990819)) (node (lf 141304157634784) (lf 129749620686856) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 1335443) (lf 3506487) (lf 8117333085738890510356) (lf 1335443)) (node (lf 4362346513) (lf 14631329882) (lf 9003074076237361938520) (lf 4362346513)) (node (lf 990904631520952460) (lf 14362771542) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449731119) (lf 1098983323848310826) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887580933094851559428) (lf 3178845) (lf 13556596772) (lf 9887580933094851559428)) (node (lf 6863008549520194945170) (lf 16643981328) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12691900407449987498056) (lf 15033172032) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16577781943) (lf 852063) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516339626117) (lf 3539327) (lf 8117540263416377835562) (lf 99516339626117)) (node (lf 12685107357) (lf 138548666662936) (lf 12685107357) (lf 12685107357)) (node (lf 1135030266232520860) (lf 136354475212896) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224653533) (lf 1098971775351734280) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1286173) (lf 12080930880) (lf 118760409858116) (lf 1286173)) (node (lf 1646665) (lf 102266661453870) (lf 1646665) (lf 1646665)) (node (lf 134156258156740) (lf 105013292859412) (lf 134156258156740) (lf 134156258156740)) (node (lf 3227913) (lf 972854491231846412) (lf 3227913) (lf 3227913)))) (node (node (node (lf 107762072780933) (lf 3522881) (lf 909808495569223700) (lf 107762072780933)) (node (lf 1315106069256880132) (lf 136352529055856) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1071978770998018190) (lf 918834384642506806) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986896947) (lf 12819333180) (lf 7986896947) (lf 7986896947))) (node (node (lf 3154255887) (lf 3260771) (lf 134148204068900) (lf 3154255887)) (node (lf 1499191) (lf 8264843990133075312664) (lf 1499191) (lf 1499191)) (node (lf 9150593986187843141784) (lf 117661166649416) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712130777) (lf 120959097700444) (lf 16712130777) (lf 16712130777))) (node (node (lf 10268893331) (lf 107214866432016) (lf 8117459203021131530290) (lf 10268893331)) (node (lf 11806492703664705601568) (lf 963869286773473308) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 106390194929471084095537184) (lf 1564767) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 974959) (lf 972885277557686280) (lf 974959) (lf 974959))) (node (node (lf 103914386186381) (lf 927841589735833654) (lf 111063962566726) (lf 103914386186381)) (node (lf 14497161414) (lf 136347495432238) (lf 14497161414) (lf 14497161414)) (node (lf 66528037642313) (lf 1004423673115541524) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178773) (lf 8707664920497642422284) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40133852274697) (lf 3195211) (lf 97859890626596) (lf 40133852274697)) (node (lf 15771984011) (lf 102266661453840) (lf 15771984011) (lf 15771984011)) (node (lf 8929206034056095482002) (lf 12482773050) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250681444) (lf 1099000917779185732) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1204243) (lf 3375473) (lf 14496235558) (lf 1204243)) (node (lf 16711590041) (lf 819738699360550936) (lf 16711590041) (lf 16711590041)) (node (lf 8191345281055680184474) (lf 117661435084876) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599019) (lf 1062926485121237000) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330573011789929414664) (lf 819744752580083736) (lf 7748515319844572790844) (lf 10330573011789929414664)) (node (lf 11953940559313576148996) (lf 1134992876326354972) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 942183) (lf 1826824) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 14093533192) (lf 1958079) (lf 1958079))) (node (node (lf 8117414155484147122316) (lf 1135009371618508858) (lf 129755928952906) (lf 8117414155484147122316)) (node (lf 129207314784459) (lf 837769598329110582) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943819) (lf 111057050353700) (lf 16040943819) (lf 16040943819)) (node (lf 3359007) (lf 7969903243938975268876) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 882786895388770324) (lf 77978150488493595035746308)) (node (lf 1564823) (lf 112161125695564) (lf 134155183489116) (lf 1564823)) (node (lf 12249052438445024641036) (lf 963880283500363848) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104127590605) (lf 122609640030246) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476787339) (lf 3473751) (lf 103361072824356) (lf 11476787339)) (node (lf 63225610002451) (lf 13422362640) (lf 63225610002451) (lf 63225610002451)) (node (lf 9076798001593970114710) (lf 1135017065582231616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 14093533247) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182728842672787832836) (lf 3375485) (lf 7969903260431649685546) (lf 10182728842672787832836)) (node (lf 1548349) (lf 7600977376260437671960) (lf 1548349) (lf 1548349)) (node (lf 123709890977997) (lf 9298140911126400680014) (lf 123709890977997) (lf 123709890977997)) (node (lf 68727329235005) (lf 108856349081608) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107389979) (lf 1134996726765027356) (lf 8707854098070271393852) (lf 6107389979)) (node (lf 113812943986823) (lf 123155772080156) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852597349) (lf 9395757068) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 6567707499954620760076) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 8707664924895688933396) (lf 1409359877)) (node (lf 15100813469) (lf 1597552) (lf 15100813469) (lf 15100813469)) (node (lf 1062970472097415308) (lf 16644472952) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 131407344877774) (lf 891810589130145842) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 9887797112474236461060) (lf 3342685) (lf 14496235556) (lf 9887797112474236461060)) (node (lf 8929061901273685835922) (lf 123152819290128) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709622509769) (lf 1008926169741606976) (lf 123709622509769) (lf 123709622509769)) (node (lf 66528440393833) (lf 15838576735) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 810731505810817156) (lf 113260637044803) (lf 990885383489945642) (lf 810731505810817156)) (node (lf 16980091061) (lf 98966515859484) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 138555109113976) (lf 1826911) (lf 1826911)) (node (lf 139104664395965) (lf 990889780730806280) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51131384569883) (lf 1474595) (lf 134153572876356) (lf 51131384569883)) (node (lf 57730333745223) (lf 113261777895470) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 860285395295158292) (lf 7047274567) (lf 7047274567)) (node (lf 3457291) (lf 9395552268) (lf 3457291) (lf 3457291)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 120956211920916) (lf 2617319431)) (node (lf 56628540203047) (lf 98966247243792) (lf 56628540203047) (lf 56628540203047)) (node (lf 12470512453668972421186) (lf 1135007169977516086) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846332147) (lf 1004413780731969604) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154239495) (lf 3211625) (lf 1062947375842476070) (lf 3154239495)) (node (lf 11437512784544503578646) (lf 98966247424024) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 67626206978123) (lf 136352864600136) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249018073) (lf 1099008064269221996) (lf 17249018073) (lf 17249018073))) (node (node (lf 12282159251) (lf 1335312) (lf 909824988243640370) (lf 12282159251)) (node (lf 565315) (lf 1135006072613863452) (lf 565315) (lf 565315)) (node (lf 123709890961569) (lf 105012755791880) (lf 123709890961569) (lf 123709890961569)) (node (lf 2105591) (lf 945864778902454280) (lf 2105591) (lf 2105591))) (node (node (lf 103914654638229) (lf 100066497790006) (lf 13288407110) (lf 103914654638229)) (node (lf 58829979623499) (lf 1008916274136809518) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282196226605860044872) (lf 1098983322371915796) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3326229) (lf 8117414146134136815628) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740205143287027277828) (lf 3375437) (lf 120952453382180) (lf 9740205143287027277828)) (node (lf 1941675) (lf 1474576) (lf 1941675) (lf 1941675)) (node (lf 48934106488855) (lf 1135009369000771642) (lf 48934106488855) (lf 48934106488855)) (node (lf 1675407238955417700) (lf 14966898758) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 5570207763) (lf 3506545) (lf 16375513126) (lf 5570207763)) (node (lf 33539064487979) (lf 837753101091291160) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 136353133035596) (lf 1810525) (lf 1810525)) (node (lf 16846315707) (lf 801722100888010760) (lf 16846315707) (lf 16846315707))) (node (node (lf 119307280507029) (lf 13087473688) (lf 8707746011679214305340) (lf 119307280507029)) (node (lf 125907571875973) (lf 8043681221830785957916) (lf 125907571875973) (lf 125907571875973)) (node (lf 942147) (lf 120952655151112) (lf 942147) (lf 942147)) (node (lf 8658067569) (lf 15838576648) (lf 8658067569) (lf 8658067569))) (node (node (lf 778273) (lf 112155286855744) (lf 8707836091368343273546) (lf 778273)) (node (lf 8043708269824413548682) (lf 900822192135667770) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15772246187) (lf 778276) (lf 15772246187) (lf 15772246187)) (node (lf 3522847) (lf 118756651761676) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3162419) (lf 81370840072212) (lf 1335429)) (node (lf 1318945) (lf 963883583041880142) (lf 972892975212986450) (lf 1318945)) (node (lf 130306960629963) (lf 927853685504589900) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135037413930598604) (lf 846770194809847850) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13624500363) (lf 3277145) (lf 990899676335603748) (lf 13624500363)) (node (lf 11289920813158002606098) (lf 13690830864) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332287348761) (lf 1117004865827602496) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986667575) (lf 14497079384) (lf 7986667575) (lf 7986667575))) (node (node (lf 1243008891726479364) (lf 3506557) (lf 118758665027626) (lf 1243008891726479364)) (node (lf 68723839311901) (lf 113259898847256) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510733389981) (lf 14362214486) (lf 121510733389981) (lf 121510733389981)) (node (lf 139105067245805) (lf 6979633160) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550643867) (lf 1335342) (lf 108864805060676) (lf 12550643867)) (node (lf 127008023109831) (lf 8265105201110486532124) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693637) (lf 945860934504169484) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 666609717644263436) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3277117) (lf 8707709960891962720276) (lf 2483134469)) (node (lf 303139) (lf 1008926174237950042) (lf 303139) (lf 303139)) (node (lf 12322920488879339913230) (lf 119858847940698) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200723052) (lf 990896933328093234) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10537246853) (lf 3440993) (lf 16375513124) (lf 10537246853)) (node (lf 103915996995733) (lf 1135043453861691408) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441666201) (lf 1117015860944044096) (lf 119311441666201) (lf 119311441666201)) (node (lf 66528306077785) (lf 16376389748) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1677910035) (lf 138549404860483) (lf 1098971775352242218) (lf 1677910035)) (node (lf 1564735) (lf 1008892084880785436) (lf 1564735) (lf 1564735)) (node (lf 778319) (lf 9298276029010826690656) (lf 778319) (lf 778319)) (node (lf 9445872513900345000124) (lf 12616957960) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51129237020685) (lf 119858848358490) (lf 9002956971651933814852) (lf 51129237020685)) (node (lf 48933166948361) (lf 138550545711150) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 909832138022010900) (lf 6912794663) (lf 6912794663)) (node (lf 3260685) (lf 1098955282677284876) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4765048839) (lf 3162439) (lf 945837292588253204) (lf 4765048839)) (node (lf 1400875) (lf 10200743952) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222074355730) (lf 112162400469046) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880243) (lf 14966882372) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706439) (lf 3178861) (lf 1062952873400696870) (lf 13892706439)) (node (lf 16577388695) (lf 837768496938434584) (lf 16577388695) (lf 16577388695)) (node (lf 104576584825608357357895706) (lf 9150593976835685220424) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615723) (lf 846753699786227720) (lf 8389615723) (lf 8389615723))) (node (node (lf 14429905047) (lf 119859854393360) (lf 11946229810) (lf 14429905047)) (node (lf 1614019) (lf 8264979100320919928860) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764448) (lf 14965587976) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2056439) (lf 1062958370958917640) (lf 2056439) (lf 2056439))) (node (node (lf 103914386137229) (lf 918836589504331834) (lf 945864780378947654) (lf 103914386137229)) (node (lf 99740291233317385855918146) (lf 13825065006) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8255283307) (lf 122606955348004) (lf 8255283307) (lf 8255283307)) (node (lf 3522841) (lf 7969876222341210996748) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2885787659) (lf 3408207) (lf 972870983906312228) (lf 2885787659)) (node (lf 1941693) (lf 138550545711120) (lf 1941693) (lf 1941693)) (node (lf 135804250415315) (lf 119859250413626) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104933028069) (lf 13557555274) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10134659219) (lf 3277173) (lf 1062970465587003430) (lf 10134659219)) (node (lf 67623924949035) (lf 927825091357048856) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718605901) (lf 9298140910026889052236) (lf 68725718605901) (lf 68725718605901)) (node (lf 9298289549712696230074) (lf 9932275720) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14563877013) (lf 98966986522652) (lf 8117477222917199183932) (lf 14563877013)) (node (lf 8412634141899923931268) (lf 112160655638556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 129755190755336) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 115455700910088) (lf 8658034785) (lf 8658034785))) (node (node (lf 778255) (lf 1597504) (lf 9003074068540780544074) (lf 778255)) (node (lf 1679437) (lf 1135009372759359546) (lf 1679437) (lf 1679437)) (node (lf 62129722712141) (lf 122609640030244) (lf 62129722712141) (lf 62129722712141)) (node (lf 3260709) (lf 134149814779916) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 90117) (lf 3227943) (lf 990868890815528972) (lf 90117)) (node (lf 1564833) (lf 7516741696) (lf 134154512400466) (lf 1564833)) (node (lf 51132458688525) (lf 119858847760448) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788193594314408036) (lf 134155384815652) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033385995) (lf 3195219) (lf 972875381952888868) (lf 5033385995)) (node (lf 61026049810471) (lf 1135009369000722448) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116164807) (lf 9298167921729048674362) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135043461982863540) (lf 990902981514461258) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14161207443) (lf 3424633) (lf 103365502009386) (lf 14161207443)) (node (lf 138001260109995) (lf 1116976278525181976) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057693) (lf 117661569302606) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732019261) (lf 2550431752) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1946378251) (lf 918823944650850332) (lf 129754989428796) (lf 1946378251)) (node (lf 98531217821735768226848834) (lf 113260167282716) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990891) (lf 122604942032908) (lf 1990891) (lf 1990891)) (node (lf 17249050873) (lf 120953259130888) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1204363) (lf 3408183) (lf 1062930883167961108) (lf 1204363)) (node (lf 2214797329) (lf 14362894422) (lf 9003002018643323879512) (lf 2214797329)) (node (lf 130305886822541) (lf 13825900622) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584210991) (lf 12819185706) (lf 7584210991) (lf 7584210991))) (node (node (lf 42333143932939) (lf 3473755) (lf 972886377069330468) (lf 42333143932939)) (node (lf 133602810945683) (lf 14630469648) (lf 133602810945683) (lf 133602810945683)) (node (lf 53332287234073) (lf 1135020364117164096) (lf 53332287234073) (lf 53332287234073)) (node (lf 16577880279) (lf 14764728412) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321931657349) (lf 3441023) (lf 7969939289228668715050) (lf 86321931657349)) (node (lf 12685107381) (lf 123155503644696) (lf 12685107381) (lf 12685107381)) (node (lf 139103053652125) (lf 136354072559706) (lf 139103053652125) (lf 139103053652125)) (node (lf 141304224719085) (lf 990885382684229640) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698111115) (lf 100067639058486) (lf 8117477227315245695044) (lf 14698111115)) (node (lf 8486430125394151096454) (lf 9298167905236374257692) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 1062954524816015372) (lf 16443613413) (lf 16443613413)) (node (lf 3383707) (lf 891789696731217932) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 9002893894868871446548) (lf 10000375941)) (node (lf 1466531) (lf 123158389456992) (lf 1466531) (lf 1466531)) (node (lf 1071978770998051014) (lf 837769590544482358) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8255348851) (lf 891816086688284732) (lf 8255348851) (lf 8255348851))) (node (node (lf 1171471) (lf 3162467) (lf 1062968266563715108) (lf 1171471)) (node (lf 16443154581) (lf 7600761203478323494936) (lf 16443154581) (lf 16443154581)) (node (lf 1008925627905540248) (lf 8265060189303468556360) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872528070710125199448) (lf 1099000918718709842) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 3691175943) (lf 100066497314832) (lf 7969876243231931924530) (lf 3691175943)) (node (lf 1564859) (lf 918833290499686428) (lf 1564859) (lf 1564859)) (node (lf 1843297) (lf 105015306608690) (lf 1843297) (lf 1843297)) (node (lf 1056879) (lf 1098981670956531720) (lf 1056879) (lf 1056879))) (node (node (lf 86322065875085) (lf 138550546030716) (lf 1062957271447568452) (lf 86322065875085)) (node (lf 118760746303684) (lf 524334) (lf 118760746303684) (lf 118760746303684)) (node (lf 62129454243913) (lf 945860935041040404) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457297) (lf 7969795157547918180364) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40133315338247) (lf 3342663) (lf 8707854076080038838292) (lf 40133315338247)) (node (lf 10994736881380117200906) (lf 10469212176) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 981902380672499858) (lf 1135007169977909302) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007157) (lf 107764958167108) (lf 2007157) (lf 2007157))) (node (node (lf 1224996691971784716) (lf 3342701) (lf 1062958370958917670) (lf 1224996691971784716)) (node (lf 2039991) (lf 1008905282778824728) (lf 2039991) (lf 2039991)) (node (lf 138003407855819) (lf 8043708269816829296716) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255266875) (lf 972854491231649800) (lf 8255266875) (lf 8255266875))) (node (node (lf 18143619751945) (lf 136350381572112) (lf 990889781536456754) (lf 18143619751945)) (node (lf 11953940561512800755778) (lf 1008892084880932892) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 876645) (lf 111063492804616) (lf 876645) (lf 876645)) (node (lf 2023647) (lf 111057654333448) (lf 2023647) (lf 2023647))) (node (node (lf 8117288054694580748428) (lf 1008913531397734458) (lf 118760812511306) (lf 8117288054694580748428)) (node (lf 120410416455883) (lf 16643981358) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846266603) (lf 107764957872164) (lf 16846266603) (lf 16846266603)) (node (lf 3473693) (lf 108861046964236) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 155655) (lf 3244331) (lf 1098955282677825548) (lf 155655)) (node (lf 1564827) (lf 13423370312) (lf 134154915053656) (lf 1564827)) (node (lf 59928551661581) (lf 918844287226576968) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788193594314358860) (lf 122609103093798) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 10403029131) (lf 3342675) (lf 12616957988) (lf 10403029131)) (node (lf 1466419) (lf 7516717072) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 13422362688) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 1062972121162809418) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 3539321) (lf 7969876238833885413418) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 7896107267041817853976) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105181121531399715726917660) (lf 136353267253326) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 70926889492541) (lf 120952453365768) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6107127827) (lf 1008895937198424092) (lf 972880880585080892) (lf 6107127827)) (node (lf 98531217821735768159698950) (lf 9298086840443081441308) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8929278100447367282850) (lf 1004410478438940684) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 134148204068872) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 765693307493105684) (lf 7158066364012550996100)) (node (lf 6509830161) (lf 15033720928) (lf 1062970465587101788) (lf 6509830161)) (node (lf 1062962225558880396) (lf 14631207002) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 110620845065368920025317422) (lf 882810542271004722) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9887797105876965343236) (lf 3244381) (lf 972888576092618788) (lf 9887797105876965343236)) (node (lf 8929061901273753084066) (lf 16912449552) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12691792317210438467608) (lf 917568) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577650871) (lf 1826920) (lf 16577650871) (lf 16577650871))) (node (node (lf 6641530511650192507012) (lf 10939293712) (lf 972870984980430890) (lf 6641530511650192507012)) (node (lf 16980091067) (lf 1008889886931681304) (lf 16980091067) (lf 16980091067)) (node (lf 9298167940976811278492) (lf 138553498501216) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224522429) (lf 882803388063301640) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15944730714125) (lf 109964250480712) (lf 120959433146436) (lf 15944730714125)) (node (lf 48933166964805) (lf 12080119854) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 122605478903828) (lf 1892455) (lf 1892455)) (node (lf 3260681) (lf 990868890009763852) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3547567) (lf 8707773011286746021908) (lf 1105927)) (node (lf 1315106069256880132) (lf 138549404860528) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8781650092016033906830) (lf 12214337590) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332403) (lf 12617244732) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301739535) (lf 3309923) (lf 1099008059235991588) (lf 5301739535)) (node (lf 30239992635415) (lf 702645112269930520) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454455960) (lf 119860189937736) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 141303956283609) (lf 1062970471157170268) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10268893319) (lf 10939269136) (lf 8707755013380910923826) (lf 10268893319)) (node (lf 11806492703664705601568) (lf 981883685282988060) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 12987084341976450695200) (lf 115461539487826) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 909407) (lf 1062957271447273480) (lf 909407) (lf 909407))) (node (node (lf 121506572230797) (lf 13087719478) (lf 115462009143366) (lf 121506572230797)) (node (lf 14497161412) (lf 138546787123246) (lf 14497161412) (lf 14497161412)) (node (lf 13282196226605860044900) (lf 105013293416468) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195157) (lf 7231970430594467725324) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9739988966106397196292) (lf 3244363) (lf 103358119854116) (lf 9739988966106397196292)) (node (lf 1053944578863022218) (lf 12080119824) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1761367) (lf 1008908577555349562) (lf 1761367) (lf 1761367)) (node (lf 13724936103172250681444) (lf 909835982755938374) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1543675923) (lf 3441009) (lf 14764703782) (lf 1543675923)) (node (lf 2039961) (lf 7379517368183718068248) (lf 2039961) (lf 2039961)) (node (lf 9224371956933029675162) (lf 119860458373196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 1098955282677071880) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330573015638421454856) (lf 837759151089598488) (lf 7969876248729490063420) (lf 10330573015638421454856)) (node (lf 11953940561512599404548) (lf 7600959364060951412764) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 843843) (lf 115461539381256) (lf 843843) (lf 843843)) (node (lf 9445859000902036996286) (lf 14496235528) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117414157133615890572) (lf 109955995164736) (lf 134153975529546) (lf 8117414157133615890572)) (node (lf 120410282221707) (lf 100067638247478) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943787) (lf 122609103093796) (lf 16040943787) (lf 16040943787)) (node (lf 3440927) (lf 8117477196528920117260) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3457327) (lf 9932406804) (lf 1106053)) (node (lf 1826967) (lf 112163273179212) (lf 15838576744) (lf 1826967)) (node (lf 121509793849541) (lf 1008916279774150728) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980484325) (lf 122610042732582) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624270987) (lf 3490135) (lf 1062952873400696868) (lf 13624270987)) (node (lf 63225878437907) (lf 1008916274136809488) (lf 63225878437907) (lf 63225878437907)) (node (lf 1777753) (lf 13690830912) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 14094426194) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182728842672787832836) (lf 3391869) (lf 909820590197129258) (lf 10182728842672787832836)) (node (lf 35738222026781) (lf 112160387203096) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218715) (lf 9298167932724164952142) (lf 139103322218715) (lf 139103322218715)) (node (lf 68726792364093) (lf 311304) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85232590957988797898440714) (lf 13087703086) (lf 1062952873401057340) (lf 85232590957988797898440714)) (node (lf 127008023060679) (lf 10469900316) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258181) (lf 12818939916) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 7231790286609372577804) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483101701) (lf 3522875) (lf 7231970434992514236436) (lf 2483101701)) (node (lf 15100813465) (lf 16644595832) (lf 15100813465) (lf 15100813465)) (node (lf 1695823) (lf 16912908412) (lf 1695823) (lf 1695823)) (node (lf 62129856946281) (lf 909832140035276850) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10537246859) (lf 3318163) (lf 14764703780) (lf 10537246859)) (node (lf 12685058227) (lf 1117015860944044048) (lf 12685058227) (lf 12685058227)) (node (lf 136904298930391) (lf 1117012562409111616) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528440393817) (lf 15839518828) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 810733704834072708) (lf 1597475) (lf 8707854088174666743850) (lf 810733704834072708)) (node (lf 139100905971869) (lf 85766202310684) (lf 139100905971869) (lf 139100905971869)) (node (lf 794719) (lf 8265123247394833252438) (lf 794719) (lf 794719)) (node (lf 139104127525053) (lf 97863514603528) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 18143888187405) (lf 1474723) (lf 7969939303522319876164) (lf 18143888187405)) (node (lf 48933166964745) (lf 1474606) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 860290892853379092) (lf 7047274535) (lf 7047274535)) (node (lf 3178765) (lf 972854491231862796) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764803079) (lf 3260741) (lf 9932963860) (lf 4764803079)) (node (lf 56628540137479) (lf 83567178874896) (lf 56628540137479) (lf 56628540137479)) (node (lf 12470404365078690807826) (lf 7527172402059630149686) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16443662547) (lf 13153894463) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301723143) (lf 3260777) (lf 882808885621522470) (lf 5301723143)) (node (lf 11437512784544503480342) (lf 83567179055128) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 51133398212635) (lf 138551887888456) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058410315284696) (lf 666609712007053320) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14429642899) (lf 1597456) (lf 115460666966066) (lf 14429642899)) (node (lf 581699) (lf 819740898383806492) (lf 581699) (lf 581699)) (node (lf 141302345474209) (lf 105013292728328) (lf 141302345474209) (lf 141302345474209)) (node (lf 2105583) (lf 972886377069330440) (lf 2105583) (lf 2105583))) (node (node (lf 121506840682645) (lf 1135007172595253302) (lf 129755660517446) (lf 121506840682645)) (node (lf 58829040082955) (lf 1135017065582231598) (lf 58829040082955) (lf 58829040082955)) (node (lf 13282196226605860028488) (lf 14965588004) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3375385) (lf 8707709956493916209164) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1138699) (lf 3391821) (lf 134148203528228) (lf 1138699)) (node (lf 15906349227) (lf 117659824472080) (lf 15906349227) (lf 15906349227)) (node (lf 103367511432038939215151126) (lf 109963645616186) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1675407239156768868) (lf 990900776048754758) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 3422773267) (lf 3539313) (lf 118754235842598) (lf 3422773267)) (node (lf 67624059232307) (lf 9297996766251510611992) (lf 67624059232307) (lf 67624059232307)) (node (lf 53332555817037) (lf 138552156323916) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846250203) (lf 846758097832804360) (lf 16846250203) (lf 16846250203))) (node (node (lf 14563877015) (lf 1116999920173121560) (lf 9002893916859104002108) (lf 14563877015)) (node (lf 125907840311429) (lf 8265042150715703230492) (lf 125907840311429) (lf 125907840311429)) (node (lf 106994141370981130044981282) (lf 6979837960) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 16375513096) (lf 8658067553) (lf 8658067553))) (node (node (lf 221199) (lf 112163272884288) (lf 9002983996548232970314) (lf 221199)) (node (lf 8634004080183119200394) (lf 12483723322) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224444023324234301610) (lf 1826852) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178789) (lf 120955675049996) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3227955) (lf 1062930883167944724) (lf 1597573)) (node (lf 2214830105) (lf 1008919577168183374) (lf 9002984000946279481426) (lf 2214830105)) (node (lf 121509793849485) (lf 13691682892) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 882810541734133802) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 3293529) (lf 107759119400996) (lf 7453250302387237781643)) (node (lf 11289920815357025861650) (lf 981896874993221648) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 66526426882121) (lf 1135019264605519936) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130803) (lf 14496292952) (lf 16712130803) (lf 16712130803))) (node (node (lf 1243008891927830532) (lf 3539325) (lf 120957688315946) (lf 1243008891927830532)) (node (lf 1423172670715281436) (lf 8265069170114444247064) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 139103053766813) (lf 136353804124246) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245789) (lf 129749620146184) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698127515) (lf 1597486) (lf 7969885260326791331908) (lf 14698127515)) (node (lf 118211393151111) (lf 9150548916650155622428) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315693605) (lf 972854491232067596) (lf 7315693605) (lf 7315693605)) (node (lf 3318163) (lf 8707529812508821061644) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 3326269) (lf 7453367392674450538516) (lf 4630618117)) (node (lf 319523) (lf 1008926176385433690) (lf 319523) (lf 319523)) (node (lf 131405532717255) (lf 1135026964945403994) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657395039200723048) (lf 105015306682418) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 112710479093893) (lf 3473761) (lf 972892974139195428) (lf 112710479093893)) (node (lf 134702859460787) (lf 810733705034432536) (lf 134702859460787) (lf 134702859460787)) (node (lf 136904298930377) (lf 1135030259721961536) (lf 136904298930377) (lf 136904298930377)) (node (lf 13872528070710259515496) (lf 1004421478253002834) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1677910023) (lf 89620398407696) (lf 9003074050948594499626) (lf 1677910023)) (node (lf 532543) (lf 819754098697355292) (lf 532543) (lf 532543)) (node (lf 1843423) (lf 1135043453861691504) (lf 1843423) (lf 1843423)) (node (lf 9445872513899808129212) (lf 945859281344233480) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 51131384569877) (lf 123157382692899) (lf 972885278631592004) (lf 51131384569877)) (node (lf 57729259970569) (lf 12214255662) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 1004413777510744084) (lf 16040911047) (lf 16040911047)) (node (lf 3293453) (lf 93467883945996) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355835527) (lf 3211591) (lf 8117540251321749930004) (lf 13355835527)) (node (lf 32438747488267) (lf 1008889885857349648) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605361377491) (lf 8265060179407863906358) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 945863680263340100) (lf 16846315731) (lf 16846315731))) (node (node (lf 113259295359110) (lf 3195245) (lf 13153894438) (lf 113259295359110)) (node (lf 1107989974220161174) (lf 98966247571480) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 121510733439179) (lf 9298167929425630068808) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 882782497342062600) (lf 8389615707) (lf 8389615707))) (node (node (lf 7896026202252887867526) (lf 123156241842192) (lf 129754318340146) (lf 7896026202252887867526)) (node (lf 1630403) (lf 837755300114546716) (lf 1630403) (lf 1630403)) (node (lf 9445746397716005191840) (lf 105014769303560) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2056431) (lf 1098987168514752520) (lf 2056431) (lf 2056431))) (node (node (lf 121506572181645) (lf 927843788759089210) (lf 972886378143219782) (lf 121506572181645)) (node (lf 99739700883462732043010058) (lf 14362001454) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742795) (lf 105015306240036) (lf 7315742795) (lf 7315742795)) (node (lf 3277083) (lf 8117450174931155845132) (lf 3277083) (lf 3277083)))) (node (node (node (lf 5033271307) (lf 3457359) (lf 990885382684229668) (lf 5033271307)) (node (lf 1941645) (lf 900819985864507408) (lf 1941645) (lf 1941645)) (node (lf 119311441748119) (lf 123157785346106) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104933028021) (lf 13556768842) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10403094675) (lf 3309941) (lf 1099008059235991590) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 10201071640) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398229021) (lf 1008918474234003532) (lf 51133398229021) (lf 51133398229021)) (node (lf 2072701) (lf 990873288056143880) (lf 2072701) (lf 2072701))) (node (node (lf 14563942553) (lf 98966516031516) (lf 115461338054716) (lf 14563942553)) (node (lf 1026930679425286276) (lf 7896125283639350624284) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876163) (lf 129757338238984) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 990910671452045320) (lf 8658034753) (lf 8658034753))) (node (node (lf 86441664369572614215221262) (lf 117658683621440) (lf 118761349382226) (lf 86441664369572614215221262)) (node (lf 51132458688581) (lf 109963242963008) (lf 51132458688581) (lf 51132458688581)) (node (lf 68726792478797) (lf 122610042732580) (lf 68726792478797) (lf 68726792478797)) (node (lf 3309861) (lf 8117540246923703418892) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 8707854071681992327180) (lf 155653)) (node (lf 1826977) (lf 136350381572160) (lf 120960775323736) (lf 1826977)) (node (lf 59928551710733) (lf 123157382692928) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429734148749317144652) (lf 122607492284454) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5033517067) (lf 3227987) (lf 990889780730806308) (lf 5033517067)) (node (lf 61026049777679) (lf 112155286831120) (lf 61026049777679) (lf 61026049777679)) (node (lf 118211661586583) (lf 1135009369001164858) (lf 118211661586583) (lf 118211661586583)) (node (lf 1117027414004498612) (lf 1004423676739420234) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12013756563) (lf 3449251) (lf 7969840210036866383914) (lf 12013756563)) (node (lf 138001260044443) (lf 1134990677303099416) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718491165) (lf 119860592590926) (lf 68725718491165) (lf 68725718491165)) (node (lf 70926889558125) (lf 107756703219720) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3959660571) (lf 927831143905607708) (lf 134153036005436) (lf 3959660571)) (node (lf 98530627489893313900199942) (lf 7896134290838605381660) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925315) (lf 860280996711710732) (lf 1925315) (lf 1925315)) (node (lf 17249050849) (lf 1062970465587003400) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335435) (lf 3424567) (lf 7231889370199221420052) (lf 1335435)) (node (lf 4362346521) (lf 14630469667) (lf 1062968266563846232) (lf 4362346521)) (node (lf 130306960629901) (lf 113261778174030) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449960495) (lf 11409285162) (lf 7449960495) (lf 7449960495))) (node (node (lf 15944059559941) (lf 3490139) (lf 108858631045156) (lf 15944059559941)) (node (lf 102816619585683) (lf 15033171984) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526963769369) (lf 14362001472) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577880247) (lf 14967079004) (lf 16577880247) (lf 16577880247))) (node (node (lf 99516339658901) (lf 3473791) (lf 8117513241818613563434) (lf 99516339658901)) (node (lf 103916399665309) (lf 10201464856) (lf 103916399665309) (lf 103916399665309)) (node (lf 1135030266232520908) (lf 138553095848026) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 141304224719069) (lf 93465468026888) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698373275) (lf 102266662314042) (lf 8707773037675025088580) (lf 14698373275)) (node (lf 8486466154191170060422) (lf 1134992876326748188) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676933) (lf 1062972117002059788) (lf 15906676933) (lf 15906676933)) (node (lf 3178761) (lf 909804095509135372) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3473729) (lf 108861583835156) (lf 13221601413)) (node (lf 160531180961796) (lf 1117015865977405536) (lf 160531180961796) (lf 160531180961796)) (node (lf 999912930287337614) (lf 102266795671606) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679251) (lf 909830485197799484) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973579) (lf 3195235) (lf 1098999263142838308) (lf 1140973579)) (node (lf 134702859460757) (lf 85772107743256) (lf 134702859460757) (lf 134702859460757)) (node (lf 1117015867454570648) (lf 918844282663174216) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905775554777) (lf 1062968266563715135) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5838659591) (lf 107214597963792) (lf 7453376416366379712562) (lf 5838659591)) (node (lf 1564855) (lf 927840489754443804) (lf 1564855) (lf 1564855)) (node (lf 12987084341976450695256) (lf 107764958093380) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1056863) (lf 891820483057057800) (lf 1056863) (lf 1056863))) (node (node (lf 103914386186389) (lf 100066497396790) (lf 1098986069003403332) (lf 103914386186389)) (node (lf 13490503876) (lf 123151745286190) (lf 13490503876) (lf 13490503876)) (node (lf 66527500755017) (lf 1004418175557320724) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490065) (lf 8117369110137863028748) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40133852209159) (lf 3490121) (lf 1062930883168501780) (lf 40133852209159)) (node (lf 12550758539) (lf 1134992876326060048) (lf 12550758539) (lf 12550758539)) (node (lf 1089988771729391762) (lf 9298276005921082507318) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867123) (lf 1062957277017636932) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1224996691971784712) (lf 3211631) (lf 13556596774) (lf 1224996691971784712)) (node (lf 1482905) (lf 98966247964696) (lf 1482905) (lf 1482905)) (node (lf 138003407855771) (lf 8265069198701746569292) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255135803) (lf 990868890009567240) (lf 8255135803) (lf 8255135803))) (node (node (lf 48929945329673) (lf 138549404860432) (lf 1062947375842918450) (lf 48929945329673)) (node (lf 11953832472922519257092) (lf 85769423683612) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 942181) (lf 1564680) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 1062960569982205960) (lf 2023615) (lf 2023615))) (node (node (lf 8117414157133615939732) (lf 102265521045562) (lf 120959835799626) (lf 8117414157133615939732)) (node (lf 129206509478091) (lf 16912449582) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726091) (lf 122608700391460) (lf 15906726091) (lf 15906726091)) (node (lf 3490077) (lf 8707754992490189996044) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155659) (lf 3309867) (lf 9003074034455920082956) (lf 155659)) (node (lf 1826971) (lf 13691805772) (lf 14764802140) (lf 1826971)) (node (lf 59929625468941) (lf 927851486481334344) (lf 59929625468941) (lf 59929625468941)) (node (lf 16980484331) (lf 1564710) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476770955) (lf 3359063) (lf 972880879511109668) (lf 11476770955)) (node (lf 32439284424723) (lf 136347495432208) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798002144061571222) (lf 1008916274136809536) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147507) (lf 1098989372571549770) (lf 8121147507) (lf 8121147507))) (node (node (lf 1220629) (lf 3187075) (lf 108863060230186) (lf 1220629)) (node (lf 9224227824150619963546) (lf 8043681219631762702360) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12839492372788972978204) (lf 138552290541646) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 68727329366109) (lf 6979616776) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959644171) (lf 89620667564060) (lf 8707836083671761879100) (lf 3959644171)) (node (lf 118211393167559) (lf 117658213859356) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876069) (lf 891817738975625228) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 666609713080860684) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3391803) (lf 97866467393556) (lf 1089541)) (node (lf 6510092321) (lf 15033983072) (lf 1098999263142936668) (lf 6510092321)) (node (lf 1062970472097464460) (lf 15033860192) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943823) (lf 882803389875388466) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887797112474236461066) (lf 3277149) (lf 1062960569982205988) (lf 9887797112474236461066)) (node (lf 8929043885775664726162) (lf 1008926169741606928) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12691900407449987498008) (lf 16643981376) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 9150697582724241866934) (lf 15838576703) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 702645114753925252) (lf 10939293760) (lf 8707836073776157229098) (lf 702645114753925252)) (node (lf 139100906021021) (lf 1134990677303492632) (lf 139100906021021) (lf 139100906021021)) (node (lf 1135028616763637916) (lf 16643981424) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 139104664527069) (lf 909824986230177800) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 33537051025429) (lf 112162266964044) (lf 13154189380) (lf 33537051025429)) (node (lf 57729259987013) (lf 109963242962990) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 122605478920212) (lf 7449944167) (lf 7449944167)) (node (lf 3293449) (lf 76972793561100) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3178821) (lf 115458653700116) (lf 1006706695)) (node (lf 1315106069256880132) (lf 1135043456478969976) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1728595) (lf 981884780365217846) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 105015977771068) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154239499) (lf 3342691) (lf 909820588183601190) (lf 3154239499)) (node (lf 65424633258023) (lf 9150287705672744402968) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 123158724870216) (lf 1794139) (lf 1794139)) (node (lf 17249018101) (lf 129755190755432) (lf 17249018101) (lf 17249018101))) (node (node (lf 12282175639) (lf 112161125400592) (lf 111062620389426) (lf 12282175639)) (node (lf 1441222253865320480) (lf 1008905283047260188) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 12987084341976450662432) (lf 120959097626716) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 115457138689183988937637950) (lf 1098986069003108360) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121508719730843) (lf 963870386754863158) (lf 118760544075846) (lf 121508719730843)) (node (lf 1663051) (lf 918844280247222318) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040712) (lf 1062954525352886292) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3277077) (lf 103363488743436) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205138888510980100) (lf 3293515) (lf 311332) (lf 9740205138888510980100)) (node (lf 1548459) (lf 109963242962960) (lf 1548459) (lf 1548459)) (node (lf 48934106587207) (lf 102262098100282) (lf 48934106587207) (lf 48934106587207)) (node (lf 1675407239156768882) (lf 13289119814) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 1812111379) (lf 3457393) (lf 852006) (lf 1812111379)) (node (lf 136351657132184) (lf 837753097870065688) (lf 136351657132184) (lf 136351657132184)) (node (lf 9224371956933029609626) (lf 123158993305676) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980598971) (lf 81366276538376) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330573015638421438472) (lf 89620398735384) (lf 8117450201319434911804) (lf 10330573015638421438472)) (node (lf 125907840344261) (lf 109961632350236) (lf 125907840344261) (lf 125907840344261)) (node (lf 843811) (lf 120952453586952) (lf 843811) (lf 843811)) (node (lf 2105473) (lf 14764703752) (lf 2105473) (lf 2105473))) (node (node (lf 270359) (lf 112155286831139) (lf 8117540281008563880010) (lf 270359)) (node (lf 129207314800843) (lf 12215287862) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 516132) (lf 16846250187) (lf 16846250187)) (node (lf 3473695) (lf 8707773006888699510796) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3506479) (lf 972858889278357524) (lf 1138821)) (node (lf 1564815) (lf 1135019267223158860) (lf 16375513192) (lf 1564815)) (node (lf 130305886871749) (lf 109963243290696) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676941) (lf 134155384815654) (lf 15906676941) (lf 15906676941))) (node (node (lf 11476885643) (lf 3178841) (lf 909834881834975268) (lf 11476885643)) (node (lf 11289668611578869858322) (lf 1117002666804314128) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53332287348809) (lf 1008918473160097856) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986896983) (lf 14093639762) (lf 7986896983) (lf 7986896983))) (node (node (lf 1243008891927830546) (lf 3416479) (lf 9002920928561263624234) (lf 1243008891927830546)) (node (lf 68723839311931) (lf 8043699234030272217112) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709890977949) (lf 119861129461846) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658288700) (lf 118753161691144) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361555) (lf 107214597963822) (lf 1098981670956892220) (lf 10537361555)) (node (lf 118210990497927) (lf 136349911810076) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258149) (lf 9396019212) (lf 7047258149) (lf 7047258149)) (node (lf 3260675) (lf 81373255860236) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630585349) (lf 3178813) (lf 103364025614356) (lf 4630585349)) (node (lf 123156108116120) (lf 16913031292) (lf 123156108116120) (lf 123156108116120)) (node (lf 61028197556239) (lf 117659824685142) (lf 61028197556239) (lf 61028197556239)) (node (lf 70926084186217) (lf 12819251250) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 112710479093899) (lf 3375457) (lf 852004) (lf 112710479093899)) (node (lf 12148170901) (lf 1135030259721961488) (lf 12148170901) (lf 12148170901)) (node (lf 123709622509721) (lf 1135026961187029056) (lf 123709622509721) (lf 123709622509721)) (node (lf 66528440295513) (lf 16376127604) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 810733705035423876) (lf 119859854393379) (lf 9003001993354556440618) (lf 810733705035423876)) (node (lf 16980091037) (lf 927827290380156956) (lf 16980091037) (lf 16980091037)) (node (lf 778331) (lf 9298167939321234718810) (lf 778331) (lf 778331)) (node (lf 9445872513900345131228) (lf 1062947375842476040) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 33537319477269) (lf 1474627) (lf 8117513256112264724548) (lf 33537319477269)) (node (lf 57729259986953) (lf 123157382692910) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 1004406080929234964) (lf 7986798663) (lf 7986798663)) (node (lf 3195149) (lf 990868890009780236) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764852231) (lf 3293509) (lf 129752305074196) (lf 4764852231)) (node (lf 10847144907794593103878) (lf 918817891967762448) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12470512451469747699730) (lf 109963377180726) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443662515) (lf 13154902084) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301985295) (lf 3309929) (lf 891816085010481190) (lf 5301985295)) (node (lf 12282388631) (lf 10200924184) (lf 12282388631) (lf 12282388631)) (node (lf 50033349713947) (lf 8265123239698251857992) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056315) (lf 76968229961736) (lf 2056315) (lf 2056315))) (node (node (lf 12282159239) (lf 117660831105040) (lf 118759201898546) (lf 12282159239)) (node (lf 614467) (lf 7379535384781250838556) (lf 614467) (lf 614467)) (node (lf 141302345441441) (lf 12818087944) (lf 141302345441441) (lf 141302345441441)) (node (lf 2105567) (lf 990900775847247880) (lf 2105567) (lf 2105567))) (node (node (lf 121506840682637) (lf 102265520652346) (lf 134153707094086) (lf 121506840682637)) (node (lf 58829979639883) (lf 13690830894) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 105014769303588) (lf 1925227) (lf 1925227)) (node (lf 3424537) (lf 7453367388276404027404) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006739467) (lf 3457357) (lf 909820588183601188) (lf 1006739467)) (node (lf 15906201741) (lf 123157382692880) (lf 15906201741) (lf 15906201741)) (node (lf 103367511432038939215052822) (lf 9298059835337991585850) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104933028083) (lf 1098987173548294214) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570256915) (lf 3178869) (lf 1062968266563715110) (lf 5570256915)) (node (lf 67624059232299) (lf 900803493190172696) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725987057755) (lf 8265105227498765598796) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250171) (lf 882786895388639240) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805780629) (lf 1134996726496591896) (lf 108864268189756) (lf 10805780629)) (node (lf 1026932878649893058) (lf 9150485866255372320796) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892581) (lf 12818645000) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 972892974139195400) (lf 8658067521) (lf 8658067521))) (node (node (lf 188431) (lf 113260637044800) (lf 8707854105766852788298) (lf 188431)) (node (lf 8634058123378647646346) (lf 1008908583192756282) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1941613) (lf 115461539381284) (lf 1941613) (lf 1941613)) (node (lf 3195173) (lf 9396092940) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3309875) (lf 801722100888158228) (lf 1138823)) (node (lf 2214830097) (lf 1008919579315667022) (lf 1098993765584797778) (lf 2214830097)) (node (lf 130305886871693) (lf 1008918478797406284) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584211051) (lf 882798991828877354) (lf 7584211051) (lf 7584211051))) (node (node (lf 1155085) (lf 3342681) (lf 1062957271447273508) (lf 1155085)) (node (lf 102816619602099) (lf 1008918473160097808) (lf 102816619602099) (lf 102816619602099)) (node (lf 48934106505241) (lf 13825065024) (lf 48934106505241) (lf 48934106505241)) (node (lf 16712130791) (lf 14967046232) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321931657363) (lf 3359103) (lf 11409358890) (lf 86321931657363)) (node (lf 1423205656265465914) (lf 927825093638864920) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 139103322218701) (lf 138552827412566) (lf 139103322218701) (lf 139103322218701)) (node (lf 139105067245757) (lf 909820588183601160) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12550627475) (lf 117660831105070) (lf 111063828348996) (lf 12550627475)) (node (lf 127008023044231) (lf 8265123215508996046876) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564549) (lf 972882532268441612) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 76968364376076) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 107762072190996) (lf 2483200005)) (node (lf 352291) (lf 119857707090010) (lf 352291) (lf 352291)) (node (lf 113813078204559) (lf 123157382824032) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657395039200706664) (lf 1062954527366152242) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13758472325) (lf 3490145) (lf 990907372917112868) (lf 13758472325)) (node (lf 134702322573461) (lf 6862891440528599253016) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709622395033) (lf 138546787516480) (lf 123709622395033) (lf 123709622395033)) (node (lf 13872528070710259515480) (lf 990907379560972370) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 3691192343) (lf 89620666875920) (lf 103366038880306) (lf 3691192343)) (node (lf 516155) (lf 837768497206870044) (lf 516155) (lf 516155)) (node (lf 1827035) (lf 105012756471820) (lf 1827035) (lf 1827035)) (node (lf 9335178535360133824700) (lf 972880879511109640) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 51131384569869) (lf 123157382692931) (lf 8707836088069808390212) (lf 51131384569869)) (node (lf 57730333745161) (lf 1008906378532012078) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781959) (lf 12819005460) (lf 16577781959) (lf 16577781959)) (node (lf 3326221) (lf 7969759128750899150860) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355901063) (lf 3227975) (lf 972858890352525332) (lf 13355901063)) (node (lf 58827831894059) (lf 98966515712016) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410953375891) (lf 9298077847537477845046) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315699) (lf 1004418178778546244) (lf 16846315699) (lf 16846315699))) (node (node (lf 9346855575561) (lf 3244397) (lf 1062957271447273510) (lf 9346855575561)) (node (lf 1499317) (lf 900818891721736216) (lf 1499317) (lf 1499317)) (node (lf 138003542139091) (lf 1135017065582559304) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615675) (lf 891789696731021320) (lf 8389615675) (lf 8389615675))) (node (node (lf 1253401) (lf 10939662352) (lf 134152364916786) (lf 1253401)) (node (lf 1663171) (lf 9150422815860589019164) (lf 1663171) (lf 1663171)) (node (lf 1153045214564941984) (lf 122606955347976) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056415) (lf 13556596744) (lf 2056415) (lf 2056415))) (node (node (lf 121508719730837) (lf 13087752250) (lf 9002983994349209714758) (lf 121508719730837)) (node (lf 99740291179273090748661770) (lf 14630469678) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742763) (lf 97862910623780) (lf 7315742763) (lf 7315742763)) (node (lf 3375389) (lf 882782499758440460) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2885804043) (lf 3490127) (lf 1098971775351734308) (lf 2885804043)) (node (lf 15906349197) (lf 1008906378532012048) (lf 15906349197) (lf 15906349197)) (node (lf 135804250415303) (lf 12483166266) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664461493) (lf 14966931530) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013707411) (lf 3342709) (lf 97867943788586) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 981868287690801176) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605853) (lf 9298167931624653324364) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084845) (lf 81370839941128) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 972865490711134356) (lf 819744752848519196) (lf 118759872987196) (lf 972865490711134356)) (node (lf 1026932878448541828) (lf 8043699236229295472668) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876131) (lf 134153237331976) (lf 1876131) (lf 1876131)) (node (lf 8657969249) (lf 118754235842568) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319067) (lf 119857706909760) (lf 120960372670546) (lf 1319067)) (node (lf 59928551710789) (lf 112162266251328) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930661) (lf 12818645028) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326245) (lf 972854492306014220) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 548869) (lf 3326247) (lf 9003001976861882023948) (lf 548869)) (node (lf 1269911) (lf 138549404860480) (lf 14496366680) (lf 1269911)) (node (lf 59929625468997) (lf 12080513088) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429788193594314408012) (lf 122608700391462) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 80396297311661228071944203) (lf 3277139) (lf 882808885621522468) (lf 80396297311661228071944203)) (node (lf 11142328850567594852366) (lf 524304) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804116066455) (lf 9298276008120105762874) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980596) (lf 111063493050442) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14161240211) (lf 3473785) (lf 8117414162626811232298) (lf 14161240211)) (node (lf 7010609527555859234970) (lf 7527172385566955733016) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12839492374438441861196) (lf 123159127523406) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 70926889558109) (lf 294920) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 6107144219) (lf 13087506460) (lf 945859282820808764) (lf 6107144219)) (node (lf 98531217785703672605851654) (lf 8043708243428550230044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990851) (lf 860285394758287372) (lf 1990851) (lf 1990851)) (node (lf 17249018081) (lf 1098999263142838280) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597579) (lf 3473719) (lf 93468420816916) (lf 1597579)) (node (lf 6509830169) (lf 14631067738) (lf 1098997064119681112) (lf 6509830169)) (node (lf 1062970472097464516) (lf 1135020367875637326) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449927727) (lf 14966669354) (lf 7449927727) (lf 7449927727))) (node (node (lf 42333143965709) (lf 3539291) (lf 1062958370958917668) (lf 42333143965709)) (node (lf 133603213598867) (lf 917520) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526426767385) (lf 14630469696) (lf 66526426767385) (lf 66526426767385)) (node (lf 16577781975) (lf 1564776) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516071190661) (lf 3506559) (lf 945849387216158762) (lf 99516071190661)) (node (lf 139100906021045) (lf 136349643374616) (lf 139100906021045) (lf 139100906021045)) (node (lf 1008927827197264028) (lf 15033303136) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 141304224719037) (lf 1062942977795899400) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8043618171440365453450) (lf 102266661527610) (lf 115461874925636) (lf 8043618171440365453450)) (node (lf 8486466157489704943750) (lf 9298275991627431346204) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443547845) (lf 1098983321835044876) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 9395535884) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3506497) (lf 111060607123476) (lf 13221666949)) (node (lf 160535408844834) (lf 1135030262339436640) (lf 160535408844834) (lf 160535408844834)) (node (lf 1071978770998050958) (lf 900819985864589366) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679219) (lf 12616982588) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973575) (lf 3228003) (lf 129749620686884) (lf 1140973575)) (node (lf 1098981675319574676) (lf 7895909108658213191704) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1117012018962432152) (lf 9150503904843137646664) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712130805) (lf 1099000919121363032) (lf 16712130805) (lf 16712130805))) (node (node (lf 5838921751) (lf 102265520603152) (lf 108863597101106) (lf 5838921751)) (node (lf 1441187619047702560) (lf 12080873500) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 12986944728738600517664) (lf 1826879) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1007727) (lf 13153894408) (lf 1007727) (lf 1007727))) (node (node (lf 121506572230805) (lf 918834390481076278) (lf 9003074065242245660740) (lf 121506572230805)) (node (lf 118760746303684) (lf 7516717102) (lf 118760746303684) (lf 118760746303684)) (node (lf 66528037642341) (lf 990896931314827284) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522833) (lf 801717706465624076) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13745036271621) (lf 3162443) (lf 9003074038853966594068) (lf 13745036271621)) (node (lf 15772115115) (lf 376848) (lf 15772115115) (lf 15772115115)) (node (lf 1089990970752647314) (lf 900822184887844922) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727597867109) (lf 1062972120760156228) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1224996691971768328) (lf 3285391) (lf 14093533222) (lf 1224996691971768328)) (node (lf 2039989) (lf 1135006072345427992) (lf 2039989) (lf 2039989)) (node (lf 9224371956933029675210) (lf 9298086866831360507980) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599027) (lf 76972793364488) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330573015638421454868) (lf 107214464548888) (lf 107764756545596) (lf 10330573015638421454868)) (node (lf 97926681079912863791333380) (lf 1116978477548437532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 778248) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 1098989367538040840) (lf 1958111) (lf 1958111))) (node (node (lf 8117414157133615939724) (lf 107214866874426) (lf 13556842570) (lf 8117414157133615939724)) (node (lf 113813212455051) (lf 1117015860944044078) (lf 113813212455051) (lf 113813212455051)) (node (lf 15906726059) (lf 111063492804644) (lf 15906726059) (lf 15906726059)) (node (lf 3522845) (lf 111060070252556) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548875) (lf 3326251) (lf 846758097832935444) (lf 548875)) (node (lf 1237135) (lf 963882481382768716) (lf 129757136912476) (lf 1237135)) (node (lf 12249124504285601153092) (lf 13423247432) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906726093) (lf 1826854) (lf 15906726093) (lf 15906726093))) (node (node (lf 13624254603) (lf 3424599) (lf 990895278289027108) (lf 13624254603)) (node (lf 63225878470707) (lf 138546787123216) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798002144061472918) (lf 1117002666804314176) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147495) (lf 1099000918181838922) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944596496403) (lf 3219847) (lf 111062083518506) (lf 15944596496403)) (node (lf 9224227823600260169882) (lf 9298059816646293913624) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12839492374438441746460) (lf 8265123242996786741326) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 68727329366077) (lf 129749620129800) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107127819) (lf 107212853608476) (lf 990895279094595644) (lf 6107127819)) (node (lf 127007486189767) (lf 119857237147676) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315726437) (lf 909832137485139980) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 666609713215078412) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3440955) (lf 7969795161945964691476) (lf 872488965)) (node (lf 10805813401) (lf 1335408) (lf 1099008059235991656) (lf 10805813401)) (node (lf 8707854107422429315212) (lf 1474672) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911055) (lf 1004410480989077554) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887797112474035109892) (lf 3293533) (lf 14093533220) (lf 9887797112474035109892)) (node (lf 8929061900174174208146) (lf 1135026961187029008) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12691900407449987383320) (lf 16912449600) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2039929) (lf 15839256684) (lf 2039929) (lf 2039929))) (node (node (lf 810733705035423890) (lf 112161125400643) (lf 9002983978956046925866) (lf 810733705035423890)) (node (lf 12685058205) (lf 9298275989428408090648) (lf 12685058205) (lf 12685058205)) (node (lf 1135030266232406172) (lf 16912449648) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 139104664527037) (lf 11945787400) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 51129237069837) (lf 113261778591822) (lf 129755526299716) (lf 51129237069837)) (node (lf 40136939708425) (lf 112162266251310) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 860280997248581652) (lf 7986815079) (lf 7986815079)) (node (lf 3326217) (lf 1062926485121433612) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3195205) (lf 118757188632596) (lf 1543577607)) (node (lf 30239724199943) (lf 702645106632753168) (lf 30239724199943) (lf 30239724199943)) (node (lf 63227757748243) (lf 1008906378532094006) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577896691) (lf 909834883244310596) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301723147) (lf 3178857) (lf 11945787430) (lf 5301723147)) (node (lf 65424633159703) (lf 9297861658262689251352) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398278219) (lf 13422690376) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712114393) (lf 134153237332072) (lf 16712114393) (lf 16712114393))) (node (node (lf 14429659287) (lf 113260637044752) (lf 7969903264829696196658) (lf 14429659287)) (node (lf 1597507) (lf 98966516400156) (lf 1597507) (lf 1597507)) (node (lf 141302345474265) (lf 12818645087) (lf 141302345474265) (lf 141302345474265)) (node (lf 2105595) (lf 13288128520) (lf 2105595) (lf 2105595))) (node (node (lf 88521223348365) (lf 981891933365026870) (lf 120959567364166) (lf 88521223348365)) (node (lf 50033081294923) (lf 13422362670) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196222757368004680) (lf 1062972117538930708) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3293461) (lf 7969840193544191967244) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740205143286557491204) (lf 3342667) (lf 118753161691172) (lf 9740205143286557491204)) (node (lf 1400973) (lf 112162266251280) (lf 1400973) (lf 1400973)) (node (lf 65426915254343) (lf 1116994970222854202) (lf 65426915254343) (lf 65426915254343)) (node (lf 1675405039932162148) (lf 13288333382) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 3422724115) (lf 3482023) (lf 15838576678) (lf 3422724115)) (node (lf 1531963) (lf 102264782405656) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 13691125836) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315739) (lf 765693303332175880) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268893333) (lf 927848735823216664) (lf 882808888037507132) (lf 10268893333)) (node (lf 112713432342661) (lf 7896107269240841109532) (lf 112713432342661) (lf 112713432342661)) (node (lf 942187) (lf 120959097602056) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 851976) (lf 8658067577) (lf 8658067577))) (node (node (lf 270351) (lf 112161125400640) (lf 972888577166475338) (lf 270351)) (node (lf 8634058124478226456770) (lf 102266661503034) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846250155) (lf 1564708) (lf 16846250155) (lf 16846250155)) (node (lf 3490079) (lf 115458116829196) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3522863) (lf 990873288056274964) (lf 1204357)) (node (lf 8191210140627507527822) (lf 13826023502) (lf 134156257230956) (lf 8191210140627507527822)) (node (lf 112713566560397) (lf 1135017069340753992) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484301) (lf 860285396771553322) (lf 16980484301) (lf 16980484301))) (node (node (lf 13624369291) (lf 3211609) (lf 13153894436) (lf 13624369291)) (node (lf 11289920815357227327522) (lf 1135017065582231568) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 66526963769431) (lf 112157702848576) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986896951) (lf 14966997074) (lf 7986896951) (lf 7986896951))) (node (node (lf 1243006692703223812) (lf 3441021) (lf 115460130095146) (lf 1243006692703223812)) (node (lf 68723570860061) (lf 8265060162915189489688) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766861) (lf 123159664394326) (lf 139103053766861) (lf 139103053766861)) (node (lf 114852675792889672121417788) (lf 120952453382152) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361547) (lf 107214866432046) (lf 9003074060844199149628) (lf 10537361547)) (node (lf 127007083520135) (lf 138548935098396) (lf 127007083520135) (lf 127007083520135)) (node (lf 7852630117) (lf 14966423564) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 7969660049559096819724) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 3244349) (lf 7969840197942238478356) (lf 1409392645)) (node (lf 1335331) (lf 981902379597906006) (lf 1335331) (lf 1335331)) (node (lf 12322920488879339945998) (lf 1135024765922148438) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657386792662171752) (lf 11946156082) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13758472331) (lf 3408225) (lf 15838576676) (lf 13758472331)) (node (lf 16443154611) (lf 138546787516432) (lf 16443154611) (lf 16443154611)) (node (lf 136903762043081) (lf 123152819290176) (lf 136903762043081) (lf 136903762043081)) (node (lf 70926621122665) (lf 16375513183) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1237015) (lf 123156241842243) (lf 1062942977796407338) (lf 1237015)) (node (lf 1135011022429913244) (lf 10469359644) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 778327) (lf 1117015860944175200) (lf 778327) (lf 778327)) (node (lf 9445872513900345131196) (lf 882808885621522440) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 33537050976269) (lf 1597620) (lf 8707809066472044118084) (lf 33537050976269)) (node (lf 57730333745221) (lf 12080513070) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798631) (lf 882810540257738772) (lf 7986798631) (lf 7986798631)) (node (lf 3244301) (lf 1062926485121449996) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617434119) (lf 3342661) (lf 134150351650836) (lf 2617434119)) (node (lf 10847144912192639614982) (lf 927825091356721168) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12470512453668770955282) (lf 7896107283534492270646) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880275) (lf 13154115652) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706443) (lf 3342697) (lf 12616957990) (lf 13892706443)) (node (lf 16577388723) (lf 1008889885857529880) (lf 16577388723) (lf 16577388723)) (node (lf 104576584825608357357961242) (lf 1008916275210747976) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615731) (lf 801717702841434120) (lf 8389615731) (lf 8389615731))) (node (node (lf 14429642887) (lf 119857706909712) (lf 120958225186866) (lf 14429642887)) (node (lf 680003) (lf 102265050841116) (lf 680003) (lf 680003)) (node (lf 1153045214564942040) (lf 14965571592) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105535) (lf 108858631045128) (lf 2105535) (lf 2105535))) (node (node (lf 121508719763613) (lf 900827140340645946) (lf 7969939304621831503942) (lf 121508719763613)) (node (lf 50033081278475) (lf 1008918473160097838) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449976939) (lf 93464864047140) (lf 7449976939) (lf 7449976939)) (node (lf 3490073) (lf 107761535320076) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1812045835) (lf 3359055) (lf 11408850980) (lf 1812045835)) (node (lf 1548429) (lf 12080513040) (lf 1548429) (lf 1548429)) (node (lf 119311441748167) (lf 112162668904506) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664576181) (lf 1099000917913403462) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5570453523) (lf 3195253) (lf 120953259130918) (lf 5570453523)) (node (lf 32439015923739) (lf 918817891968090136) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555816989) (lf 8265123241897275113548) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846119099) (lf 909808493555515400) (lf 16846119099) (lf 16846119099))) (node (node (lf 119307817394325) (lf 98966515769372) (lf 111063291478076) (lf 119307817394325)) (node (lf 918844288368394372) (lf 9298059818845317169180) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925349) (lf 6980100104) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 990907372917112840) (lf 8658034801) (lf 8658034801))) (node (node (lf 778263) (lf 1335360) (lf 1062960569982451786) (lf 778263)) (node (lf 8634058124478159274122) (lf 102266661896250) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930667) (lf 115455096930340) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227941) (lf 129751768203276) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3326259) (lf 9932423188) (lf 1204359)) (node (lf 4362346525) (lf 113260637323342) (lf 990910672257384536) (lf 4362346525)) (node (lf 130306960629957) (lf 112162266546252) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211047) (lf 1004410480452206634) (lf 7584211047) (lf 7584211047))) (node (node (lf 15944059559947) (lf 3359067) (lf 909835981346619428) (lf 15944059559947)) (node (lf 102816485367955) (lf 1135019264605519888) (lf 102816485367955) (lf 102816485367955)) (node (lf 66526426882073) (lf 1008919572671742016) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130775) (lf 14764703807) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516071190675) (lf 3383707) (lf 129753781469226) (lf 99516071190675)) (node (lf 1423205656064114716) (lf 117657945423896) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 123709890863261) (lf 123159932829786) (lf 123709890863261) (lf 123709890863261)) (node (lf 139105067180253) (lf 11408850952) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14698111123) (lf 119859854393390) (lf 7748542345840383574084) (lf 14698111123)) (node (lf 8486466157489772093634) (lf 9298140883638609985564) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852564517) (lf 990896930777956364) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 846753699786424332) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 8117450179329202356244) (lf 4630683653)) (node (lf 417827) (lf 119859854573658) (lf 417827) (lf 417827)) (node (lf 131405532717199) (lf 1135030263480287328) (lf 131405532717199) (lf 131405532717199)) (node (lf 1990771) (lf 1099000916571226162) (lf 1990771) (lf 1990771))) (node (node (lf 13758603405) (lf 3514795) (lf 990910671452045348) (lf 13758603405)) (node (lf 12685058197) (lf 702645109048705048) (lf 12685058197) (lf 12685058197)) (node (lf 136904298930329) (lf 1135043453861691456) (lf 136904298930329) (lf 136904298930329)) (node (lf 13872496543863466164312) (lf 115461539561554) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5838675991) (lf 12080930832) (lf 7453367409167124955186) (lf 5838675991)) (node (lf 516151) (lf 98966516006940) (lf 516151) (lf 516151)) (node (lf 1827031) (lf 14965792806) (lf 1827031) (lf 1827031)) (node (lf 9445872510601273245884) (lf 990895278289027080) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 85837127663781805736280084) (lf 123158390014048) (lf 990899677141106756) (lf 85837127663781805736280084)) (node (lf 12101532535098123534344) (lf 12482723886) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 135255904018630) (lf 9932890132) (lf 135255904018630) (lf 135255904018630)) (node (lf 3375377) (lf 8707628891700623392780) (lf 3375377) (lf 3375377)))) (node (node (node (lf 108861718642823) (lf 3260743) (lf 8707836061681529323540) (lf 108861718642823)) (node (lf 10994736881380318601250) (lf 837755296490422288) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 133605092909203) (lf 117659958689846) (lf 133605092909203) (lf 133605092909203)) (node (lf 16309182643) (lf 1004421477313478724) (lf 16309182643) (lf 16309182643))) (node (node (lf 18143082815497) (lf 3260781) (lf 1098986069003108390) (lf 18143082815497)) (node (lf 12282405017) (lf 12080840728) (lf 12282405017) (lf 12282405017)) (node (lf 138003542139083) (lf 9298276015816687157320) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255332443) (lf 909804095508938760) (lf 8255332443) (lf 8255332443))) (node (node (lf 13745439023113) (lf 7516741648) (lf 8117540267814424346674) (lf 13745439023113)) (node (lf 1728707) (lf 900805692213428252) (lf 1728707) (lf 1728707)) (node (lf 1153045214564909216) (lf 105015977410568) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2056383) (lf 972888576092618760) (lf 2056383) (lf 2056383))) (node (node (lf 121508719730829) (lf 981886984287633466) (lf 1098987168515031110) (lf 121508719730829)) (node (lf 99740291233316286277107722) (lf 15033172014) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7181262891) (lf 105015977410596) (lf 7181262891) (lf 7181262891)) (node (lf 3391773) (lf 8707745985290935238668) (lf 3391773) (lf 3391773)))) (node (node (node (lf 5033287691) (lf 3539279) (lf 909824986230177828) (lf 5033287691)) (node (lf 129754989936780) (lf 102258876825616) (lf 129754989936780) (lf 129754989936780)) (node (lf 119311441649815) (lf 136351925076026) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135043461982863588) (lf 945866985240674378) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161191059) (lf 3252619) (lf 7231970447087142141994) (lf 14161191059)) (node (lf 103916399648939) (lf 1008889885857677336) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057741) (lf 1135019264605814860) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727732084797) (lf 1062930883167813640) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1269787) (lf 837759151358033948) (lf 120958896275516) (lf 1269787)) (node (lf 1630279) (lf 8265060165114212745244) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 860268902083624972) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 1062968266563715080) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319063) (lf 123156241842240) (lf 14093713490) (lf 1319063)) (node (lf 42336231399437) (lf 113261777895488) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722662989) (lf 129755190755364) (lf 62129722662989) (lf 62129722662989)) (node (lf 3162407) (lf 8707836057283482812428) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p38827 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xda61a88368a6ef14cc3c08548a6eb1bac28d873888cb0d7c2325373843e0c4c9b8c185037d1f9e42587e6a6c308b49b0536f8dda0c222a6c5330a994db645c8903920a240a9b5cf411dce06dc77e4ed99db24dac0dd81bd1da54dae77d81b71dc93b667798ed903723cfa9b4c7510eb21cd29b3c351007e045c405836888cb197c2325365832e02cc0f053638a7e1a9c1c9848e88cb042423253618a661e042a492e506954d7e1ae85f10b154a7e022929e86170d0c185480f907a203a1bec41306f94d7607f8466a6b714fc29d84c4a6b314f429f8460853308fc14c5357972a31fc1898caca6ab0d7c07f8464a6a71bb4185535186be1192943c06f11ab23543d6c8b30f5920469438810a69f0324144534d8b6e1924166857304ae1e7c466430d86860c328edc3430dda0c328ddc19903cd466e2c985ce86cb0d441b24fed847a01e41314feb9fd646ec1da919a9fd70eec1d791da9fbf3fac7ef8fdb07fa40127efcfeb1fda0fec7ef534b8776164c1b44fed88023fae7f68feb080e3f529a4c7710e294d1e0a7848ca4cf0d542ef9267267d470620183ff23814d1601d933ca68707f4103817ca6830d0c328865506114cfe11e808504c54cf62cc836aa677102c2cc85dd06a208f403c803b04c620241b548559166215299cc0f1007a4a6499bd291022d1f3e45987cea66b1cc4341480b90ae1f4641e87d0900715fc2c086f88f8708ac3be85330c460d0406482ef116a22ec48f88ef0fd2204448e87c311da4ccc14480e301ca18e431d82590b66014403c802f0bba163c131880d101622cc47f8799118e200c008857304ae050434b81fb0e9a05fc36a830ca667188c1a080c9050d0d263ba8348a66314cc3be854aa65f165c996c03304914cae2cb870f0c114ca62cd85dd047a01e495c8261264f49f43f95325a60e1e0c3b5532386b6150429f83a6a643059408b531f810a098240cc90d10314c7698e91af0b3a485a98ec5970b3246c298dc10908d10b4619f82d0a6331e9c42752e386764b8a98bc03506cd43f611e823f21f94c568d4840724094c4e8d4840b1fe14c4604783f0a61f066c0cb83f0a61b1174682530b907e4c2648f88108fbf22dc48a87dea60f1ba4373858aa60b17a43185303811e0fca980d301235e4bd48ce5301a6020ffc1fe8ff6a60347a42058fe6a5ff3d1c97ecf7107fa3d7297dc1f301c54be6375851b0e754bde0c384d8a5eb10141fe8fd6a5e7023c1fa52f18a364bbe19a873ca5db3d1c7b8840b1dc14bae97591af08123fda975c407081a3f5a974cff3241e102c8d552e78a6608b4971854b25cb211c45ec8bf11794b8e116834ca5c31b940c882faa5bf14f41a186f70ed507ae327858b0d3a1a120f4c1e903fa07aa95ec573257a182296ec0ef0231092e2ca824aa5b716e402c8388a5b3092496bc06d25ab1fd43d3c90f0f4d4b4e0ae806ea5a306a4967c4cd259b1bec29652cb84721fcc12552c984924b1e2b192c591ba1fda961c04303b60302960c70d081a182295fc78d10994af646c890d11854aee3868670848f08e412352b9847200e412652b78bb6181295ac5dd0c094ace1b386092563214446ec8ff11b94abe3878670a55b06a409652a98bf21732404d2a910111e6e42a879b25571fec12447978f2e23e4338486790ce4aa6486884ca54f06e405752a590ce24343f952a38b3a00fc1b552a18b0e15e494fc42106f94a7632e86f7055d4a6e0788118a533167c12652978d5605642465295844207ec2a487e9123e22d2949c11925231fe43e6c8e70f994a3e0578867121a1eca946c13f0d2205ac945c6c124df1f5c45f89088c170cfc09e869305a61b04410891f120104d637584ea825f04d400b812e8abf14ec2af460786ba49ba2b1c60b0ac6181a940c5db08021822937c5f101320fca920c6f506111ffe07d80f9042d1cfe2e792810ffd0dde1ac83768e7b1cf43a7873e900f090c15e9240800f001c001926e888f1504223479f8f3e201a430c8b310c149869308808a5131d3431d891d250f247c4745285921a219a42cc35906f91e363c68858a5072164940c90d119d21d64778874a4ff108c85b525d86b2497283ac5dd0bb641d293ec90d101149ee42d8868a4d317749345279829e085a93bc8cf11ea49c2443c797110d49d62d88386a4e7107c1be48d18b9e1e463c888d0a4e3173c2b4866890b71e4442d526f8bb60f72936c26f20ed49ae43588ff11090dee1ac837aa4d32364304526787ba21b440652658c12498e4339261921a236292fc7710c7520064878800a4bb169c1be525b805e3e9a92cc0fd026521b63cd886ca4af1ddc35e5255921a1ffa40dc81b24a723fc40552518b66173a927c0ff0265493645d924b91de1f0a924c15302ae00aa0aac15502a200aa0a4c14b029200aa923c6eb033613aa922c0c901c91e8e415891f12210d2e19d834a8f43188c3be8535019208ac2a588b511761e8c3d0889f0f8623b426c80e3080a18e2921c09104d51a2615a80fd05591a0e34485790d05490607e8655055948fe0ff820703cd48f60cb819b07e948ee3ab8755038e074c10b5239840208240f34f53875a0eec1db8f52849308e412452378eae1d3c0cc830aa46301149185235808604ca7c6d233246a00bc0198f8ca46b48cc77680391da548ce0188037007a3b52918c41706f9) (ReplayFast.packedGroup 6 0x4e2c0b553ff879a10da9fec04506ed4fee0f993dca7f31ff442b53f780d2128c07393f5a49a15329f9d3090f7d4fc637283cf09b14fbe119855aa7db035421c53eb843e140c9d853e98dee13ba9f3d24b01c54f9634c814708e94ebe31093aea7c7032c21c83b50c754f8606493dca7bf010c06053dd86964edc07153db8c464eec9d3863892371f9c48d53d9832213629ebc201041e05f29a2d3450a954bee97d81c0a7ab16941ba53d3827e05aa9e8c2310a4215729e7c2310a3e15729e6c19b09d94f2e3108436a793061c27e86db09b14f1e2cd9393278b4b1430453c391e218ea9e0c1a50dee13b29dfc38d0889229e3b0848e8c7b1f6445346378c7a1d0c31b53bd8442152a9ddc21f27731dfc1a553b78f8a211a9dac78106954ece45e8814a7631e041a592e50a954ebe0658436a75b09e413b8430a75723b431d47df83821f7c2a553a98dd613b29d3c84911e54e9611984bd0abd4e8e9ce854ca7431f5c423539f8a964e7645e88f0a5d74bac072539b90ee1efa9c1c62905114d3e4438852a69b1b6c26b534b87fe425a9a2c71711ce22da99ed395249a039299cc80f0fd94c8646288b4a63f1e643f5531783f6232297bc0e30c724bae3e388f2a5d316749c152e7871a123a96ec0cb01c94b660c1878aa583042432f82aea577004c00f8132a5671c542cb87168f870d0c3e152958a664a5294cc351256549c62c892708f4313cc3d0528d84764d3293bc03325b149d624f928ca4cf164493b524580624c828e0c597257524a62cf92ae924f165c960492586764b9a491d2eb25d1248620291c0923f102c9a2491d806a4d2a48ac08524cd0df61ae837c92270d049a7434986760d22487c239267124361a8933c920b0d4498b48ff8bbe4c7a47cc53525ed23be1a99274917f00f494c48b38b3e0922125c2390495229601f92dc852b08fc14a4245847209121a6c33b06990a1e1a0828684bf08f412f4263847a098a130c23d04c10f861aa83e0909708a4922454b8a66152a1c1c35307050e261a9838885a70cfc16942578476095a12ac23b04a90a261a0828887bb0d541ee429b847e0a6a14bc23f052d0d1e19d834686cf0d441b3436386a20d8a1b5c35106d511561ab8454870b0d4c1c2438786a60e1a1c5c353071511461ab845088b30d5c22c445386ae114a26cc53509b110de29c84368fb7212c3ed484990962122419c84b1065205e42588168fb3212c3ec47c790961f1a0fdc8bf03f51f9645f87e490fb22fc43e4865917e22923e2c8bf0f8920f645f88648faf22fc3eb4011907a004241dc83d10751ff641e87fc8f7b20f43de47af907a1eba40fc83d103d1e664598798915f22cc457489b9166226a3ddc8b30f7522264598888810f23bc04348ed91de23b243dc8ef10f5204e4778812911f241444748e7922a244a450c915114121ce48a8872905b245441648c5923e23123cec91f0f39227e48f889e911b247c4464877923e21da415c91f1055208648f88208327239c0c948e591ce23e2456c8e71159226647388989073239c41c48ab91fe22aa435c8ff10d520de47f88368f6f23fc3db462b921e18aa44bc90f112d1fbe48687ee8f1724343c54881921a22023a6c9250e992336494874c919724843a648c9924e1d32463c9230e99231648e874c8c5723943154573919215ca461c8c70ae51fc646285728fdf230c2b947ed919a15ca3f5c8cb0ae507ee3f781fa8fd31fb40fd47db8fe207ea3d8c7eb03f51e763f481fa83271f6c0c940878f62021a008c79d00211e663cc80108f2b1e5400847938f2600423c7c78f00211e2e3c58010a73310c41fa424d8472165c1265397808e216217dc33d05f50bf619e82fc89af14d426b44738a6e11ca23ac53708e910e629c843887b70d541ed43df86aa0f7a1ecc35507b1115e1ab84568a9314cc2a445458a6615122a3c5330a8d49ce1ac9272a6f714f49bd5377845a4dda9b7c34326dd04d629e8134a53f0d6494f53478a7e4d1a9afc24126bd4d4e1a19352a6bb0d7c9ae539584564cc2971c78125c54cfe2ef933ea61f0d74987531186ba4c4298dc65f26354bce1ae92f2a5470d4495153938b364ae294ec24325394b8619e92e0a6070d7498152db86a64b6a950c045254149061a19240a48f146c923444b8a82112a918c35d24610de61ac837889cf14f4273437586b20dd21fbc35d07ed0fc61ae83f087df0d741f7468984861a22222c5410889110e2a084428893150422442db868a0b6a230c35f08c10c3e1a1830e86130d0c184430786860c1a921c24124850aa612182a8855b090c156446986be11a2231c35f08c50e961ad83a4892314fc248448f8a7e123a246c53f09190ac612182b08557090c15542af84860aba135c24104d50e9e1ad83a687470d6c1d1439f86b60e7a1d0c35b07410fce1ae83f287eb0d741fa446786be119a244c53f0911122e29f848a8ab714ec2ad44ef8a7a13ba275c53d09d513a629e84e889db14f4276523d86ba48f22acc53b0ab1155e29d85568abb14ec2ae535986be4d6294bc53f252d4e46023925ca71f0774097538d82ce4e2e45c87d5920a1f529c4c03f06d14e1e08c880b06d1224e45f8892904b24144125385833207829c1c66f06d24e0642a88faa6ff03bc9b3537d8f9e23ea939c5a524e54dee0d18134a6f3090c37686e70561)) (q (ReplayFast.packedGroup 6 0x578e2c1826a9beb03bc0788ddb2abe37d23f5c8610fd54ce62ef9339267d578693e82629bc757842ca85931bc5578673185a11bf9577e41287b0abbb15fc30c55db8776466aaecc87b11215606ac088d6abaf03dc3c555cf8b46573aaeac13f23ea49be9378166aba754544088912aba3179498155cf8cfe160c30c55cd8b461cb433f55cb89b61182ae4c05300dd571e2c18680ab8b0574a9955c38026007c09855c18e5e1a1aadfc5f90fdd56f6046826aab7701e405555b9ab0e1fb2adbc79b06cd56d601987f3049556ce1a195b18be2026413555af8066092aad6d51d23811fc63f885ceab5750a42e655a98bba1fbaad3c5df07b9569601980311b51568e00b8858ab433a840dc8dbcab3f03bcacb959da6fa4912acbc5912b2d50ae2ca942b0495566e29c80d503f5566642d878eaa6b03bca9a55978c8e55baacac59f1d9d564e3f987fb0f161f3c0518118ab2322243fd558f8bca4bcaac6c59b04924b14940558b803a0302ac4c79b06d5561e3fe8248ab0b1814ac1c8e32b031ff4123557f80f655f63fd87bb015d55eea2a8248aaf316c41c1557789b64bcaabac0850bbe0f7aab9c07b015d55c61898319190155be35c866eaadb0b94576556b8b4e4a7aab4c7f92acf2394335556588462162ab1c7cd0ff25422ab0c6530cfd557e1a183452abb042432f82b0aab7179430c5559808a2162aabc8dd0c055556aa280aa86f3108c1bc555380060014131881b053555461898bf8aa9f50ec057554d80f202baaa5c6fb0d0d552617895478bba3fb2aa2c7b70fed550e1a281792a831b3c176553f83b648d2a9ec72d0d0554ee329872d0d0d2cf659f8b3d062a2d42a9cc6b9186154de0dc8118aa6b045c948824aaa671abc17655318b4a107c1ba552f876a16c40298388aa5b00f4a95c1172a534a44124552788ee4d52a92c64d01ee1152a91c0ff02615486124951f8cde547647287f8aa37191c33755198ca64d72a8bd24d29bd54563118638a9bb127ca6e5513867a1b74462551197f60c545f853dd8efe08a49ee550f90922332a86c45f0921196632e8658aa171b7438b5509807a0912a83c0a7043a0702a82c6230c75540e3e48116a8630354a185501829e05f2a7fc3b7233553f603794fba5aa09221b2c051006a01bc98c8364911b1a4409f822702ce1f4c446847529f30dfc1e254f7834a1bdc27554f5846651a63c29468a9e70614a78c6dd05f553be19591daa9db14743c2861706561ceaa75c6a905b553a63b984f50a95539e27994e5879e4792a71c2310ab55386115945ca9bf08ac2a654dd827e1a4423954db8ffa1fb2a6cc28b0cc60b1aa6bc8ed0e99535614f830a8fc723b43f154d389fa34aaa68c13d0d260b4aa67c49f1a2d531ea638b26a99b06ec0de8f96a9970564248538b844e4e2a9a2c6db268947d634886bca3473f7c49091a3081647d2081c1070206085a8ded1f11ffe0ffc8de4b9f89fe14042798b9ea993128c66854c789422c22a62c4ff0a022e5aa61c199064a0782a60c7750db613e4a0454bf8686066410b54bd8a2a1572a5dc1990619512e034944aa933051ca4c41d183a21ffaa5cc047026152de17e94b5905a2102a3dd47b06cd51061969440a76b08b49da54b38dca4f62a58c19926a552be2908231237552b611493330efe4c2441f834ca95708743b880a728a5510e4629442a5f708743e287e525f520a692680e28d33051c34c81fb10520b42a22d44501c552a60288256a94f01a40b554138442504a3ebc16b0fae20a2a47d48f037d529643d88baa94702fc19491baa94303f4154549f829e123a9a2c773268952761af835d09d1526e0cc81e4a9331a64168549787d6068c27654498c421efc3e2887711e25122a48c3e3292152563ed887ea927051c34c9316a9231d3c3a984ed0412111aa47c7e5106152363ea87b0a91705e4097548980a216cc98f52e7829e4b9aa43c2fd09b221944185485841213b23f8c7910fe121b621c84370b6221b41ef548383120beaa40c7bd10ad51fe131805128fb1e64406547b8b9e51e63c8884ea8ef1d7c39d5475808a49caa17c343285d51ce3ea8843069951c60cd851503cd51be0d2830aa8db15dc2c18684a89f0994a27546b89621182a34c51d0ab9519e4768636916f228445b546591e6518e424834ca8c30d2c0e0945f8fca211aa2ec0cb01c5516e925884506995166984933328af096413f5455a7f20da2a29c601283551462488489029e132aa27c2a50055503e0c2940ea89b06540cb802aa81f0c5ca07544b827a05aaa24c439076218eaa23c65326a9511692587e890f3228443c544391d218e2a20c19923b550fe2d386848f43064437287a0a87b1d443ac873aa8771ef4471543984d609faa1bc7850dda1ceaa1ac6a30ed550ce1e794318c5210daa17c6f10616196632c876aa85b18a4143542b8b9e50a63c887f4a84f211c45e854c90db21b43f55425807602baa11c5ef04d5508637a830ca83f1bac289873aa83b1e2c965541b8192188c97b5419830a0c4c0e0541786320d229cdd39b01c5505606480e2a827140c3b9854aa823147439d53eb86324faaa07c6dd05f950362d3837aa4f314fc93c540b8eea50261a5871711ce2102a03c123023a00aa9e8c78527a1501603480e4a80702bc2e787910f69500611693b0a7474e8c31c538b8a9a) (q (ReplayFast.packedGroup 6 0x222c3e8811687070e0c85291df1eae11b60b2890e870703c42368383076628267c58f0d0c8a08e422a9591117d0e0e2368493089a28246608cc90916053c58481651f123e2c7868ee7080a0e0c3fd88be870711b4244848b0ec2083c0a7838307e62c2482481651ec50e0e44488610866112c1c2838307ea002c2b484cd08b1399620583669c571d643a8867d0e6d386e35594ca9ba30f2c1cf4db780f6176c202926507b920de124831f106e1fda6cfc32d295d367601c80331db5362613281a1060d34f607b829b1a7a09226a6d34f06d5200640087f49903194c127c4db26b9021e043824f190135162cf864704920a6469ec8190fe5320613b8d88849f021c6f78277049e35fa628c6cf0fc30b04341424f87a2361c1278d852be6168402082490ff62154139836b06930ff46d1424f81de168402083510622383411d824f0582369c32387e10b6654d412487f30ff61fe440c87ef0f9e2154472829b02320dac338825d043614141a48bc2988b505c3ce883e849f38341a1834517da2fcc1278bb297d30b04367933497970b04aa04ba9843e51821a4c29b05ee0704a2f83488fc316840208e0d0492191c07787f30ff61fe440c87cf10aa239414c829b114a045c1b4836b0ce219bc16682f70436129c282876f03821b0448187e0849f096c2d0804106a208ec127941c967754a408c464b81ee192a534c5a1134f0104124464b8c9a115a043c0871c911926acd88c8852b1cb4079c5a30d0d021e6f783d10406082c0438d891b0e35fc0f080410b4203bc12487f30ff61fe43fb87f50ffa20643e78855107223743c88295058e192414d85690c7e03cc6d1864b0d5e1b3c6ce94ff1b41192e2d195cd0cfe367c37d81bb063d03ce40c927d1a7a03ccaf983fd06d51926077811905e257cc6c280ef06a20d140dd83170626367c1e98da30e5a31445e5828f04a10f4e1fe85db0c110946706823b0686094214ac0ef06a22cec5a383d305e20a546c243d386862fca14ace0d04760d0c147831317560946128824f0fda1e2c2ea81b580e609aa043cdef07a2021c6db81b507a238ac077803d1a8a383411d834306720d141378e1b05e2269c5d48bef17d20a04165824f2a121fcc3c58a69010249d20dacdb7007a38ac6a2827b1cca166c12487f30ff61fe43fb927d10321f3c46e960501e720e40778e0d06720bc42ee81b505360a5412f82630e161c0c32482cb05060a0404088c907a607ec10d80f28bcf059403741b581de383419c82f10bba097c131829b063a0c7c14a860305060a0404086490c961dfc0da82cb262d021e6e882c71c6a198c0434193801a0a6a079c2f110720c6c1128775069a211c41f81fb118a03cc04086db03250f4e1a18111063255b2043c5a10082179c9fb824901de0d44706823b06720d143f987fb0f9e215408c811706d20dac0da81ad037631141898c4b17860b2c1478251049e1fbc3c585d507a6033497b80871a821fa2622c8191c1a08ec1a18339068a31145df8c6905360b2c166824f06321934325878b190203341738c7f094e1dec35e9295121231ec43281fb09ae35342898c78a7ef03bc2d080411c1a0d0c1a282f10492311463487fb059a1f3c42a8119022e0da417381b518fe129cb0a45e78b4201041a185e71b5e0bc412487fb10aa0da41738c7f18fa17246e545e78b420104ad985e71b72373412483fd0ff621541b54dd186864fdc6d88bf305e237429fbc5a100820d0c101820b17e63004189831504922d1c61987fb03ca14843e7885514e230b408d836904521e049fb553b8b4654eaaa5c6cf0d0537462d080411b5e56cc2f392f71b7237342ea85770b060ff412487f711ba4cac304954b1ba1587e424890aac3b09ec39d561b91ca237aabbc41b2aed586614d881f0fd9585e16696158ef6518e35e94631215584e3bd834cac23136cb07d58f08cd5836203890cac1715dc2c1867e96770d0c1a28be917d60c4c59d5609899e115a93ac22928893afe3cf88569cc70c5c63443d187a237ba6a7c78b0f9118f692a825487a3378c731863d07a2557c6de8ebf2c12353c0209274ac133b3cb03c343068a195415b82aa9cc70f4473152758492191407883571c1a08ec19c87f30ff61fe444087cf11ca115422b929b022e19bc338849f0d2204fc36d84fd030e086c3b786c124ea2424028886503f61e2c03f84d8ac0b09bc70d52af8c8a4abaaded58711f94bde1a195bc8c7b0d141a1863c9da3180497b48f980a201ba1e8c343068a0f4431ec2b529410f466de8e5500820d4470685b32abe08ec12587f30ff61fe43e7885511ca3b44951891d06d20edc749888101e2191494d81170fde115422b8671043604fc1e886db09f623e431e816a9da3364c768826f1c453b46020824b2abe3a4c3fd88550f9e38342d98343068a03c408c836b03520fe476882b12b1f005c01180c09da318fc32a83511c1a08ec3f987fb11021fbc42a84570bba177c1b584cd1da23a341fc958eac071074ac745e78686179cade56018ffa092aaffc5dd124d57f626783deab435684aa655fba58a1812afcc3b52b91238eac388e2a7f34fe412555f787920deaafac59b2659554e1789552abe73614ad98d8eabe316c42e655ef815e50ec94055ed901a1eecaa655eb807a56946a955e98ca64d42af3c7132b19579602080351aa9) (ReplayFast.packedGroup 6 0x23f422a866f121e1abc235815d093e131c7bd4edf84723b7a780c45711021f22779c14501460dbc0168ef31e1e167c78087f904913c0632280f111ca1f34443866f022e1154357849f02ba11ac2638f7e9de7051432280f101460dbc01685971e0e49949c990a50fe61fe444088e508aa19bc24f8f6a9ae31c3496440a3808e028c77c4919889a13c448c4145808e3be2051c0a3028a3dca6b6c1b7253505160a28f0698ab1bac273491989ce133c2018cea886b133c6754145805a08e421a8c550b3e08e432285f501e20dcc1ba8045008e00b41ab81b7036606ac0dc8ed91ae235b41398f2300f2243c45f87f30ff222043c588e508aa115c0a286710cde1b6c3b7849f0e2e3dec48c83c103f601547aa4c55805a22cc2cf864501e23152778c1b716753b962f283f29dbf1ff445f48fb9626129467640a3805a3dcc783864501e2167c0518f8927261fcc3fd87f911021f3c47284572536470433884cd03524b347c140a38b3e191407880a311f63e141258c558fe61fec3fc88810f9e239422b929b25a219c247dc23911df06e421ad29b0f9a1fe445f416b8be20fd2051c59f0c8a03c49c990a501461fcc3fd87f908aa115c94287cf11ca14dc09f84cd253655bc8e086710cde06a40d981ab0df61c1437e86b102d614b43e98d6d113e23143ce84d9086a0b4a1b9c045008e169c2d2837306e2018a411c2e70995207603d840501552036423834c81eb0d5c07a80770f150f76292819b0a5d0e0e292852f00cb066c2774063805a005c00a80130706018c03283dd1f291e7e2d9805104a90f761ee90548b870bfc15743dd8aee16342ba901320ae09243fb88dd0fe608e41ab864507ba411c2ed84050fde18142e18cc087bb191412487f311021e341fa83f3099a10cc22b8451001611ac1d288ef20890b4e03d85db07b901962bc85770b1a3bfc7768f011da619149c987f30ff61fe493e88810f76239433889290df61c347798efb00ca3bc432584cd07ea14b477b81a900f61014057406585660abc17782ff2a8e3bba031c5770b1a15d40168017002a004c99a80631e0e191407883570472019477480a308aa115c23584cd074a0fd476e8edf0b62176c26785731dca23943e6867125361bec0d4852c8147580444540659ee21914078926527261fcc3fd87f911021f3c4728457253619c4ab791c1099a06a437d852d1ef5018e32280f10af215dc2c6857506ae1e7c03280a3047209243f987fb0ff222043e787bb11ca115422b92452536045c338866f08d613340d481b902ba1bec35784c707ea14b4910806323d9028e32280f10aee16342ba8357210208fc16987cf11124a6c62a83b500a6330405187988f2b16c41da8053070d0b4e47d86452ade19bc35782d30f9222047cf42d391f6191433786b10d5e42dc33886fd2ade3e8c07883572536045c0d5815d02be1e544439081103a08fc14c82d305351e5622a845718aa11ac266837f098e0fd47ce42d385de0b4c2d985730bba09ac83b42d3901a0b4c4118827105a204c17e85dd00f215cc13087950b5a03441444fa3a55e06dc47d87cf2535315622a846b074a4282032c5750b1a315432280f106ae427c47a88fb11fa22043e784552536045c23581b71f460e941da80651f52422284fc5750b1a315432280f10aee0d5cab7866f0d5e3e7c44587d12536045c0db8fa300ca422c7d4c2b3183626c405180109f4733040538a909f3f1914078845508ae11ac26683a507ea3e74263815d022e1f2c3d38f9f2bf2429a7cfcf9f076a42827cfccc12b92101484f4f9da18642ac8518405076a330262ac0f124e91e7e32280f118aa1e7c12487f30ff61fe444087cf11ca115422b92452536045c338866f08d613340d4815d0df613f4357852d098e3fea3cfcfaf0f3e1914078888b11fa1154957846b1f3e0e941598fa3076a303a3cfcfaf0c8a03c43e8879f248a4a6c08b8fa9035205747ce82ad05620acc7cf92af037623d47d5888108aa115c23584cd098614b42a786ed0e6d3e761648f9d25ef16cca544c558c8a03c462a81170f921f2c3e688810f4e1fe422a824b08d60e94afc8fa298ab19140b28c551ffe3ea47e192f70492192c3fd87f9099a1f3c472929b0ce247040d486fb0a5a3fea62ac16302be057432280f118aa0ed4a0c845508d60e947f1541991161ff41258fa698ab19140788c0f058e0b9c16e8311098e33446458c5508d61adc358834b08aa210c423888b110220943f287d1103e1ff447a82d125360a6c125867128321c347d75335a66a3fe29fbc5b1076a173a99ad3351ee5018e03d84050f1602ac0318cc0a66b163485c80f1005a49d61ab823924ea09221eec40507b923be1da88eea4eb1fec3e7811724ea01840328a90a4eb1fec3e781190fe6564c3c5809f15310e0e2bb8575005a0054009905307064854078858d005a191493a9225218208e497b88bf08ae1fec3fc84cd0f9e239494d8671238206a437d852d243d49d62c69274a5ef561c4454fed822e19bc22a815d1fd949d693290b49eaf05747ab52658c8a03c411c890f117e05743f987f91102239422a866f1fdb11ac7abc6af098d28262ee8249264e3fb21c1c383074a11ac9328a091f123d5c9175265a0163b9c7abc1651ead2826078926502ca2822932c0f11eae4324852d33727253d5e078864508aa)))) (q (q (ReplayFast.packedGroup 6 0x238c2ee853b0a7a18246ecc4fd1af7140c68f479b87f200e42ca84131cb21e6c6bd4dd381ea58c47134dd1807237426ddc0f5266a0fe401c8eab0b2a374c42b8d7b1b75374e01c96011d5536ee29e80f50a8217941fb8073266a1054b2880391d56165473088ef07f200e405781bd04f239026aec0f70535348e1b59481015d03d607a8d231d663aac2c78d5d1cfa01ec2ed84051b76374c6f94dbb8a7614f43fd87f70f7636ea6e9ceab1d6635746e8c58f0491373e1dd89049b77237405786091b5b06a4b144d5d807237ca6a3c5b30b99348e07a8dc12c763aac6ae8d471a46164c6f24d4780763792691c0f51b8235746a388571d561ef46d6963b283209c46914dad8a7614f43968dad0a520fe40d480af00f637aa6d6c53b0a7a36b26a3d63b1a8e39626d6c72d0a493576a0c8d5c9af70d9c6b0c3bb1ad1357601c8eab0b2a35743cd8d469abb3aac2ca82391aba58ec7288e5d1b6a38bc1aa864d2cb21fcc3f785df04e2387a6aed63b1d564db414a82711a4608e42ca80392cb21fcc3fd88551a8e39447348e5d1b6a387c1aa86450bbe1fba6a3d6371cf9348e6f28e031bf237ac6ec83510b2600ec3229637047a177c42687ef162b16cc6e942958caa0af414a4a2587fe0edc1b34919845a1e041a692e526ed1ccea4083668e0f14ec102820d0a7a1cca07ac0f51b810e062d98dac81eb506407a8e9684e714ec29f8179098503d648c8ea504e639f42678b151a46124c755853b0a7e14c429e85411a3e34546828a2502f2130c59083a90782089c09f816715461f5406588b91d7239c46a38d690f6215341c0802f01ea1c1c9334d23a8321d543b1853d0da63a1474b4b159d4a246473e9419162a14ec29f853d1a463a2c7634d239d561ae46dd8eba962b1abc446c17926b509ce75289191d56506472c83510b2600ec2048273111a3a04747864506d6213458a87ef047237aa58ac5b31c1522367558593111a102401d8f0110ce0daa139d41904e63a5a446d4191d2d1326a4a843684e739f448c8eb90ade3a946918e59081200ec755859306d6213444084cf08a2177c2ed884f0f22214c4728567013a132433487112bb635846ae82731af513260bc86af092614ec29f84c9085214ec29e8cf7111a2c526e2d3f501c936d62d98e069a473a9448c8eab0eaa1d8c3698db51ca239a472f86b91a46133ca0c8e5c9a4714f46914db58ec624643aa86d31d4a3aac6e28db50d723a726e2ceab1b8a16cc70a4dc59d563b1c1db803b0b26581442692851d1e37143c683510ec61d54369853f0a7a36d47618dcf0b0237441af931b1c7e08fc3f78e1506fe14ec29e92db2c9a125c1ea83c719a9374629f85411ba239da761cec70a7614fc29e8e8b9d86133c68f84971a2936d66da8e8f283214f47618e85899e348a6e7c53f0a7a51826e2c53f0a7a15bc31f8f0128c23b0a6dac03b0b2614ec29e960510a623946918d2909ea19ca6d5c0fd055d24667558dab1b6a3a946e293590eba373c48c8e969b9f02742144dc9a73a18e26e2c09d1d0a39442048dc91d1610a429d8205041a14f46758ced09ea13dc6798dc516f137267428e51081202743ae87550a7614f42fa842f19d633b427a84f719e655b45bc4dc58e5e079a6ddc4cf0a7614f468f853f1a2a3a7424b84991a460bacb134db5813a4e442168e7d1d4a4d646da84cf1d2d36d69c88db5013a0814106853d171e09e40f34db58a7614f468f85030c2e34926d5d359013a08141068dc91b76078c6e284cf1b6a373c2c785db1e0221bc3fe92b91b5536d6b2d81bd04f236d2b2dc53d171d59662ca92b8acaf133c325565585e24cfab29c65501fa0af4157565188324cd2b27c903118d5926b27853b0a7e592468d564f8a7614fca67564d80b216e41c3564b8c8a4df494d5565808a1694ab25641808a49ccb205649893234a2a67c4a5299d015602a878aac8f223c3d85645827e089c24c8773271a1522b21c3fd0bb62214443886b10a60f7c001890ca51f4a3c1ef56418eba1d5429d853d0842149429381df0e6d58fe3cb8852ac7b108c9c8563b883e58e62d29396ac6f0ffc1b547338a4e1ccc0f05635802e118ab19c53b0a7a2e5c69284f71a5558c629e85412c5f02642f883f6ac5b1954157562b88265892b14c6fb0a51589e29e8b20ac4b14f42a083f107de00542bb88588e871d0c2a540d3819e034c3c5536d8a7e14f49b65623803a0fdaac4c0412b11588616d82ecac0b10241b555fd81fa04c2afcc11726fb4df433855cd81aa50b2ad9c80b0225564e2559587912e213aab7c7b70f5155b619a873aaa531dfc310822929c74eac1a654cb8efa4e54a57d39d0c751e4e3db8792a7574eac4224071a9f601c2a30c0ff08d1506629f853d27f55026077936702ba4d6a9acc65326b14fee07f8462a6db0d7c98d53358a7a1504968c5e507dd1cce29d853d0e661492966c7850a42538a964c505014e08743b8831927f65182955cb97252713d45c752758dee069418650a786320c5c57650a38eea1b6ca04509fa6da1af2844c32726a53ea6a3c85cc9f3f1644ab748898f9e222408b849f08a93e7602c82549e0301ec20195fc8f9b15bc22b40a381463dca3dcc7cd0f713bce780811891df1eec9554145a5264e4a051c14501460dbc0168ef3083e3c1c11c88ef0b3e19140788edf1116) (q (ReplayFast.packedGroup 6 0x4e369c68546ad3344741dd910882b3056416d569789da5a1ab4acee11fea0eec7eb538b8efa4e2a7cec8611f395a4e69684a7199d5a46281831926c15a3e0a98466a71704f49c5568d853a4222b45c13d05a11e3e3d3878ead1313b4273819f26a111d63488474ad0f4d749a356858efa1532b41c13d02cd5a0663593f119613fae3be85449e933fac7a4567f9e0e425c1dd90b4acfb16c4a15567b89323462b3cc04106d559de3ff815a80e300cc0385675871a18c2a46d48d02cd59ce37e88c4ace316e41c5566f834a0674233566d806656bc1da805325ad59ae40082488c7b18f43f95669806600e477456679ee2484c1da91d29fcb402477483b51fc95996196873aab6f0104adb5557aaae1fda7cec5b91f39598e0ff855eacc3129c305565f87664742952c8a1108107b601c88ef015905b695283de82d305b40f68168acbb2094168565b81de49122e1c2bb0b85596624d8b1eaca310841bb50ada13a3ebc1ff90acac9f145c39a5649a162425c1dc8f069ea73d4c6965647834a0c3a945c69325164f82b20c4bb097a0bb27a9cb25094a349a7a4cf7d1ea63d22b1bc05d08fe0e92a63d4a5298d589e349813d262d58663bc8227094a1532b04c3fd12092186402886125b558162039298abef101421b53d3893e4f4aae0c22d2b81576e0188f04abab4e342a655d381fa0ab2ae0c781284e4ed2ad5c6cf099502c634986c0815b02c400180acab530ad40f0559b806a01b498cd319120956260cc830aab0b593c36048eb920623aaabdc2f122c955b6ab69095080a3e82ab6c40b07fa3e92aa1c69310422402a9cc64701de0a6a7d4cfa906cd54d633287eeaa57046400680aeaa1b03bc6ac490192021af2745c0331d15374e1ab8dd28f37164c3cd54ff8b36561269ec64d1a79051601c8144a14b00e4852533986aa4ce2a7dc49f2ba91a6629b8698a533166494c45878d46161a6e8c0791ba119a62cb8668944b00ec5124ef180723bc27d1c5971f454d1627a9344a9e700f4a9a544b8c46574a9f0c22328954f6e3bf93da9d7308a49f04e8f9d723a3a742c1051d0920a61158828a9db1684ac454d3807658da6b6c0371ad9532e01d960487a716641e954c98682566aa5ec4f729a5529625294c8a8670354a1953f183224fc2a0ac22928294ec611593b0a8331684a0c4d9d80823672a4ac6a32a19524618b94f2a9030b0caa154798dda53b2a38c2312979505e10f9416a8c308c4a38491f86a2247a48ec351123922fe11c88bea48f14f4923541980820d9aa04c5b10b6643826e7c5931b9d098603c85dd04c14fd61dc8368a7c7136c1fa45878b12161c924802b072a123a9cec7ff02650f9e1f380d70889269e2c989a6a6ef195415b8684a6db08e4993c78b0fe60912168c69305a110e62a594a508714c8e0cd84eaa63708c42ac52ab8bd20fda933c51908cd3d162dd83a29e031da43b0853f02ae123c763c05b042d3b0e7618ec71d720ed48d64ec79d1e3d1a761cec31d1e3d12761ceb923313aee07788fe84ab16cc12a4eb987760ebc8e84e8f9ede0eb47a74e8ba9f601aa742c20d04163a0632c82ae9cef08940b34a4f843e08a41128a4e9ce3143445588849cd30c4c5a64e618be20264291851b07e9397631080cb108e21143e2887d11da4f8c0724e418c5a162a717c51107c652442ae81fd040213b43ad8446905303244149394924b1e044924e158196188421c4e138caa19fa708c09709c20fd2704c7530eb61cd2702c7830da536d631094ca9ac300f4b254d598c8e0a6269fc5a72ab12cee0789608962b332424c8ccc8d03195434048ff807a2cea3e6d2ab17211c1e26787cd1e01171600b837a8adb55acb20456b883e1c1a298c239117e4c9c47f445590c21fea1c0d5ab0491033e2d885b30b560e0470980cf1b6a382429f854107820e7a067ce2f007e16c42d983811c2634fc2d785610ad215ac2b685ab0a62171470a86cf1ac20da4426885711021f4472e93230096356458a8e0526da0adc70880f108ae11549b381190f16061c09f847502c6390406796469cbb16c42d98e08962b502470945c59c5e00fc2e28b149c7f00fc1b4884d103203bc14c94d126cd17162b085c49c5f16cc1c08e130ac2370458a888d008238542e2d57b0ac215a42e29520870338fc2d983811c2a1ae42498e2f0ec61d5436982e5164d38fe3b184930eaa0e043699648870316cc1c093591c210e0629d853f070238fc6168499185138fe72e8b150b6635641de85a7092615842d5803304921fec3e787ad00de38fc0058e5f1b82011cafb4e5f807a045a1c0c5b30ac20b0c58a8381007a03c4a9581651ab139766da8561162a01041db957a9c8315046114e3f8a7e15041cf93230752012c0374e2f8cc616cc3aa87630da654e47094e27856a03f4705c0430261381e2d195c0911b1b3c446443587f610d2701c03300a253f21bcc5a5008a0de26fcc04506f537ae11e858f2b51374e07b864d2c3137460de80ae81eb03d46f94dbba8f2466a334c70d0cd11e6e1db94ff28f20d9a07acdbb01ea3aca295c05124ed03d66e980f50f363aac295840d08163a94b158e588a57177401c85950a7614f46e887fb0fee1eec46e954d0c1206a437d852b1bd51e6e1fc8dd300723aac2ca879b11de55323cdc0f51ba63aac3cd83f91d5637ae01c85951d4a) (ReplayFast.packedGroup 6 0x2fec536822927715bee3bb96faaf4f240c3e05187a8b6038a79dd169230e0eec79d57a5807a0924948d29102215e8e3298460af43147c98d579f866a5e7630b873caf37011c1bb57438eee5d0abccc6eb15455e5e198873ca84f1dec11692e30942509abcad5cd28625e4e43e8814af2308cc25f811b8f0e157a08ac11b000a0452bc7cc2f180229c4a948c22a64f08e40289326a3bb489c1da91dcaf1b169420f8618af170d6cbc554d5813256c4a6a802aae0f0c545d24b5996b25c1a3b9c77d0ee632f29fac03127e935862cf8d60944b164c51252af8b2e4aba7d1c0371f455de61329778aecf1684bb3575f83b65d7ab85c7792e155c961119724ad831ddcb60546f8dee51ba9f6c62927d956263789588ad3b1bacb4e549582a65252a58c32d2961132629c84c8911303c4444578b8b76162ab99cb1f2e6634a258fd4cf163d5e266668cd1092e33221d5c3ab23320ec48d65787812a0c0408281a6af0b46a42048ff0af0745acb9f908c87570eac1db91d0acf759ec693551d848e5474339578191562142bbfc3fb1fcd5df627d85011a3d5dee5df8bc306262cdabbcc1a12e415bc68ff91cb076a3da27f5c33d2de137263be8dc91fd52bc61898af0acf759ec592539f8efa4e7c31c53a7a74e5d02bbbc29d26dd4e3670d84c49e83089c9c64f3d9e823cf2bbad3a727715dce33d84caa74f4e9cb9d55a7810a569abb8c2f11a795dbe9bd8ee49a9f01e411e8d4eaedb016498f576ba5aa0912a2aca690b420104a2a57698b3a43229b3c0f126cd5d9e2cc8593218d5d962ca859b0b42470abb1d0b707fa42a2bb0c6470ce15d7e0219704aebb1914338575b858605f2bacc4cb0982053c248574986265d22b4cd6991e3d5d5e79c91810776459aba9c0512ea55ade02896b6aeab166c2c790c0aea7166c93b530588764c12ba8c05300a2438a974c03f25d15d3e322866aae3b197cb8e4ef5807a3bd2ba6c59b04915bbe01e958ca7f300d49fc8dcead63014c02890e0acb35964b584c8399065bba9d5c77f27564eeaba5c4f719d55d260c28ba8ae8f0894ba056d9995a5b6457d56efa3165bbab0fc77b2c3e0d32ba2c10308c55d0eb4285c9295d5bee2e4863aad632c24b7d8cd0a98f1d842dd96b12de55296a6394a516455d063bf834cae7f1684adb573d8a962bfab9dc77f0c715ce6a1392e2ae6f03f40965735a94a531c57f53a38efa4e8ab99cd1b09322c9ab98c5b328555cbe9d393b8adff5c1433054638ef61a4ca314b1f963e2c8ab3ac3c52dfe0f2a1e1c35b06b20f0a641d18b044a087c5644b5999060c5418c8b589907320c1898ba2a3e71b6c0c384fd09ad321e15882c696bb321c18a831916b9321e5d38313190d46962dd9674a34701942924a8f94be2a3a3b3c7690ece17ac13597090122085a3efc22b0fbd3f7e800840523e524867ef91a31242103420491a48fbf029c28087deac3f587c35f572d80b2095a53fc6170e75297e52f8a61062e29fa3d1c7a3281d5cae0ff855aae534d8c2c5570b8ef65c2ab93c50509f6349252fc3150632297a8fad61f23e9504630b9410ae4b089410d8a60ae47178430c572186460c32b8fc6130b154b9e25c92e6ae3b0424233571b8a261cd2a08c75b0ea60cc4a08567180b259c252eca7906322972b8cc1fd0ab95c5e1cd805eae2b08c42af57138bb64af2a52c15d298e52942538cccae2346a490483fd23c55c3e1c8805eab17004cac54d5d8c8e3572b86c32f02420782b85c76f197556a60cc95a906155c2604a96f8ae0f2d8c635831719755c1607f812c96ab0c545aa570388ee0f12b80c5bb074d5bfe1c684c497ef2fdc60356fd85e22452b60c7790ef632da96bc03325ae09128e6cf6b239a0ed4903518b845a08841138abea2df14dcb604f419e820edc1de8f369e8345bc1dc8f409e7b462c8b583bb1e795bee24f8cc8acb3596424e84a71a355966b2c8b26adf317ac13556f789ee332ab7acf6b23520eec90356f38b760e7ab75c5752dd52d9665e8b65062e31b262bc13f027a315a3a0d6af0e815bc634888a0addf2bfc10d8b62addb166c03856eb8aee18c2b74c50509fa33daacdc5992b355b9e598831917712fde5a7831317ed5b960458089042d5b8e009801501b55b8602d83a2a93f12e4a4f4b1f892e2c7ab6fc5e926055296a528d28adbb0eec77156db804604b2b6cc4a519515b5e120824313fa591c4ea56d5827a312a3d1c7a32a155b4e09b82daada3061c0fd48eb91d61afab67c2bf271d224e4498846ab130c941509588ad9b21f442356cb81fa54fab64c45b0cc15b1e2c085830c61228629c93f10dca2282937c13d0d2649bab62c1ff091951be150946eacbb59743d8548d827e5232b61c4552a5d5b0634895129ba708fc6e956bf808604aab5ec29d06155aee3ad875306661cdab5cd5130dba0c5c48887149143228446556b780664b5cad74e418c5e3902b5ac2a106155ace021812cad631234244815707455abe1af835b09115ab62e087eead57090c1af865f0b155aa6372819109ad1d06924848e8d87194c34246bf8d861d0435f56a78336078ab52c0db042d5a3e247968f091121e69f8887928655a8e1038490ad43089c09e938c92371b6c0c38715123606fab4fc0f111fd5a7628d93cc8f271e4c057526fa4de1af22a6c7790a995a6e011801f01b5))) (q (ReplayFast.packedGroup 6 0x54089840507f24564840914d22aa56bc1f983c10fe610cc8a3878d0f29044e8ac8f2f02ca0fe42bc837507524204038c58f006e56bc3fd80710f9e1eb4053806f0016044ac51c6532f8b136c23356d18196087c19d85392e8254a442396d1108a23b4423887d0f8a1dfc11497c50c42032c2c7843701c6176c04f86093143498cbef589fa76e0382aefc13d2bbe5a2ac4ec21d014e506a930c60924c24cfac4dc185062e0702c4cc5770b061a1a471c8e330d1625e1d48374b12b02fc0f3586f88424e5abdfc07b037a100c0575435b0de5522129c8190476191c07787ef0f16094c6ac53ff908e21f431080cb27fe032c42388450f8a23b407197c527e302742fa842c9de714fca1a4ed18cb20ac2451c7711da113662bc861883df0f3c372819127e2136445181ef10f610da243c487074d039e0788ef10aca3bca070c0e103de039a360c7771086211448188ed2f7e1b02c49c33f027a1f6ac48c775030e13f45d4588f81964f7245bc4f3079e13662a588b709b152de18993bb030a52dab44c3e92d115ad637896b4b11b15d42c08686a95f188c3be94af29bd622e26e846093e75c7470d49ef93e627bc015416982d251ce1129472b1130fe41ac858526010a6607b8298b10f1654123534ba69642a2c42d6eb2e45620e2f283f4b1031d641855677acee085ac3fc3ff1cf161f63ac8490b0f710a4bda8430aed3164cbb45879881642da054c039049255140545877a412478c2028ff09a3b347424f8b28b0eb2c4c674849f19e116162c2857b0c3161cea2681e0b0e3551cc37d27d0fe64e4ac36c037036e02baafdc59b2bf64e4ac35c2250452296ac34c5dd0c11619e5bc8cf30a0633b2c32c23d00f21e2abb6c23b2ed956f62cf95bd2eb9618e07884578c8a115ac30c5a52ab5617e20b980aab6f16841dc95b6a8531654ad7942927ed18f631e8248a5cb537c9729740b0bb066c118851503c9616e0649444b0a761542d385590aae07f43c3956130a561663299346b0af145498d58558f0a144c2ab585389d61d3c2ab56c58a2604d20d1c1a32d8961460a7984f845e05f2bc0d7810a1160be26584c5071a60bac26d71d252d612e1e0983ab05f60bc22458498de6162c1f684eca66f542401e80ef266d611e32886532645610e0d293e908ca610ac22c1a530871bdc185584184061572c1fc5a7246160f62d18618b077169c1ba58398c5e0e642245837838e04b2b62c19f005512262458489041e1d84224411b82361a7cb62545fa8be0d2abded7bd0b1560d61c7862f089160ce0538ba8b063110c2228761305f083c248582d8dd613baa42c443088a1d6ca4253e9834a4fa2379c6ef0de6162ac15c59f0e225d72c14c04706f5609e29c85351a09609600c802902595b6e00a96dab04711dc26d93e30b061182c10c70d0ac5607e29a85371a2960764568508b0371e1c2ab58198d72342ac0bc7850e71605601d97ef10ce0d9ac09c0391165604629c8535010a177c1f0580f8a7214d429b85331a660e34687580d8f0a155abf3d7f12fce5fdac05c0450181602634f86d2b00f007c0965805887a5b82c01c8b130031ff49c94cd58a6a14cc28c851f19a95ffe074812caffb0ad4a45445588aa55e2bf7c5390a6a5fbabfdc5350a6e191422857f78a6a14ccbfb57f9803e4d429a7c5350a6e19149a7890cafef1c34283534fa69e1142bfac5370a66059425597eb11022252bf9c089011e111abf8c5390a6a176c1ec55798a7214dcabc57ef80f60f6abf6c1b90a115fae29a853701e2114abf4c3db2fcf4a14454572986b20db4b9457e58f1a54babf1c05307095f863268458831349f4040826303121e2a14cc64d05315e7e291979eafbf176c1ef57dd805e01b2bedc8632fb31ff4ad7565d81da03ac077965cafaf56c422357d58cea19e472046a1868a1a843b5528b894e4a2a0b5c09902d55f4e119855886670ccc39e57d18d4e123aa90c59f2a41523e0c2948f281d195e32d86570ed55f3e351876b0cb6124252ac21b043a2952327c6510c9e1daabe6c22923eb1dec8fa834ca70703549c157398f025ce2be5c7490d815ce61169738af931a7434d858aaf8f0d340fa88430faa529a9f0c22928e64f82b8fc60d2e3d5f163108638a8b708a4a2d57c38d22127c360545ba8b6039223ac13f093e11d2be0c4b1071a0f22a53c223294d4e869d09740a9bf1df4a6f57bf8e9218eabdec02507e95eee33a8e04af731674452864726f95ede3c384bb0aad02ee09480bb03d15ed62f283f6ade70e7cb7997b38b7a1daabd8d34303c55ebe21684292f5b16941bd5505897a15628b7c787097e156a6cfc2292ee923ae2e488eb2df52fe6118851f17f2156261dc6232df52fe605f851f04622fe43c28d9f066a185c39d81e70dd2065ca1c4bf9897a12fc05f851f046215743b694a32f5245bc5fc8311186229e461d8c0929af08a41a54c3b908a23b46698be51a5e1724a824bf9897e30c425e8c41182e5184118855d0eda12d42e48c0917f22ee461b8c3b0676188ca8285370d221b94a6b57a9865e04940f4516f8a3e08c4a5184bd096a5ea48b78c2f18021724118855d0eda0cec5d98c2917e6188ca8285370d221b74a6b516f8a3e08c4a51855d0eda3054a88916f17595ea625f8c30a2df5ea45f88c110c4645bc41f57ab84521dfc72e834aaf53) (q (ReplayFast.packedGroup 6 0x1d0e24998cf12e21d0c2528a2cad5f282cb22c493078529163c2855e92e7029c414474389261d0c1ad835f09165abcc67897303fe1d44b22855f1489598eb57875106b60d7cb31848ab1af087c0c381beb1ab1b6c3ba8714b1a701ec2ef8262abc301ec1ff80390b42177c1b595e11099633e1ad835f10e9595e106876a9a9b01042d083fb1a9a595ac65c0f710370bc414d881b267d630e0cc830680ab01fc02a55b98a6e14d422c541d847200e403d941caaa308e42cd85db2b7146f6c6195509fd346f47f491a1080a3f62c64c027003603027f4c3fd08163fa2ba1c35906b63d24ba1582dae7e42c2ba1c3c3141558262cc9608916f082445b5319a63201bab96c5b92e595a363ac8736ac3b13cc43c4c558a2e3152aa1c617084d542e1ae835f3059287611580e29433147c05f842892df144c62a495586b60d7c29985370a7228744b78a19096a21d24a2c9451c362552524d50b148a1df4524550b8eee1de452153f387fa479262ac35d06be3152937c9870a0628b243ac14f09151d0e34f96ae886f21c443a887711761d0c21b51798a2a0a728b7c4a12e854226119916e9fa312ecaf64b1f862e542a4dbc20703fe07922c2c2330ab90a760cd949c84eb261c13a8a2d053a4f4458f835906ba10a42c2427584ea27e245bc35b06ba186c310844b142d09d613a820912a60a7458f819b145206644ee86e502fe26dc45b8a34963f0d641ae842f1242283245bc5f50f0208ac1ad835d0c2e283451884f3116e285c225861b273d26de18a8fd0853b09d40cd8a290332277414e8a2d12a6266c51887a131911526a7093f32b990a7613a809d033227744a989f9053a4f4451a8a31062a4f7214ec0c9133509d64fc8b1f31922c7c13a8a350eea26dc9378971044a02744a98a310c02506c4cd427584ea4f445164275936e49bc4b88b1f22f259142a489dd2d1a42244e589f904ea1e0414e4275a88209d439e429d8cc619ec5199543053915264fc949d14522c7c2a484f3319115263c0949d1452064419e89b724de25c4b229179044e634458f8535319e152445a879d31961d4cb0e5645894a1264b228a330d3e288ac68c35b06be04f409f98ccb19f064419e82270a6a0d6c1af87590eb659142a488b531961e7409b813f0922288ac65c35b06ba030c2258a170196254ab22c49309325abc5115179a2f227e214ec28b053a5a2c4e55179a2f228d2937c22f024a07928bcd49d145213d44924b1f936e5274514923f03d2079c0868125043208c44b889f912a628b48bc89dd163e28d427a835b06be5914511848b0926246258fca2d06b60d7c84486ed057a1ce43a88783092228c45198b1f25c93f461ac835d1fa145e60f38231145a5274514835906ba49bcc658a351fa313d47e8916d22f20ffc2148a0cb197079c1188a2d12a626dc0f4949d14520b0cc65526f83ce08c451689f90f02254c4db81e9024a25c410c810d293a28a41ad835f062a28d4c6586630cf628cc252926f29f663364e58e1b1445632ebcf8a0d14621e844cd58c9817e2832a5ad4b525c1631e0ca812103c963169fe979b03c555b6300939ea97f08bca5f50adaada42b2c61c31916795546aa88b3cad4f08bcb5358c1894232b2c5fc4a118594e161949384a12b13cc2808b8e9fab102c1ff8e889f4b3f547d2803b21293f5601c80411fa917862f085e30ed55a96b7296a4b17b168cc5dc6530d0d5c1e30a860f0b15321619781e896cb2e4c6558d272d2234ba5adcb652e0e2d6c18c8c84ae0f0c4cb8358b983b64c6aae3c5772b8d62de24f8d18aecf1e1cb8a576582a65742a6ad5b10646535284ec65308cd426ebb29767213a163c84d58b58cea19e42c558b383ba04cac58c4cd0c9562be0ec96beb15b0e9c2bf83f6aba31a7c246441d883a5742c55c07b015562a6119855eb14f00fc1b3588186b60e4c0a99880b14b191c14d5881891a117c2c555ed8f0a14742ab55d981665b6aadac1ad01da0462aadc0fb3101064e178819304c54aa620c955a86e70ddc1b98374a29f088427b854a8a9b08ac2a644738d22127c09f8621019610dcaec8472a28b11349a341598d5605626ddc3bb1b76373a842c4db2e3941feaf6954689bf099c37a830e889f014c1ab878d0f16113ca9740638816018c8a0424f8bda137c1fa41138cae119a031c063022640b41fc979a8227044c1a98063080a10341fc83a922ae40b48a69397272216342bc915d22b2093c84085b122a608e43228f2f2b5e56d43fa87ef0f224aa2089c3f900c6044c8ac858f075240b48a39391078245748aa90810d724e4c3fc87f511ca1e442e9860124e1044ebcd902c80e31914a90406387f2018c00b837707523cbc089908122aa45640b2807082270fe4031801706ee03a479783c1210245648a3966d014e0512031c1131e5e0fe40868405081a17d404e9145092641fc842837530760ddc0319152a10b10342028f2f02264514249907f006e42128a2cf2f228a42048aa915302ca03c485251498b4e1a1a8a2d14502261014c525145881a455a842d159078242048a99147047256bc1ab80f100a659b43f980a10f1541fe9a8908508ee41fc8ab97c522a142168a797c522bd41fe9a8846b20fe5f148a49084a0ff451483f58a5af8a45328a2d8a5228945268a498a5afb654ba089cf2f07f2160c2bc885906ea) (ReplayFast.packedGroup 6 0x28b62fa8a29813a09fa511c25d2519286617c82cb059a4c5a50bc68b05b5284e200840d1fcd2836065945a838308a43bf81c0941708a4ba049f982b2131a483d467120d279e28f92389147228c4c28991130218044f1c2293195228e053821d13c61884065988f1146281a4f1ca21259227d24eec24304820cac9b749d789fa63524e7c501280125060d289409397090c120832726dd26fe3bd945a93571a4c09e87d5104a240c0b3968b0d7a0434a6c49a18d8a1b2c3b5499f83b6266e04793de865b0cb40f249978b6616542e74995917e00f4948469d8d3a16fa4c9c03f01e256cc1b4498f982624945fd498784ee07924b8c3ab1e9125be9ef950092cf480c326915c92c316e4bb649558bba254e01a929892930c5c60449459f9a45fc0dc90348443088410f821d1511250612182410dee0c3a499c21f043a252a38bc5030e2d22de27784e90dd614ba3a1cc3306322d1a073c1b701cd0f0e3bf94e283833974ba0401b946227e43bf83c303821d0cba1801b116e26fc4d58941132612fc064896700d2516a45bc2e700350f0e1e189f8914308949d08e768c9316741b4457b8efe4f821e1c7432e710d7e0658dc486bb4a14ad3435b8eb61ce21acc33b030e311200dc1c1003509f601a931883830d641ad83c48037070450686490e86006c2609742803709f41ac835d0c2e10ac1ad835f116e053c24887590ea209f42bd827704de006c45087368037192400d8a330e86278c4eb89e712920f0c4cb48b78c921d0c26597428c9309f44a281c114190f0e2e494ae84fb070400d8a3306ba0d7c506899513ba28d49f4876f145214d436d864912aa266c5188a2d0c464a242e48a0b078609f2324c341133509f64c3851f04f90f0e1af835d003627749f48a29030e13f436d8a330ede26540e08a0d078625c4c68821b116e285c4cd83410c9122de10d98d106b60d74222899b01860d044b048a1a6ee4dba14ec7850ab909d63ac8738838328cc5188777038228d400d89dd053a266c19681a904ea1484516874309e2151449998dd12a50a760e08a3506be0d7400d89dd27d228a41fc8359130e13ec195829d145a149c11088a131922482450ca310bea09c49cf88b729dd0a760e08a350f0a006c4ee86ed053a1cec138971929dd0a760e08a350f0a006c4ee86ed06be0d749f48a2906b20d6c14e873704e209eca778209088a285c1e78fa523d64784ade90a8853b070451a83f906b20d7439698c9260107061af835d003627749f48a29132a28cc3b7896f14621b6c29a899b0682263a00dc01b114225bc00d81c1053a2654519876f130e45e451485350dba0cf44cd8a31131f188ca21496f8c0228c2450c8a1141909f613e827491430a74450896e853b0a744b7c1c1130d0a76516898f053a006c3a18a2909ea25ba4c7c4f100361d0c516896f93f20c549b049558e86266c4a98a3129be188c990401b803628d2450c35906ba2862419c33d0eee22823f3c3130695070600d81c114690f0e25e83c2838306a41ae835f038213c493784fd14525274333c4e7069f07f40f7c74f0ab907060e0821f13f107064b7834f12aa285c4ca8a330ede07bc4cd83170dba061419e835906ba18a446688cb0fce239c0e098db163d0d3e4b78995062e28cc3b786dd03de061419e834f1336254c518821d0192188c4b081f7119a5ae43f388171066199c0e0899d26660a24a488079006e03ac12e82532a0525be4ca8a330ede1b740f78185067a086cc68899b12b2285c4b080c912a525863a1835b06ba0d7c94a8a2d1c5e60c42218a370c364c5a4acc5390c9107be50681ef0036598a0f7c1a93191006e00d835f248e07bc4c3478f8f1e01ba0f7c01b2a1605fc62a896f146628b450689530ef21f7c18989f8804f1ddc2e4928a803728a40f7802700364f444a28959018228344c384fb31b2254a4acc1ef128a2564509895903de4f444c7895909e228a451989f906261dec0c889f9306625824acc4f103de25149e88a2914660d6c1ae8777132a256430d86210886285a4caca3306b60d7c4ca4959941a1b9429a833d004e0d6400d88c9118a219447493d91336030497a951491431884450494586b20d7428e9542926b61f426241ef946207bc1fc8a490df60cf45198743069e251449a8a3b139e14cc4cf89590c4608aca6f94af116a4e8c2e085c7118a1b8437192bc928b28b4524894512a526563488693319925163728535067a28cc3a194df116a26543488944932b1d0ca6f88b50a6a28cc1ad835f1446386c4e58693128b2314311899a83df283451881ef142e28a451686e50a6a292419e8a330e860d6c1ae84f30a8a22f44a29645119125163488693132a1e844a241ef9492268431081ef145126865218a3f2c3a26824e7c35b06be1a4434989ce83df28b427981eea5074a0c9fb58dd869e1f0ac6dc5f5013a10aac6cc0a71fe5575611395d4a6e30c94a4d4a378a6e14d451b499d862e4dc24a2c35b06be25124cac35b06be265470d899c8c9318a432458cf817e32124e7ca371c36273a13ec35906ba109c13e8428b1971884bba589186326242b57c64d3195591630d84428e8759145168743092a5abac44c77f0c75591624983c32c8929161198a44ac8b1d0cb228a0b09365e44519566386ba6222b22d64512e21274505474394461d0c24996631445))))) (q (q (q (ReplayFast.packedGroup 6 0xd0411b835f267a0ec427a87012aea21b446488690d1a2342499c83113ee0c444cc8341046e00bc83f954d0dba1ecc46481891445228e2fb822b117a1f1443e94e901ca038c01793af00f64a3a35ac5fd0c4608acab680c90efa14cc1a08847107e22f43e2930929be152c07280e326660a24380802f077a01e42d986b5118916de4cc89d10c460d2c115956d01921df429989f706220d049f58d9f27ba5004ae093b51cba17f43808847107e211446287c5261223b42db884b2666540401783bd00f21ad635a9402869726644e8862313ee0c441a08237069616d406489331146286c49b89ff148e14e43bf8d9f27ba08a4a6b97ab0c0217dc423883f0f8a21f4984884b275e385499982892ade00bc028807b12ea02bc4a781fa914724cc4cc85b5019227441a5862313ee0c441a0896b130a260445185390efe367c9ee822929ae5eac4c18847107e1f1443e930910964ebc70a933305124ffcab7802f12ea144483f81fb032226224b6c9990c4627dc18889c3135226b43008d9e92d727dc19789b2929f06243d94933869627dc4a78933066a26124a7c9f7066a262a499c9990b6a03244e8834b0c4627dc18889e513021dfc6cf93dd29ae17d404e884710fa4ebc1e68405130624c628e842c8b6b0d2c49e89f7065e24fa1a5c99913a2188c2da8931129e251c4b589650ee206144cc80d50a7227dc18882431266252c1a58847107e53249849513026e0a2434582cf05b6250a4b5c9f712730cc449f4931933203244e8862313ee0c4449886fb066224e49d5877f1b3e4f74a6b858f014e0294423883f0f8a4c24425933305120144c3485b311b2238446d92550f5a1e4412b82c912d25eac4d749698b9e5714037493993ee24c419889a8926327442da81a913ee0cdc49889d5140e27d46e287710dba087449c82e512d924e629c89990192188c16e89c526720b9c502493193ee06a419b89d10622266445180c90c4608dc9d5877f1b3e4f74a6b858f013e0294423883f0f8a4c24415884b26660a2402885dd0b660b9c16e82e5127225a449889db13925244146828f263d25a64cc80c90c461dfc4fb831129ae20fc9848289108e1f144258051266621f49ee80a5013e367c10e82370a725eac9d78e1506aa25a40c2818128fa551a4b4c999019227dc18894d7107e4c241448847068207ec4ba896b147a25a24bac13d027e174249cc21d1332032411b89e9144224e495e8a4d13a625d40c285390dc24ce22dac1a926424e0c4ee85b4a70727dc1958964a64327dc9908323127d4c8637d81a90b6b27dc19185b5135d28fe4fb89f513aa277419185b4947b28fca894a1fa8624fb4ae69383076655d443788690f5e216cae4849925b527ee4cc83410486056417189fb140a125c34893210a99279619a89f693a35eec50f97c9149626344cc86290a722704bea8a3d1282279436e8185140225744c6821d133218a429c89f706220d041218775146e211c41f94c9118a04dc3458a3f05b62742beac95d131a26644fb83110682061c36d8a010eea28dc41f88c5147e0b744e857c993ee0cc44e057bd81de4db22dac9990c5214e44bc821d138627dc1888341066e26a417789410eea505c4dc8847107e210436d84fd2146219443e9309118a239c38a859727924fb4ae685b50c824c9abddc9f7065e2702bd9c14902f93b1e02e8ec6a77b1df49de5777814e4beab5ec1a50dee0c8cb5e576d834a1bdca7b846506150cb60cc832cac07580c1fa85ed0e7538ae06c802a864f0c9cb8782671c56162abb4c0b901664922ba1c7310ca659bc9a9573b830e4d349529416a67b08ac99e41178002002c08b556f81ca038c029802f00f601bcab780aeaadb13fcab652eb844601a497596fa90c30cd40f445d3808e548a2e8c8612e5915862e985610ba1179e01885e6ae3f16ecbd954d5836a1e2a00dc01b29a95c6600d98b4ae0f006cb83570f80365c7ab86c01b2f795b5e00d98488de7006c37941a38036068ab5cc01b30e5513600d944cacc7006cbe4565780365f52a27c01b289d390600d8e40a80f006ca03532580364c920f5c01b03d54c1e00d930682ab006c0aa414980360522924c01b249100ae00d802a8b17006c2c5550584665412b22c41925a1586eaff961b0cd1589e3239520ac3300a400c8130ab670a343c555a989d661eaaa1c20b2cad542e26283c8a8a71dc4a29550384520d324ebc31913ad54063119888a9c70ffcc0a52e5845a4b92a6cc2c5271d121e2de8486a93b196cc4554678b425da2a0fc22d30d54f66047985e823712cc08d53a1882a618234dc69b2f751dce3c08772a6c30c9cbbb5339867e589a932c59f24c9246e27e891a864b0c94ad45327847a4ce234cc33f0d314c2e0ca970c945b0364b8749f792a227dc5168a2ea52b4f442624a2d845228b44cc5291894a5ce2946c4a52c3226ac45c528b8c460f0a937c785283d45e62ae8fa583fe0b6a516c623145a5d027a4c623274d39769da930b051137164ea81851301315631197749023188c3be9333102218e2622c9810a0627fa524c847068d28b642288ed108e1f144cc82412e7628b4a0a4a438daa1b6c36e96d6947f20fc984884706820324114891314770b3c0fd4a378eea535ca0b893c946b08c428f8a3494470bec51182fc946b1e1c2ae4a3380664c9a518c5f70fdd) (ReplayFast.packedGroup 6 0x2664064800113ee0c444e18335065626a44bc89a504522704311877f277611bc423883f109226b49848617122609dc02b84711371015e37281ae805327dc1988a06804b27dc1888999004a24ac49f895d0ee2252c1978323127a28dc4a3821f1086211c41f88410dba061441287e51056239ca5b82fb04b6097402b86010bfa253401493492e9206fc01b95bb05ce0b9416e87b312c624ec4a1825329a100a6000850309fa00a44ad40578dba00044fb83110e2e2c7c4ad850509fa2534014ce2f12ad009651789f7000200940148323065e0fe421983111332015c4bf89d527764fac423883f13c221949848e2f2666277c48a93c880af1dc44cc862313ee0004012802906460cbc1fc80c908660c441a082430dba0f540a182292772211c41f88492612244c02b89890a6a06440fd88c509ae04dc34582db12f9015e4cc862313ee0c4411493b9107e4c2448980c9144e06144fb831127722104473883f1056211c43286dd0ee2266431183410a6a13f41ac93c9118a4acc02b83551445050e3b88999019227dc1888341048608dc49689811b8a27f410e853509fa17443f2886503f6626c4ce93c9269a03ac04f80a50c7221bc40f87fd0022091402b8143053241a231cd5a705a61e8a2e8c6dd0ee226643118341102a20c4464891329220b3416e89c487ab1dc44cc862313ee00040128029065e0c4471783d50c72205441888472666244c9dc85d113fd18e64fb8001004a00a41978e2f117a18e44ff8c45272918e64fb8001004a00a41978e2f07aa266418893b9051a00047178a2a851b211447687710c464faca8a86b50c7500a61fc8999019210cc4fb8311138226a4311877104524ee4423883f109221949849333122600a419480bf134a1b740d789b90a320f8c21685f51b3d06be4cc8341048614d40c888c503f6135c345813705b6268a014c6fb13ee0cdc4bc82ef128224549e489b8804b266406489f70622090c0148021004a006431c89ad125e284419783230c461dc44c189ef13b208749dd86dd030a52dc12d8847107e21243e293091056244ca4881af0a6e37c4507884b1466056414689c6835f1b744cc83410486544c0fd84d7035d18e637d86df0c721a5236fc9f7062226644e0832f131a280405387751d711a564cc862313ee0c44a5586011b3e260231cc9f7065e25b22e8c533133203241a089f7065e0c8c4c08a4313aa37144fd9491143227122dac3a51d85152627f940089af28ec46644d38dd6593a268c7710c02545208dc467023511c61f18517085911be3bf89f7062226640538eb8889f1eccaa64439ab5e00cc3f987fb0fea49543d6879125ee0b244b443d782b20bb21eac22b043a262a1afc77d0c750d2e30093a6859f13f4b9d41af8d165b4c4e3400193ee0c444cc834113a2188c1a585330efa10e42da80c9045606bc0008d9f27ba5004ae093b51cba1034423883f108a1f1498488ed10964ccca80802f00a217742c785b3077a182446c88e111b649f492a87ad0f761e44aa392f700de55342e781851432577a0d7c22b01921df4299862310fe21dc40b87c7116a23a4999828901ca038ca6f854b2a2a18ec028802f081a17742c783bd0c122364470927d24aa1eb43dd954725ee01bcaa68185312500064e884390b6a27d41a5822b13321df42998623275e38540d7943300024e7c9d184d109a61742000c9990a920f541eb8355019208dc0009395267a20a46da88b5005e014c2c785b1113e182495e88d90dbe062422784d6800326642a4822b09ee1344269800129c211c492588bb2d0900061aa822b133203243be85330c4627dc1888341000252bcb42835f0b1e22d40178053261220ac462907f14460a22000c37f0efa14cc4cc86230682090c24980010c764a2447888e90d1611bca649309026e0b3c14440018b1e16c41d8928111b2238446d878d0f761e44aa685cf0002125c1c4454987ae08ac064877d0c464ccc2a48815261222f43e288e90a96453c07295150c7600bc2c795ee8ba3124c1bf89990c460d04121944b0c72510c478868b08de532409b82cf859e0b6c24789cc88e308ac4cc80c90efa14cc311834129c251143df944908e24c244628289059e17420d7c5b513a210e44fa93af069626643be8623035e205447893332a2a18ec2c785b708021014414450d8a0225ca0d7c99913ea08ac06487c501c603943be88bd0a96537c2998341275e385403d840307661a5423881fb035e143445492852fbe55d440846958192188c34a88e926124ccc144957524f64b6a34ac6232a2a18ecbef927b2a5d16deaba928524d110e64a8834b13a216dc115877d133210e4a0d80c90c4618e447887c501ca00bc474930910fa27dc1889345274655b450f89f4887327d44cc80c90d2a140c99e8623282622d4984828900a220ac115877d117a06a42fe853313ee0c441a0843906a6290c4648a3f030a288a34ac9990c4608acab680c90efa27d445193c313320324311822b2ada228c40a8289266617dc2fe877d0a661a5443f87c701ca038c028892d12651a564cc80c90c4608acab688a3102a0a2499985f70bfa1df42998341046e4ebc70a8355010a016443483b51266538441487bf09ea1c04462886d0d2e1a542e848699332205499993af010a0d5470a80c90c460a242d985f70bfa08acab6877d0a66)) (q (ReplayFast.packedGroup 6 0xe4c2df4a3d844e294a51dc6f32d9128de32b8a2f82064d42395c72b0ad928ae2a88234944f34a469885031729288e55484a51549288649f83a2943f1aa4352858a94371bcc50bc1a309d917b62f6856c942b1ddc3bc8cd69423085c779815a941f1b1c366856c940f1ab42b64a058046056a34cc1870d31280636486d10ad927fe11781e093df27bc7e649fd9caa357c1dd8e4c93f74df408c49e59e7227948c049f5999a5bdc5b649efa2fe45dc81a870722f527a60b88177042d27961da917493c33ff4b6e8fd893bf16fc98349dd890e12041e349db878a11fc1e549d98c0e4c024eac47b13a722dc29349d18412273610081e4939307540e58216938f4a3462549c588d613124e1c4330c0d27062d990d4854f0a9c2c549b98e46193a4d9c5931f5126be2d398ba935b4c1c39a49a993421fea4d2c1a309d511a600f846893471bcc27349a1806e1f3c3dd952a932355f4122498d8e261c4490b49898b36167c8334985a50a2204bef800d08a5260ea7b95b091df00e44778039315526062ed95fa82db176c0b6497f8cb20ab24bec239047641b24bcc645264d25d62f683f689cb1394aa149738e26158a4b6c5dd24c125ae8fd9155223245f4b5791e292d343bc86b871321d5230e85b90b30e26422a3dcc07b037200dc05787b902291f2637984ec8e0f03c40dc80370e0e1f2408c45738c8a2cea22bc5970bb60d542678645118615cc435888708ad0fae0d183eb013525962b6873506860cda0d0c1a112c706740154097812e0fd24aec345029a085a4add2752e39255e2d0967892a30824987923d0c5a11224a7c3bb28a925362c89250929716749c448a5914a202c3244947804604c2380c7010386085a0a9c48d268e054c0984943812a085a1f8c3f307e217b427549418b36091a067c0cf1d8d24fe067971e927b033c4d0493b819e5a922f0c0cf0bc1044e06781129273033ca5f4937819e59da499c0cf1da124be0679744925b033cbe7492b819e3a023ffc0cf2dc9195e06786568c9f033c327476b819e5bca350c0cf0d411c06067939c8cb3033c32c41d1819e0742081c0cf020518e6067942e8b87033c99245b9819e1ffa2b6c0cf0ed5085e06782168ad7087c189945f26e514fe0678ec7074500160068005015514f65cf87008a771e1c2599808886b19542e1435d86ba1fca139d39300725552106c4951a3508162dc87ee81eb2bec594831515dd033e6f980cf1ad203d41dd8eaa81eb5154067cd69006603d41028eab1b82033c0bc935b125609ca102c56d01ea04346b482050ad63962102c2051b2e3acc1fc80330a7614fc9c987fb0f9e1eec10681a9015a02bc006811102ba01a426286af1d56033ca15420d87f210d4752853b0a7a0834b1585290df64f1c2ed8e7c841b0fe421a8ea50a7614f4b1493930fee23742cd9869278e387c2ed96311ca1081608684351d4a14ec102820d0a7a1494293833503c115ae21a856b1d4915b66b480f5086a3a942b68eab019e18e472c8df300820eecad7942b0ff61abc3d692d326b524ae1d486af285503d607a8e9c921b1fd43c895f081eb03d46b447558c9a0a6a07ac0f50eaa14ec29f876385ca5cca3aacc310a7614fc109cc2d092e30a207ac2e70d5e24341098755040a1d8c75586d3019e245407a810d02ca05f456f4915806650aa486c3bd1d5523e62ce937e91e319146f548e18b021a1246dc3552e25234616495329193102cb9f48bd806623e2446c70f25310d9607e98b281eb10d4752853b0a7a3aac6e080f51c1e22346c18dfb2ad6076c6f2812f0a4e0edc0ae83f906ca355a451d27d2a8d1c1e94288810e0d115ebef800d08ad21b62cf976090d3177495e4811848e1fe43fb88e511ba1d76338856f265508de11b8b768a83164c01f836a886b10d42a084f10eba1d5453f886905822042434c7550eba13c42a0886d0e6915062a088692c6521b630b843490d3150429d853d10d24a4c5c848698a7614f46ec48118a8214ec29e8c2d185613dc5a347a3a96a0d1a36fc03d2855174624d8d168a83150429e85d1065e30aa2e8c5410ba21b7c1978c328dbf0cd42a045d18a8214ec27a832f1859150621a84f1040a0834c4a44d79176492c50e443589e21d743aa853d0a821e8c2e8873b0e724b4426b93590dbe10d23d1c4d7066a174238bca9f09ea2a6a36fc205041a5594b1c81e28ba3174429d853d0dbe33b221ace7d1d2e10d472c47018d6a2e0427a8b7c8dbf33cc27a8cea8d6b13dc2818cf889af174429e84d70bfb5d2c5bc45d18ba239f41fd8e590bfa174473e84032aca365a34ac7ad0bcd174699a85d08c73014470745fd8ba23acc2008e7c8ba314f42a093112c4a1744733840d1b15174620384091b49135e29d8b910a7614f4bbe8cec88e30b6c16f82ae88df0ddc1ba80130aea0e8a1eac4ff12490d66065942c84a702fc0f4423796aa2d7a0d7d0a7157a0c5455f414395aa12945f14057a50654ba014c59d080e1c34b1f890c804b0ac415682b324e900064fb8025000224e44b24001804a00044fb8057065e0c8c198802913d2264452581850452266406489f706220d0412186230efe4eec2378847107e2854984882b12264ccc0a18a410a6a4b8437281fb1432231409b8a1713a5050e3bf89990c4627dc18883e31c5e291c9d88eb91b3e13c49f84057804a) (q (ReplayFast.packedGroup 6 0x1dfcc4e45ef8bde1be2b19c49f1719229e0a78a4b114e1d84c2c978aac63169cab04213842630c2264c6210991040e0818216900356bc400879eac5750842c54437879e032c21b4975811e25d2b14c48d2e654e6e2b6893f0d5919ce00998068cdb4cf415845658ce615943364ae19c2a032c9cd4495892a128c57056258c464e8a80dd33d055d403e72084429f973f6c8b6900f03723f2a7d7cfaf036e406ab0ed741069a5b0469b4bf597ea0c5461f55dfac3a31bc18b8cbeaa271d0c6004b11abbe3332561cb11014e2b0a731c6fb278d2d5ea898b571cc632baaf1d5e307493116622826d3089577e48c8c8aaa23544460b55719916334c18c8b6caa2755c45ab4aa19542296424f8aa8870316542d9838095f32be4aef95128ddf01949f486ef056149a601c973098bf04f462f4ca18c0230fa5e4d77d172121e66508bc9196621e46374ca5994a32b424f8afaa36742a420290b69b2f365c84051a18b3e48ba59ac6230c422cd28a1d1fd22364794b57915696872ff45a18319184117a62f4970d071e0fba34dc69b0b7649a2885d14323664684b57910a973f2e7c0f055ef8efa1dc46954fdbabde3f6c0dd8f92ac3b2d745b355ef837a06dc81f55e3900624faaefc4092efd57761c783e50b154e7e103939e83af075c0e68216ab8f27dc0ec9824ab8b1bcc275557d8eca1d5c36949f393e613129c3c03f270d4cf6080933ca18b1c4c8625575947e4c1aab6c5b9026140ce3c387850d05403e80794552065126653a8a51093229caaabcc3d15ca126461a43ef8bd20fbaaaacc132e722fea272d3e30b065f12081c4e5020555462f483f4962b425cc3c8fa68bdb5b1c32745e98bd217b2584cb151611550e61689191801118e26d8462aa6710ec327552bab8e60f24cbc7f50f22265aa89cfd708064672a7bd1b12e7e42e2a74d8993079539e8518cca8ecf11142218201041e1d9aa70c5ef0bd6283a70fc5752bb9229e4538e1ea98b47ec90590b12896502e6b0904e8e8f1d1ca0554c3999e2c245e7939d191552fe8bf8ff3036e4142a5bd68f2e651a6e34d970ea96b2d84a57cac517264e7459b505b9ff606dc82d54ab8eee6272a49c24f0ad9523e28d81e886030c04a3ed5e30561517e0cc92bc96732ce4ad8544f82d66114ad8544ba09e3fc40db917ca58f1c3c9634ba18ec21d6c3308e40934306dc4d04b39b08a58ba4b0c0ef00f217744b04ac995922e849ce8b38a89316540f6542f8632319a934c78324d150b612081092aba09940154b5796ae2e5c18a8b60a83b2a1c48c8aa4a827080c0f0540397aa33bc649939d1625161e2c393632e0d5006c1691a8a7e3390422453c3ae0e4ed63ac875b0b7d13662c184d8a75703bc9ad539f83fe0782238c14d08e101561a98054a73b08947a4539593ee5ae2452c03f11494cd62cd98688d6b140435a46f18de24cd29c4c0452ca14e0e20d899e890f0174243537f89b6104c2bb83f5004615e4233537d800200aa9b9c53729254d6e1aa941c92b30d044ac5359867e577a0c4c23d03114d3619f965c81cf00f4073534b862e523a9a4c22f2f614d16121944e8dbf16cc36f52b3ae663a62282d2b30a0a2e424ecc3f913b14c4e9899208854f00ac0ce82a69fbf557413396aa886f10dc2084afd93ee501c4ff4af9a3ca3fcc1ff91aa95db3f7c9144ad395fa2bb457f8ad32c3a2be25ffcbab17de300c602961d17fd0a9e4fb82a706194cf608282169b8b3714877533585420c222e8c5d11a5139a66028e6917e914162828d2aa64f0a7c1834c7b9a5631ec18a8ca8a64b5e149025321b182322a153c267054e0c2a4a4c94917dd4c7ead896b526bd4c3e924848c98eb0c4c63a52d3844e2bda95ec09504d54ace2a194c530cd0836250820ca527492423b805e8207040c089528f89fe32ba941c2110921292e525856ca4f7420485790a920ee5abc8455269acc6328c38c856ca4c3194c16352518e1e3dca5cfc19b173d137626e8524a29f087c1a650d58eb61cea853c121025200aa5cfc20b2a8606645cf4127a3063f342059166823f049c08f802aa12b555c124507fa09e42c490492052dde478a834c93f0e55419e02397ae9fb316cc7d4c6471de70d54aa84ed1876a3c1a50dc393072a286a763c1a309d13ace103809b02a93aaea2689369d4b0c340ce897f06113a762d1867e9d2f0b1ca6182b09d0316e40964e7d99da17f684a85fc9ccf1decba44e598c9e19fa728c4091d4139361db8ea69c3f24b4be8858a8d4f1a9c2df4e0f8b1628fe3538a3e9bf74d2c7d34df393ee5c6439b4de580ba053c1d348fb91f633c26ecc5750b0219fa6e2d0db07fa43926e0c05f034536d685881652025369660e891917f925861a989609b2f191c85c4d8ba16e3e9c20290a89b0714044924acf835e2b3a6b4c64f0cb20b1a6abcb410a02304a587cc31317e303a586cb0f15ea2b04c488b0c9a373224b9c8cc299f3011cbd64cd7894a30b265dc5873102525265ac08f0895328eb3186d2988b1bdcb234b9f8bc21be2502c01d14092e0632b93508e57033c1d247218e421caa5bec5952f492dde25c985096ab3e9ca2a8fd6963f32ec64d8ca329ce32d255ecca7192613cc6544a9b821600aa526c5e30de2162a525cef30d4e162a523cafb194a12646544a438af21182520ca63150e2a94b488aaa947f) (ReplayFast.packedGroup 6 0x51840f3817f303e29c46008bb315be30a4111833b0192523230ac1e9092613140ac80fd300e04c494e8e1b002a0e34c3d97b515f25b521cdc27904f608640f48179247248fc4fb827105ce04a415a98c30c2a132c263823128c2079c0cb944d00be0e6cbda93d130f62be466098492ead05a607a8169195632b45438027189505a607a8ab70eea05a418a80691501185610c827904e209ec0f482b502520b740bc923f13ee17d430a8eb3046251840f38197289a28b4bda987b15f2500a759c3a9318607a408684931adb3f2c07a8c7b0ee6575230ac27904f608640f482b505ce05e49e884c52e06184c4fb95750e721d443a98661147e5c3a10cc2190c2a17d45a38c01176630bc3a193da96cb055416d46158432185c30a8b652efe318e3c2858496cb2b7c5388c0f00d2420a30ac60d0c2e184c10c827104f209ec5b28615097a5dfa5b2c4bb2efd1856a45804913ee18541768c6316ca32fe5a38c1b09f630aa5b2c3a916c9277e39c875b13bd318e375937b026a139c0aa81a3145a3b9255cc62317551856c0389f705da0d1450f82db02b207fc1078eb3098a24bc27198168433124c13c827b0bea0b9c16e82e504322ae430a8c63197d353eab8985e997f530ca5a8ed9197e5bccb778ab700d213f45904cbf9db23cfc7ed83bb20c206dc8014c63899609c413c82b5069e2d5cbab985e956f34bc6988b29156e1b04ba346159572086417282dd05ce09c413c827b0bea18546314b6596ca423a631c2c72e3a0ea46318b652de62d540de94ae96cb3e345b2901720e23c2c7d5907b213242f40788d6d00a20d446a74b65a8aa32f481f8fdb2d3e46d2520cc8314822d94b4193a325ca188c5e14615821a0ad46328614869f0c241a783068c2b09c413c8c6316ae0c2418392410eb21d3c3ad81fd040e15745ab8343092609e44fb84c52d061244b5c86152d4132f6a33859f0b2a4712632d70327f5318e1d48fca957309e4138927504320b94b688b570bea5d5ca614ab7956e32fc5978d3b18ca15ec55c4ab78b92318c65e8b2d23162adab68d27507525a8e5ab8fcba11651548b34b3597262b145b08b352e4a4e9a5c8d6a309d1086617282dd05ce09e413d85f50df6185c3068b910f0a1ce43ad86e70dda1bac2ae821904023f2c16382b100460fd457c8c9319de3d245ea4fcbadb60fd457c84471f9633046788b13153233bc0138c589f9712c45bc8c9319d22a646778ce118b2051cb684b918c2e184c17282e7092609e44fb827b098a132c1d498672aea1ce43a98a3f2e1e61acb6a8fcb17225ce45b04fcbaefa3f2ca0e9455014e3eaac35c7390ea20ad4b818660aaeb1d6caba4ac992322b22c33c6170c2627dc37587390ea21d4c51f970f1476116c15a82a309ce4dec09a80491dca081c516802a8ab70c24183874f03fa156ac30c4bb09660e82c2fd08f19a62db427e8ccaa2db195c9aa4f3f9e7e45b41dd918e9127224c23a508fa11e51548b64c7598ea324294ed29d2645616e61984f51855616661584f318352f266168b470a02140c60d8617186517f62fe8bc91cf961266798c93062a31dac19cc01124a30b2b41cca917220c646954ad995b22b9c18a8ada97eb2fd4602566fa4ea5c7418483070cb659ba62dcb172d06316ac16c19b09d15b56c168cecad435ce46258afb157a5a82282c50530cd5756aea97392da960b66778c9325ca2a62c0ac7590ec2292abbfd77f183560260f38197280d601ec03971c841b0834bc45807a4ea4b02beac60f0726469432c9706afa35cfc8b350bb8682616a855c0a701c1420e6008c1b14e230bc5a38a0b014e627a83cd0bb20f242acb579082ac6758cc5ca57cfad8e35a2af0d0271f2a411caf0903caf7744248a097bb23395f2641c8320af775abc8d34ef181e23bc2bd8c00d30d94406aa680af00f64402bc2d3471c9b1d643b087651495174672a8e4d1d31025e2f28096841b08342e8495b92b65572bbfcbb3168e30bc616850d14e15de613c89f704e2498493a955d058e168c32995612bd20e4cb87574b872609e44fb860f2e0e46946b45261ae3a4984233469b8b461b1ca7485e10d355d1604c830304d55b260ea81cb12755946b6486049e2357c42e685b31e214c6601a80512631592e018964a94c308ac530528780a216cc943562b8bba176c88046398c725944b15573baaba1bdcb8e571fa60e1cdab8bc0cf042e14fc06b802aae27033c10b80910055250e0488942ac5718e4b15570d8ac64b169628940adef176c9e34edb845253024f0c9e12dee3b9c1db8edaadef0ee41de8fdcade72d8465384fd195d5bbe5318aa309fa2aaa9f0c06902d1462e3bd93e083af075c29749c18b6227025cfc219173e462a2f7c3030bdd5b96c22852481b3055c06c56dda2ce45dc1fe9182ada7357c6be870f1af1559eab388de996b022465a40d981b25c5a52eca5d14d5370610382091b815b269588366a76f540c9db9414ad7f024c10b56b98726293452551a388f2468ab52d77906120a7c186802b040e082402f5287a50e1732b48d58f2d7d5a163ff80c0acf32de4649831318ed59de32b8460acbb099cb90565184ce162ab27c013074935c62cd8d70a63f09b498f5647a4123fc42069204abbf1c3cb254af381b616e2567cb59035e12945ae41af835e2b3c582831315e52d765ae95de8df3)))) (q (q (ReplayFast.packedGroup 6 0x5bd49928c5286bb3cfc1ae8a68877f28440b4827904e2168c4dc867f26821a0c16195cf0926198c13d85f5120e0b9426593cf0d323b0cbab837f16b62d740d785c92e4a1afcb0f8909151e20f403483be9cfb06dc80c490789261e242a781e9198e5d5c5ae8b5b0b92241c35f4cc783d21a62508c16904f209c42d189b90cfe4d0434182c32b9e0fe4ab0937704f60ea41e282e51cfa28442628ee5255249ecb9f8cc722cd3b96214855d040654cc2f64a11878a0ea413d804904f25d2c1ca8203272a284273ec3a90f12153c0f496a2998f5cfcbdd49b9892605a42d1937704f227dc13d86170c1a1cb43918ee5198e1a140f589f90ca605e42c288612eb226e41058e551b26394409a8e7c9373168c34286530e461c6439689b90bda10ec57c84e71cf9331e77281690e461c64396827913ee17d433b82e52e1e132c2ae8203127e3b0ca614c539912331ca318c529dcb05a4391872d0c1a168c9bb827913ee0f1477281eb1de215747d296409de305a43968617092609ec7788e551b263944b6a4ef182d2168c13c89f7078a3b9434286530e461c64396860d0c2e124c13d89b90bda469421d84c515f2139c0bc88611cfb39f46d24ee58e461c64396867705ca5c3c49f83930406157426249f993f20bb26fdca4f274d35b6bb792d091d723ac5ad46a787321a9a6a7d7672a251a261758688997b39342464c7b8a5e0f745b04c65820212425cfc94702f92d860bc89fe938f13c4c1949a182de085a4a3c1d3038e085a37cc159300e4a5a0b4c1690c2717d42ad45e9802a251a10cc159300e386a0b4c21904e209e413d81690c26185c20c86f907f20b9c17285e92f421a6479e89e12cfe5a645ab8d9d197a53b412482ef2cde1fcc3fd927d13424cfc7c982b51dc91a66ab88fca8c2705a410c827104f209ec2fa86f905ce0b94a618f3d13c2500c30989c70bd25bd4b8a874f297603d42539693195a4e745f146139e7a27dc2fa86130c1a1c7c39485e92dea1744966855f2cb207f452591db0c3615ac053869896ab029c49b4b11924a4c8249bc93714b1298e9d386230c422f6249bca87154e4e7453346f982d20f2a34ccb9316c208a49d3456b950e298c1898a8082d30864138827904f617d4249869902d20fe430b841905ce0b94265854f279e15acb3f97572d32367465e824929da2d5c3f982ef24fa4cfc8ce456b89e22db46458b1119a655c410f851129cd05a634c8493043209c413c827b0bea0b9c16e82e5099615442b593d12616136474b810d056a630ca6181692ead15ae10c869905ce0b94265854f098e09c413c827b0bea1be4761975708ee500c23e89370ad6271e7d5852c8ad70864289856a926f5a54a5a80a7036e2a9c55485c920a515ae10c871f1d8613c413c89f704e209ec08682b52db64dbc33098830ad65c3c49f8e5530fe364a37ccb6d1916333c6608bcf0df22a4234cc21904f227dc138827b07521a645aa89370832147c17382e5078a1e242628477072a3f6c15a97d50092080c9ca493796aa1a6410c827104f209ec26c82e705ba0b941e289c70962154428a930b08ce3a5c15a81c707523f6cb22843d0722295449b49c789b20ea424984f10a4a1e24262927508fa0e347e58d6d310a31ec4e3810d173d271e63d80f50ee624644e38cac96ab1a641d48493043209e4138827b0c2e1c7c39485210a365b5417382dd05ca13146a78f8d058e256c1e2838d25a237ea34cc3a9043209c413c827b0bea1a6430b841905ca3bc42888c651f962d5c1778b549f2740ec7c998d320492d56a5a8b55036e57848094c6587520ad46328fda94230d0c5ab8a109fc32a1c555831914c53f6e7e5927b28aa5eea778c3a91de214a234cc3a9043209c413c86990a5a3bc693a96a294233954a2a8dde8d330b9416e82e70752086413c89f704e209ec306871f0e523f6c25885510a260f1480b8f8d058e0a2c4ad86991bf63844b22843b087a620c1c8838f00465c3c5088a559caa51546f7469996f22f5454c8ceb18b233a452a80c90d3137ee37d827913ee09ec6fd9455197a092472a91670ff224fc472970f0c7e19c482191b91de23f8280bc6fb09e2043415a96db26de620c2b58dfb1b3a515465e82490ff245048d888e510d915ae5bc8cef192633c463b87770ad53f6e17283a909260864278827b0bea5b54a0e94b5014e2d527d5d27516ad2cbe5818b2f06322b3279fd1e707763d72785c6b92e61353e13c89f70e3e0ad46a783c49dcb44fc69e919e9d670d441ab91a69a9f11f423b83930cc25c3a56ec5b30c7908662fa82190ab729c46008bb3185e08a47a4439b95be30049488c2c8433086417382e507360f2c98d85e887370b9416e82e7043209c413c839b0ab6256c2f485590aae07f43a78785061a13ac5ab8f3d1a9d156e13882790bd2156c2ab87850c2b2d5c79e8fca8bd35294b7a8ccd1916333c9728a9087370f2c10cc27904f608640f48179073617a413c827b03d204342498614956f5f448454615980230bc3bf86148d132b745d68c15273a2fea30aca71181e30049f08ade8bd30e6c13c827b043207a40bc810d092609c41d4861505c61b4436484bb0d12630c1e28d6d04f209ec30986170e724dd4b6a875f0dce17a457c4689a9421a2432e94ba93bf27dc30989de8c2b07a40bc810d09260bb430a84b10462) (q (ReplayFast.packedGroup 6 0x178c93a829f08ce17f48289211240a47f47b6846d2165178ead182b08a63178c1a19241077e3a921eec9490d110d6e13a878902d24e8413c827b083e58ecbc685e306b614bc1ee8c7b03c2131410191a30bc10d6e13a8169083e5e3426c93a106b614c2344d321186114c62f1963b083e09c413c827b24e614bc1ee8525002e27fc03282ed0df24d421adc27502d2107cbc685e32c761e249d0827104f20b1c1ad83bf868a0b5c2f0435b8a5e14944ad806484eb09e400081690b4a1834344827506b61e0c65183c113bd0d6e13c827b0d12185c0b4871f2c7207a424985f506b638ac5ff9739167e2eac535850d180d0d6e0b4871f0c2e58e413c860d0b4a1a2413a835b078216fc13d81e904e20b7417282c705165aac24985f5098a60bc6b692d1172217f41df911b050614c238fc61305ca0b7413c86890df609ec2fa937b03d20b1c64183c90e3e53147a997332db20e34531471f82125de2344c5f50d120b9c2ad46898e5205a4b1d84f10c1a185c138827904f616942fa871f07821a242ad4699a1163ce48c291dd21ad1a26249800105ba0b9416384c50516256c7268491040e07fc1078211273e476c34c861b077f320c5e38689077e24da38fc5f50ab60f240b4963b0c1a09c413c827b0002169416e82e5058e1c7cbc591a50cbe1becb9994c49ca342c4905940b23f51c7e394860d000205a42d2871f1ca20844aaf8cbc8e3f1c7c39481690c2e4e521dfc0c9077d2f1e6418bdf2e724e8c5e35395ac7649ccb9980171d3235a449980252976149a9bdc61726eb58e40b45363888e111431783a4a6832f248bf532593a20302990d17d23021ae48c2530ba4221ae490649798b2a25e25a7ce41088d2ae68c0894518622ae42e48b4e8e0f08dc5ae8b5b0b9247fc829920d1fea1c1c8f352d1a1ca407c7d890eb0e0e439a966c2dd058e5a94158529da0ae404cade904c8f73100c3dc528d9de22512298d1e52166446c908853120a1298615a8a608f934fec0cd87c8a3bb167c7014f81a3ba3e028ded429242946e67b490af239650a48ff42a981fa04c4099817505c2528c1544eab808e174c07f817502f20dec09983c903ce3aac0cd839527f5287e50f8b3c82a71a8c0a9503ba07608da8cfd3b50b15040e23d84790205462e3c484c5302a12428b6c0d7089144fe1a182a8a2171d6c3b082b52dfd42f6b6d9705261d1afe35f90b0a087410c5a7509984620782847c64720f1420e84581bd1f4d41ee5e49204a0f355a412350718402157a821cb31167e4e7455d503fa6ba124281dc1af094e2d72812d03d20a60eec77c501980f20d4c0778a329b8314446e084eaa02f010c09682e524693f2e100855c9f570c4c6554d35ac662b12578caf1159533f667e84fb1a690fae9b1968f0e82083c0ab83ea9f4b48e491f805e8ecf56c43b34f9381223cf602d80da9de306ec0de8f94854f27dcad88099054d2736224895113993bb60949249128d3b96b60822695e32bc45804ebfa06a409c81690472d5e4132113c2272519335e66b8c309d5727dcc04934889af135c2a24e9782523aaa728d575149538ae6188bb5169a30f460e94ab14e91af63bc86bc96ab2d54a014d4f8462147ca514d05856a6112663c51f319d329e2a7949298eb563cb594c53806a00fc7764c0d8d7219aa602c46522da0b1a601c3dd15fa14ba5ffcc1f14de2ff49728c1c90470b944114bfb816602e40154bf7816602e45f8c22f280e5eca5f7cbff17f92f365f88bfb06262d023e4d35527f616043e44b67980257046164a6182f257f230ac2e105c60f5a110c6152e72088453043d787ae13125b1cebf25ed2d4e104820103c12a8e6828aa3194e278c6904b3d8bd204c40aa80fd05b52b26b7a8ac9076e0ef47a34ac9a35a0ee47b74ac7894e126c5634237846e31d4a1782ef062e08da55ccc0d14da2fec4f18c149423460479c908b285245d24a4d1bd12922cf24dcd03d28aa404a484c43b0789241e38895bc907b26ac42146898d125ce49d38cfa8f43301c5d58a6b17de300c3d08c04894b249443c84a515a51b369858e9681af035c71546bfa8aa46a234dd21523620eec7b9435b8ea60d6a34cd33d12651a2664b8bc12c4a325230acbf71cd25ce455c93a2877f320c1df97390a8e22e445d8825249628740538b6716a65a2c55f43bf99060efc07180a715922d8a1dfc7c124962094422961d189e32e4b458afe86bb1d4c2df42758ea209d20b4c27b02d20d741df86150d9e0f2c36682790d123cf42e8897105ce62f4079864f298e10ec21484f11a9e60ca344c16906ba17d417386cf07961a2230ac2e729d10efe0b4835d0d9e0f2c34c83bf0c291a6630b816906ba19ec36786cd04f227dc2e8869b12e11856396981b0c2e17d46448cc5179a330c1168f48877f05a41ae86cd04f227dc39686170cf61b3c13d86150d363b0c1df46159caa39446c943bf8d9e0f2c33d8c0e86bb05a4138827904f60efc34c95cf0c1e168c33f93410d060b0cae783f92ac20f2c9bb86150d7e3cf42e889712c925a6472c94c7087610cc1ae97ba8d7f0f2c4fb8cc7255220f435f98a90abe59640ff8cbc907b5e0c83c973f221518563c497a10c291a660b485f50d3219dc2ad46bfaf125e14a52469982d21c8c1df872d0aae168c30b83cb0cc609ec34282c310c20b7417294a51906) (ReplayFast.packedGroup 6 0x204213ac6b504e90c0607d9836812b0254180462f8c5e1a9a4f3c5f12e89277e37a965c93bb08eca6a49d5867a28624e5c013252526462bc8cba92f3081c4ea401b8482006a4a2c15713b91c0602187009023165c4084937811e580a193c9cb064d24ce19f9372925b1e0c6f9461f8f864ef230ec61d0c3e1fba3e4d85b18591ee6351935c8e7301ec37c47299632341c9488d0a8e3f02fcb594707872245b237cc03913211bc6a2681e68d3b4a34a5f469981f21242330c51f03d1197605e80488c1f32b4b9c8d28812f025cb5f98828ab76164616414d9b56574c0a689388a63335c56f4521a4f63afc01e95090ff61f3c08c84d981e203bc8a943eb8ea23932110c2211cd10aa60538b4684eb5ba467e409b800205a413d8279013609d411882a9082a107c4f397a104a648fc0f380472f5e51341e0805e861b12ecbb342a9813609d4118827904f605a42fa963903d2148426c855b05ba1b3213ac09b04e209e400081690b4a0aa41f58415083e185c13a86af0f0e606c2ae837b09660804009936330c20b9c186894914210c363c3855d03fa0c343ad869d149909d61f5861702d2107c20a827904f614c413a815d0c1e544c81a8fcd22ee1ee48bf460f85ca09d62fa81690b4a09ec13c827101360aa41f58415083e185c298860f098e09d41768159300e27bc30b95128c332a3c52f8a830626299213ac27b0a623e340b483eb083e10541fc827104f209d47e68f39211646044a291012a8a56ba13ac2790a620aa40b483eb058e17d42d2827b04e2026c20a841f0c2e183c263800105ba1864b9d875b0cba2d5cb8382ef0b561a9c13a461984f214c416382a90bea05a42d2827b04e2026c1f58415083e185c30784c700020b744ad8b5705de1bc4b909707041216acc1c827584ea3bc459a460f8ab2155c0fe82010e9e1d4c18684ed088e0dec00b860f12922ae2307c44724c21c1c30c453182d20fac20f8415055209ec83343eb85524f540b443bf965a2b2c18c8b008553184c04d816905520efc1e084bd0a620dbc16e809b02d24e8420f85e304e209e400085a50bea0fac307861916ae1bc49e196a48c3345fc8bb917b099e2a8a307cdc1276a268a2f1c443088a1d4c7e5453181360efc25e8169055209c413c827b0b4a17d426c96390a6249d42968587a96a4a345aa8ff28a63216416e846c877f0b941df446d802e011c64343bf82d20aa404d827104f209ec1df841f06de15642ab81fd0e9e5c8416e83eb16ae01c67e6918522f63ce48459321005e01c21f5d70512b60b1a1eed03522fa3ce40b28698877f09e40b485a50552186404d8271077e49d4a10852d03fa15621dfc1690b4a216400b8279272e0b1c15484d905ba0ac2154c09b0f0a185c13c81690b4a4e5c42c82c7002e0aa439c835b85ba4de2154c1690c2e169442c802d04f24e5c163809b0df609ec2fa85132e3a0aa425e835b230a45ecade908a86b70b1cb8e86fb253a52d40db8fa71ff256f47f742a984f2185c0b485a5272e0b1c04d85132e3a1bec13d94c5055246148bd8f39206a11b484542a981361e1413c861702d216949cb82c70a265c7430680010abe07fc65e827103fa476c101827b0df65314c5482e702d2185c2d28859002e17d465282dd1266186c6fd8af1316e4d5a13ad20d2422479488d90b312f247f204dc5f502d2169413c809b06ea107c30b837b008e094c30982e705ca208ca528a4107b9026e30982e7055209e413a849304f60d6c04d81e91792550a154c27501360d6c13c827b03d230c45e4930b04f209ec0f4907a84eb09e404d8169077e0dbc30782750f124e8413885a505520f0417282c70002131472683eb0eb614c416e92cd12b63192298c5810cbe60c431843eb9c9a383c6b4865f25050aa613c809b04f60d6c0b483bf0c1e09d413882e500020b1c0f4836f0f1216941548e4d07d61bc429843eb8b160e4c1f542a988ca5ccca62920524161c448be409b82d20efc1b7860f000216942f1871f02f205a42d28001077e183c1b785e306b609e413d809b0ec21d6c75583c92f160aa4330409b82d2169400083bf0c1e0dbc2f1871f02de05d41ad82750f124e84138827904f61be491c811d1272079c04d85871d0a1f24109896a8e3f287c17646f984e209e409980fd01f60c1c29845e3856a05a41df836f0c1e0d6c13a93a104e209e413d80010b4a1be43b0875b0ed20c242f181790782542c38f8729247e4f3481f4729ae0a04b407c918a8e3f05e42c0910b2472111431845e3a74209e42f185308df305a41df836f0c1e0d6c13a878904f209ec00085a50df205e41e0950b1c9a1c7c2df858a8e3f5254096923f125a082c10181e68df30ad40b483bf06de0d6c13a93a104e209e400085e30a620c1c07d868985ca04b22f1c36f04e209e413d85a52f52048491f92390136161cb9987c912d5026e0cb809a8a632d5c1eed17f2642289a1dfc35b04ea1e24138827904f605a42d297230c324dd40f483bf0a6225241ee849317fe25148bf8b4d09fe2d421eec27904f60d6c9ba81e9077e09d4138878902d21694b9186190a620f721dfc2750f1205a42d2861904f24dd416383bf04f60d6c0f484d91c3e09c42fa86890926178c1a192750bc21ab425c85fd148245fa344c2750f1205a42d2861904f24dd416383bf04f60d6c0f484d904e2))) (q (ReplayFast.packedGroup 6 0x4f4437d81a908de0f04c278a772e3a0b1cb104a77ac523942305c3351c9a10dc5a9873d2f3e09fc730844724f64e7c94192f127a21bec0d48a770c1611bc1e08e051ca2613cb144a77ae3a0b1c61887831c0a59dc08984b7002e0dda305c33514ee10dc37d81a90c1529de5f887eb9792166c909460b942246e430587eb1df23b847b98fa31ee110de19a873d09e25e7c94192f11c9a0d849e886fb0352076c93993fd254216342bb92f3259a4b441e08443086e131423086af2372182c3f58ef91ac23dca3f5c03304921fe4472974f237a4752305d0b91e0e592c809443789260ea404e89f7035211ac25b976909225c7423382c701d230c421b860b216a42a485b8f071b2e428484085c106aa176ca97823f0fd5182e3058f6f1eba3be47978f731ee2170401e8fa88c1700cc30592ca886f29dc6128c39187a307c5728223086d182e40c878d0eee4b4c90a905323a245644ca950d25b6182a969c0330b8254bc8ea91d323923ea48a352d1a59a0cd439e81db25064bc44fb93d11c0a4b44b999769091a5c741638530a5a30cd49418e052f3e4bc4939857725e61cf495081db13ee1bec0d492d12ed21234b8e8f6b058e4554903920b216248248f180331862191c2ed90950b823bca968c4611ca14b369668493066a1cf427893d105ca550a966c3350e7a076c4fb80b901660754bd952b38886111c1e093d6a56361dc8589209278e3fc294ec0e3143a2a22949d41f06994a3e69b8cb9156652b45f3528d8c2e4f524e6c9cd26054a0e3a8968ca4f7082ca095273817e02e442c4c4d98865aa462650958b364252930c6ed2cc949061ba83770aea593a91fc67b098d11ee23d8216a3eb0b9c26351df807255fc95c51dd8d9e4dda8dfd54d287661a28b6c62122d9468e247848b0ea21d64276811291e30d5c47847bf87920dd21e7c3cf0f7e21dc9d746c18d82282a4fdc64701de27ea8d0c225093e47d28cfc0c90c464baa8cac4f12f6d462e310834aa2f3088c03484a70ef65f1ca2d516d8196088cba38fd5a74e211c3e2887d2bee038a6c7c5dd04c51cce01d873328492c5eb979500845b08b464a8225162d08b611692d286933f541a48d8ea0f3167c83c513f8b3e091c885c7f911ca19bca8d864522a544068d7919d080246aa86ac40727e5432e3a990d4a1774c5490450878572496283dc03329f92dd623f8b74a0cf148c0f44d05857e34125cdc49d17352d561048b54a0b732b46258cab150e009c57d4f77867e0cec62342278ef2089a798cf311a7a3dda7add05b07620ef47ad505ba3be0ecc7c54f439e8645cc1dd9194a07f4fb4bc995cca06f1c3cade4ac195820c6457a500980a241b27e7cfcf299a416a7e7d0371f9e06e48c44fdd93ee1e14b8f4f5199e2129c5894f3789f25c9c5c744238846108439e4ebf9d7e421a76ed30b24093afe869852b1e6d3aae1d184b1074d16ee2dd930498af3dcc90a83b523a92dd602e815a96df0ed47f14b0b99ca57345eb4aeb96ea2dbc24f8ac0945f1a7c7024659898a5c0c265447b88f628ba2f7c6590bde15b2234c469074d051e62b8b0b028e2baa742ced700c63cd24d0c1c5134139a66178c330c02306a60bd4b12dc9305660b8c150c02302a726c7530eb61cda715c2092e125f5a70fc6ed1c1f1e1439b4dfba89e09fa6f9c93f074933366458925199936aebb190969adb166c5f84d6988ba22da694d20d1eda473cb3690b299fb474c7b890b72cda484a66bc5a7305123862ba88e099770fac2484ca38eae51da641c5970c124ac49514c7b880e53b2632c59d2c7d30366068fdd2012101c8014c0d981a470c204922a981b103420591be832b24e460681e50416065480d82df0561303615981c912ba0aaa5ffc59118192fc65e490c70b2e43225e4c5950b22163c8654bc7980e249461e46c18b921b025d1c2492e9a46825c8c3b1077a3d440518edc96ff1d7c39b44df842e4cf404a430b93ee0c2c26f919e95e718ccb394475911e53e423a4a3da83e28f2544d41f15e6088c5444b55841e042c06b4b3583b25a4258cc5bd074d2bcea0f8a3d15fd216e11190ba8f97216c3e54af181662fc255ccf35080e3cc2557c3f90a5d0d8e2c98362955b0e348074aa399524a3c6494a9b844a08a452c4a3d845628f2547d34d30c925fe89f897e95070fc42744a6394d6246453a4a4f838a04aa526ca872e722a92520c013003e1c1a4b1ca4f157d088613c822090c30f04222435d8ea20d7229ed44d153509d613a853d16fe2e8c27c8b9c860f0c1c6c489628e4705d4021816f024a5a1238bc717155a218454e47178e461c5a430c4f915691c8e27f84f3155d184e09895230d3118366168c1b09fe30ca2d2d5d9258514861c793f0844309ec1388169013616941108617083e105430982e705860adcab0869d0a41088604d80010442184c17382e52b9e1cb438c87230cee5c3c1e4855707264acc49f458786ae4db2110c27b02d2026c9c885f50d9e573c396886104420b949c885868443026c36781692b9e09c42d2937726de09ec9c8872d10c21c8c30684930bea00040f586152c8208849a04a278b2a10e230ad1790c29287e3d6800b00dd28662ca95810b9d265e4cb98868d975b6c579812c8d8b573cc1e86cb0d8a1782408d1cf1eda42cca14920c8d6b0284030936c88af100422b46a78e1e) (q (ReplayFast.packedGroup 6 0x744e549918b062642380c05f0e0106463728190834327dc0d04a3b86ae39220b6c59b02d91c1e1e0846e8043008438345898b1228ea6f2c78525a12a2630b8d60947b1d846f2499783ba265a0cec19d264d0416544854314790256082809493ab0bdc4ea52e3a5c65872978c493296d42f6c1290bc967b586459e52eb8b325942120c2412e2518e64fb86389d4b0d0c75249cb8042272a4c8c589132125e625889788e0f004c38346f193ee1bc2847c59f211d28ee2c08a3a8def069437b9720a5a71474bce52d18dd65c6a966c047249d337e3bb877119bd294e10d821d043e294a768d0b51da24282234c47708d1281e3c284b1140d16f6246848b0b7a0e8a958c37902d14a3e07480f126a247fa946ca752e7229aa66cc033007a3be250aca1519b21e0464745a18b4242d42c990968b4316542d091ac9937326c3bf877519fd326e64b8771193549eea8b8a1c82db101403d939302da176c20291df09fa4f1a929d60110dd48ee1da91daa4730fe41bb51db80a600cc83d824924ee50a448682230fe61ddca7d97e4a3af014cacc952e96df3b845b78ff4a37b475c7ba83b52431468e20291e6a22b082491e9362884b109484fc05f2586010c0ed81712bb128ee3518a3a9e0305e416195ab025e4f44aa54ecfa49232ea724c23f2bad348e01580cf24923c048d14ca383b61cf253bc7510eb21d8453b4af18eae610252ac3f929d9265e15f948a80bf295402f8e55013a37bc13d827714d21fe44728def07a23ad471a8eaf1c921c3c436405f8eae080c578817900be15740ed842118e9017e4cb8af102f2571c10882150eca010c26584c50782017c24880ff1a465c12578c99704061d5c2af8ecf05ca3a64108876515e212341094af19d9e328c07f90170002084410a804324e62bc42bc805f072a4d52767c2030eae157c6518e99132e08443b280432b8e5ccc24690bd091e03fc1ca8d23816600aa651c7570406157c74c89970ebe082c3b2804306f652941bb820d0af2105c2109696932f010c17582e7025e328c1d486af1c1a3a9c4cb8dee994702fc1bb4b699d9e1c3c7664a5596d2520466b85d114a92da65b4963d2ad6169c93982c3025e0bac341827719452da61d48a54967f05747018d6483230644a43473f8e7e4bda370c6e118120cd459f46e186620cbc5b442938dc20a4ca414d138076348a405c1bb007e0464405836a97ef00045fb4d11a68627fa671c22f00020ca49c293650172052227ac229068e211c3e280e30196339c27a8ce509f2343a27ac54909ea338a673cce71a2213cc6895067a56e01ecaa74a4f81f6293a7a0d20d1eda42cc4a791aa9d2f38346f78ea72d6e3592740ce971d013b961fc925c9ca300e4add41a18342476a502ca0512851b2636484c69bcb1d4416b897e9b5b19143374d6182d208849ea4c9f8efe0cec349950f1415312604e945698734e4c3fd87bb0fe64a1401c85db00f60f7c9e380af099a36b260fc2ef2b6105de00580612f4905c60bb81712d092fbe2d38df896ff102cacd4b0b8376045221cc59500a210e257bc0312b7911ce9fb95f10f2a54bc23995c895cb5dac45e490d8b2a56bc1da890c95af16541da805320f52b4e20a83748f6f01e492987b711ba551c057831730d12a962ee85db222929de2b6893d28da07aa521d7db0f2921e6a36868503d6194c987483380f60f4ca1d94248e534ecc999460b891a27dcbb4939e894b035c9df422d82d204de09b8221251904de09b822d0b4e49ca116c60b026e169c19a89f727a2419c0f4948f16a64e7cc1d885904fe005400b8e61213a290c252984b045a099c49c8cbb0d9e1312116c33524f607a4392827f14ee1c6c278939f291e419c9e8822d2df224f4342854785ca1312116c493213a096433184b70922386c25c86850d16151c1168729251e585464a4729ae722bdc6248ee51931151e3949739147a21e42a396c1213d1ca6544928f2c2a327c6588c6b106632da252c137066a182c93d81e90e4a419c13f85a710b2005453b89f716a660ec7308a43291e005c84e80130e3613c49cf93d10df6613c1e4837f127e0e9c2c595d10baa099c9588f5311f65b64252941f0e525d0253bc6550c9e52c4b7c4a438b4e111c72096f90caa52c2305c137066a4e4402380bf0a4648e40a694b1086f10b4ad8827e829b195415e814d2bf904de19a873d2f3e182c9cb8577008e5e6c0e381d3086e09fc4fb8137041e085492194b101fa5c4c53083c8826f0cd439e979f0c164e5c2ba979b038e10dc13f8e611c9a111c5218211026e27a46f283c8826f182c19a8a431c9a1cf4bcf843704fe398422393970af2011c12c84f125064bc407c813127a20b9c15a81372962124c7a994b711f65b643bf837f094a4a4c394c84710fa1ca470a8aa494871cf44a3923b16fd04de9e8810d026e03e409882b52962290c544928f2d82296c0b387d30faa4c2444f884316164a4cb408c9e94b7296c57f8ad7295a2caa521c9191e822b4c57b460b866a10dcbcf92f12506182c13f939f1c9a2d4c39e8e61088e2b94521849304b213c49e88a7712720b945f78a63178e5ce4a568bb494ef1abc19a928325e24f4426284912e3a0b1c1eb4a438d5e0cd49cf979f27a21bec0d487bf091e290c2bc8e5114ee084c11782df0d99290e3df848f14852b96357979f066a) (ReplayFast.packedGroup 6 0x3abc61c8e7894a7084431e8822932b177c042497f8422265452982e70422124c1a287690eae005c4bf8011008e18f46b28def2aaa36f471a8ea70b2a03bc94680692f49265600b87690eae0d140ae82e512fe00440238def1d6a36f471a80ef1329084600880470c7a08441018e9902fa55f4a524a538c7a132a513c59f143d028e00880a31ad505b66e3816d1b711e6e1fc83432b625684711463d9bde359431e83a91c1a3a9c2d98a270f36017caf58a192d8209142ca87fb0f5a1fcc92a82e504ee014470192f70f3e01b40648e0d00a218f4082879b00be02741d48dbd253a179c4d587c0944f1e6c02f95eb075238341a28ea70b2a5cc43578b3f05d91e6e3cd8d92938b166c701479b9aca08847068051075200447578ea71bde163c2d992691c06289c3cd83c11d321ae40b28eb5058636f23cdcd6504423abc6f793930fe61e3470683a91d4e163c701815d24d21abc31e83c91cda2714a97463d844200443ab82030abe0f042ae8d490752383419c863d013a017c137929f0b1a359402895a51d4e37bc7578e6d1d2e388c6de8add310e380c1a98223019217740af87f30312511231ec79b0eae0044101855f0aba13c41e083a91c1a0d0c13f82592b6235940288ea71bde3abc7368e971b2639e42d9858f006618f4701890d0bb64d6c202822323be52b49e3810f269631a24b1c5b311e11e6e1a287570406157cb2093a50aba265c1368277065e3e3435e8def1b26359412287f30752383402892d71c1a014492a8011078235241d480dd1d4e39b46de8e232e624bdc1a98a8e8d7b294cb9289628693104c27240878d261af2008c08700220d2472a8d5504f235e4399c40b29d917462c9947a8023021c72a8de306923a9c70683bb0b66014401a835104760d1413682790ba237fc6ea840b16fe01e46e78dbb04fa1ccc42b86af02ba004408782ed057e36a22e8c3bb11923aba1a4c16906910f462e48c3086933a9c72a83d1010e02741a1827f2b620d242c98e0d068a1e6c6ef948105861744176973f02ba4c646aa4ddf8b2628a41dd8dcf2e7e215c6ef8da91bce1ef45b4c07b30d928a66aa8d5f1aa627f46b1479b9caa579470685b30d5e1b3c3cd8e9893fb06dc8ef40879b26017c04343d193fa0f4472a8e0d1bde021caf2805f1b42361c6d18da704fe16cc32382591de657ca4fece550686027451495b1069227f47668dff27f235e24fece55013a0d2401d914f1caa02741a48a692e7e1fdc4fe88dd16d23a1c1dd8d6296d30f4c5b4894f2da5453e6fe8de71bbe38046aa83bb0bb62232831c0ef022140e623b95e89fa71dfc8a74f2bab7602ac03a82869c7f12dc1e44b6181ae111257ec22f16c22bf406783c895730fac987494b9fa640e47cd81bd20c5235602888f90d72235247cc3bd0bcd235646a894c90e721cc42048cb867e1a4cac248a5880a48aa058c4770161202e203880a901358244049004909f058c0af931680fb165c32380310c92252c97487050dfa213442b884f0fa201f2042c355010a5222417c405256d20b626d816a8c570da4427879110a62394337856923350bf655c8f2a8163118c011982280fb229447c821b103254e40c2950d0c8e03bc11f803f06a2491405882fd0bba1fbc03e93a30b5a4ce203ec04d00fa1e2a058c693067e04f4077823f007e0d444178831105a209448181fb119638fc05880d30b5a18cc2eb82850c554c9e0b28031264d4ece2c886350d6e559c2b1522b8bb601ec995943b30d9464623b84c6a00b0bc40428d8e9fa73f4c0dd81b720093f4e7e981b92321004604f80610021463e8c7922d0e1e48aa62fc13f18bd4e8ec49890b01614e563be84d6a70b3f5c0db9166a703087cb09475d8e1e165c3ae537b912e12aa641d1eb242e10147fc4c65a6f615bc641464998ca19229abc59326ad4dee2cb86712702247a9bac70f0b2e1774c3488d9032749f440c819292db0bc44b641938c8e064a102c35304094dce209944ea6af19c49c0891ca683336480980311e0d0a263118288a5a30cc413f45e18b164c1c2f0873aa59f47447248ff507f24b3c9c89053081a612c906920724ba005cc518f6f216a47fc0b2859b01e254b2967cff5081a39241fc921525a2414c023920d272e4dfc85a91ff0c8a4d043f987f91102239449492cf23014d062cb92b8a59f077484380630c964b3c43652d19ede103472483f925a24d048e8920d240e47fc1e0937f06e94d069688165081a392490691ff09b642d4b8e90a501de018a968c3f925a20dcc8e883c1240d4b460788165214a42d2272d37f10b2005400b84e4a51f024c06b83f287171fcc3fc878d11ca0e2c2b491c09c933924200d1e707fa10048d642bb857658b2200c401216a479c1fc956b008a3a9c90a9341240e4e2495083a907824a3c82981db25a14a3e7b791d100a600cc11c8355117e1fcc3c6826f223a02143c5928f08d64b6c8765341880255ac90a90b50b360fe49fe83a92682414c7b78165143f00f445f952d143e1fea9a0cea703b64b0cac795d90e4654fa200d1e708024832993c0ef0c8e57e298ac51b2e39206e077864710354c2e078959d255d264ebb29297055925be0a787ff12dd0ee61dc816513254c16c2e946aa5a305c48d1d6db01813b7ec318edf111522263fc88e50ff600f432288891b5939268d18ff49397)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8562d9873e840710048634183aa56026a05ec9f704de02f4183416d8776484a0b3d43f0789028e3fc88e51b5900460088dee80bf01ec2ed94888023028c02f80110c7a335c2d383431bf260ec6ba95eb1aa20fe42ca82490ff61eec0b38d5b2b6209b45144167802218f466b8d53068601e4aa6986d035206e46af8d6f0e620b0419b40a380be581c00885a70c7a37e4c1d8ea72b5e1fec3d6837b002a38340288cd70686080c051841f1b7a23e474c86cf17d209fc135858328da19fca348822814700442d3863d1bf260ec75395af0ff61eec0198cd702ce35fc6e380a31b7205b4bdf8dcd04f236ca0b3c0110b4e18f46fc983b1d4e56bc3fd87bb0b2a0fe4019834302ce38e46c381b92a9a477c70b95b11c65059e31e80110b4e37e46c980ef2b5e1fec3e78595002218f4c1d80331c1a014466b935b014654dc74140a3ab5e1fec3dd80330f35021601983bd2e61017e75a8ea71aca017c6f7808502ce060c051416d82da35fa105d8290af2549a051c3b5041600cc70680510b66028cad787f30ff61fe43fb87f524aa4a143d687bb11ca23743c892f70f3e36b42e5821500d6188c12e974704a2096a12eca8d05ce29aa12dc493108620fc447930927ca3cac6c68d9908ee139453942518c7a48e400842158c460044034821504a2282ca56822903824e9c42385dd0f8a505449382d31d423a4c73c937f06f9094658182e715b50856175821185ca30c20c1c05f02ce0ed46f7820b1c1a014405180850b921adc0c195af1d161fcc92a92f70f3e124c10882e5180e509ca818c3d108612d444793e51869084631e80110ed2085458094272a062cac423887d27da2c741bb897f088d060e35b805f02ce17246f7820b092600cc70680a300d209243f9925525ee04f40c18a8b03f351cc73b41839c1a00cc12487f324aa1e7c97b88190ffa1adc02885b302c6060c32380ef2a7207e4501834d107e20ac128828105060842128c2490fe62064a9c80ef0ff22394436940f11fd07e6706823b0fde1e2c128862504ba1b8c0c680cd1a824ce20c1c1631c1a00cc12487f324aa4bdc09e879f0ff2239435886b700a216cc11d83392d16209c4108825102620fc1a68a0305a207e412d874b050a4d343d8878b030623fa0fcce0d04760ce43f78625050e07e446386d90ce10b46706823b06860a0c12d87ef04ba31b212dc3390c8619144638d4b2abe350a0b3cdef0416124c0198e0d00a216cc051863d04760d0c1a2824924ee5cc470187f30fea1abc35b815d044649543c882ed25ee1e7c6a3809b02ce096cb4588271042204c41f93332e8e096463389eb25a20974a9a8c9084b7043470692550f3e188c06492f71032014431e823b051603bca9c82c704da0cbc10894ad1b0a27ac5af809f0f1508467068d4913a9059e09e82230c7a383411d83431142059c63389eb0fa64c24410933305a2096cad9420b9c1a16cc74c83bd0421017e70685b31bde082c6b2805f1d32084635c891480bf18f4008837900be1d7c3ab93890e6a08446e68dc70e1a334a108c4931c1a014404e8def01460d14ad792770dbe380c3f986af0d6e0574111925505da4bdc3cf80c904ee26ac3e080e2841737bc051808504163a641de8d64841718f400883791c1a16cc11d938908d208447658d6f1d0656bc1da83550bb61fcc10587ef0c8a3af2108c46900be57ac31e801106f208446bc8d630e1a5632108c4690c7a00441bc805f076a082c1088ec11b9a3a2432295af2b222cea234c63d0022105c1bb42118e1a017c70685b30416084473f8af71b710846706823b08ae3a4a105c75f0416004431e938909da1da410a837b1cda111c2ba857908d1028e2ca9594810b00440238045005a383411d8211010a026c051955f12fe1d946c08d551b5237fc6f38e011bfa2fc46fa8ddb06aa01ec2ed864729111d964bf955f002201140168e0d0eca294c4b28d7d1b4e3a348ae805106aa01ecbde4a53802201147068da31d9a35e471e8e891792262602893aa92ff00443ab8203082615724b2c8bf0fee23743fc88e50b3e557c0088045002e38344bf91c112ca36846ba8e3b1d920144077841326b63a1a4bfd55f07f215bc31f86470c12119c38685111c71259670685b3002200b47798af1082639e23b2c011008e01140168e0d1afe372c82b8dcd1b6216cc12586470ff63bcc3dd8db908261e6a051c0110136011c01680151c1a08ec1a180a31b96370c6d490571b9a26242d9824b06ae19143f987ef1bd617541358dae814708440088045010a1d5c10187650826157c6f78d931d2603c41ab863d014625949328e8c92cb383403d8a328ecb2bc410844e58c7a0b948fa408584221d94172896506860d1400b80110c7a0dd42bc82b1002a15dc135858d06e64f5402380450eae080c17384c70aba3a4c27284771aca364c7578dbd12fe00b46b28ea71c1a08ec71a8e231cf203bc32385dd010925fe7068e291cea380480c915c92cb1d5c101855e8ecb0844008863d27aa00541a183750aee09ac022875704fe1d94a388de5066d1d96008863d06ea15e41b9801708ce3a4a108c765002e294c1088493002218f41ba83730af23594aaa8ea71d260ed49a884771cd91d9600887690eae294c4bf81a9008a1d7c1a1876501362a3cad8841312ca09fa547c01107f201142168d931bde) (ReplayFast.packedGroup 6 0x2e448ec83b31ef121066078765824a1d9231bc6370f730b946074765b09e052c9a1822f065e2fdc0f0463797f218dc39fd79b159118de117851509fe2fe49a18ac906ea0dcc2ba872b23791856117800102de047409181c7128e035c290c0cf074113fe9fd93d7125d123e24788750f72614223ac14f000208bcc278b03023a048c0e3805b01ae2a2c2de858126b90f1e5d982e703810c961bf83c8860f1f4c1e341c197862f840e08be314ce0884183847515aa0c945ef852117b24b944928615092e13c45ea8bdb09fe4b9c5f28335287918560e0852117b20c1c05f8a6717c20c945ef847515aa08845e18be313324b94492849709e22f6c218842d25ce0db41f283ea8a43299c5f0832517be0c1c23a8ad517861d2c4928bd509e202fcbd48bb2864b11d456a830714ce2f0c1148be127a22fe45f28bd5064a462c5ec4325860e4f445f28be108ea2b545fc8bd50c02299c0e084bd045e2f0c1148999274a615c3a7875317ba2904a608bf712620c945d9447597862f840e08be314ce057423a8bdf0c6e2f543a5852117b2127c30a4637860e299c5f08bc302ba2f8c23a8bdf04625d1c0e0822104521ddc4cc93cf017e147c9ff875308622f64520836f0de20cbc5d9452197c62f845e18a67060e5d1c42182290eee2ecc19789ab05ba2eea183cbc317c2299c563815d060e2f7c23ac14325c90c1e59b8ac7060e2f945f08bc314ce282c4238843038208845f1847517aa14843a5893117b20974be0866323422f6a290ca6717c221f45e181c117c61cfcbbb8bd909f65f045ee8bdb1bca198c8d0447583822f8c17d95ed096211d45ed430797c22f0c5338a0b1082239c41f8229060e2f8c3bb81c127d64b2418c8bdf17aa18dc29093ff17b25f047178bdb17ba14dc34891a109fa2bcc851452194ce4b245ea93eb17be0c6411487770a2214845ee85350eca275a31bcbe11786299c505884312062f8c3bb81c12a525f0c5ec8615af822f6a0e0c2cf03822f3a167cbcf17c6299c30a8493094e128424d8ad517be2f6c1198be10eee17245e182290ab262a4522875117ca4d1c22682cf17aa1804a328636859f147c7178b37059e2f72563cad505ca2eca30ac61517c124c65e18bbf2ef60c549e88be48c2b2f0c5338bcf0d822f8a2bdc02b08ba2692290c4f10a22428c5ee42fb8c2e14743c28615066200042bd867705f650442908df90aae0f042df45218c2a24c428e87850c2e0cc4a1e80010af619dc17d85e124de4f449ec85570b0a157413f82012c5e1484c1c923e9263185c49846158af6185436795ec9503166c9e28248935b1ba438e94388b7f50f42df85e092572b1c57546158a3a15ec3c282fb0aae161400086850caa29dc30a82ec8af753d42bd47a384962e8a39acfcb27e115ee28e857b0c2e5e5a2bdc6170a3a1e1417d8001135a38249b4857b0aae0f042df457b981e0bec000851d0f0a0ea42bd837b002e185c39a8e09135a1bb4495946903fe53aa369cb9b159915ee28e87850c2e4da42bd42fb8a3a1e1430885a726d22d7cbcb82fb29ea15ee17686d309260d1e6008a71185e2b7c2bd8bec85f7184428e85a70e7a5e5c3c2873516be0c449b484d306da4f4417182e116fe0a2c35e86ed0daa1e8c17d8afb195a32ac8cf8bc285f70d1c41f882b05f631fc8bc8aee85f74b8417d8185171d1e8e3769799150e1e8c54041c197862f845ec81c114cd2dfe16d89f92e552d7e308851d0b4e1cf4198836d181d044e0898490969f29c46178c01311e308a59fd8a10ac51ab6356856c92df3eb473e9090802300444b74a078022281a57ec01115f9178600885e08cdb00443364a77802229da59dc0111a452cae008956c963b00447404a05802228120b8c01102e1250e0088942960f00446f9472380221c8a4d0c011134117be00885ee960700445cf44df8022137a362c0110d891b2e00886ca812f004404b41038022040a578c0112d092b760088eec95b70044be74aab8022329a547c0111809075e00881d6928f00444a34a8d80225b224e4c01113910906008824095170044b8b4a738022578a453c011114d29ae008939a94a700445c04a4b8022406a51bc0112aa128a6008933c94430044a7043ef80220fba2f6c0110bd9283e0088a4a9407004472c4a01802241a2390c0110e411cae008872a93d300444f449eb802228824bfc011141d25960088a008a7f004429f40cf8022033a49fc011127d24f6008893c9277004449d41138022044a497c011125d24ae008892a8fff00443ff464f8022193a3b5c0110ed5238e008927883a300440e845c38022170a2dcc0110b7115b6008856c842f004410b449d96122c8c24e8d16906f004451b4827877a597a0a3c147198a32244508b0688f7004423d48218022070c85381cf019d1f4e1e48df88f9b0af492c479b8c0230223b4c7cd297a35ec69247658d622bca32bc0112d8e195a3afc59b11c51d5e11194048e7f18846cf873f311d1d2e114862101963f54505473f880a4eba371d09328aa45c236cc28b2d1518f633b867d0b1516d6b738baa89cb57745a7446988161c3c6324401807a20da1a2c3a90b690d0e86a91e907f6483a19cd13d22f6459c8458d4d22ed0c1e19d834117850b46819855c850b19140788fec84bb0cac70f425b992632bc3008caa84a32aac55386011531)) (q (ReplayFast.packedGroup 6 0x1c1c758486b83e2217c66a84130a32148c1e089af0a3e14e429a85370a66343cc188d3290bf07c46b38455b09637c422a8ea8900736fc6ca81f10a6a14cc4018ea31ace5fd474a83492a7626bc73d8eb12d3a148c9e8840519ed200e6b3849309e24c6c6df853302ca4d2459140579b2a07c402b8e572722335c1fc83c11ace3aa474d88031d4637c442f874503521674bec88b090bf0b0c0f847458a6e14cc3a2812f110605749bd480383e24e441fc80470b4e58ec1be8eb11cf65fc443787d78ffa1daead78df080af39bc0f885350a6e14cc72b939107f23aa4abc885f10ba221c456886b10ce5fbc7588e7b0b1e104c751853b1c960b143a281a90a161bec34186af00ae359a3a2c04703e214d429b92cd0f9a04cc74a8e3701d25f822cec5350a66142229dc5350a6606f4389850a895355e41c58d768937193407b95b8891f0edc2c9836888c321acbf8439f818205bc0ba87fe871714e429b97e286d7023c046880283ef05c48d141f19d6e07c474a97fb11161ff46f88ea92b5e359a0f8c38b03e236540fb8e570842011429c85350a6e14cc1a4885906ee15f41b58d071a3e345c22e84a486d707dc72b838b03e2365421080451d520ddc75b85390a6e0dac68184b10a76606474d436ba542108402283772f820e7a0fbc38b1d6e123c758859703e2365429a8df1008212a474a849b06d6213494284611cf6106c0fb449b89523a5424d83fd1cf655dc2c183f92c2112a602085352ff64d3cb2183f91dbe39ec4cf8dbe893706a40ed81df1b7e392c38797b91c6e197c084931524ce421467983fd1cf50e2e75b848f1d623a8c1c58e57080e5fdc231c8ad10a6255c6f8438b9d46123c7588eb70e1a07c46ca85390a6e011424d83771be23aa42318e9b0782359c73795af00a60e2a24dc3f9082e5f9c73d44639ace1ae429b8533077a12a444c889711a623dc93843638bb62a020f8c48f1d6e3ac40f88ea306c637c21d5c1b9135222fa105c3c104150d8ec01849a83e33adc2478eb10e8a3a541b18e9b1be2167472b840b03e236fc07f83ab1cf6118c23b8e6f0ed65cfa2cec7451d2a0d241d58e7a83e31d1474a83631d36165c04e85350a6e14cc1b0840b25461674426885309b642143c6881911ca3454c138d1f1c6e11dcbe084b52a1a546c7378ccb03e22c821b1c7d71cae102c1b18ea88faf1d1474a834907430e8473d4745aff6222c3fe8707a72637c21d0c539074237c222ad5af08aa39ba0fbc4db19d507c625381f103ee1d1429b87072cc25344a9787d68e0f14e429b9670880701ec29c853508065fa4383449b881a5fda1d7c49b075d219e1fc84152fde39ea401ce1d3022393a3b5c3ad1d510d8e29b85330d720edc254958706c51c1e29a853308065fb2315c853037260722cecd951cf6395c2ce85208b030594585452187fe5fbc43394d289ff167431544099b2a3a8c2048e5689374afcabc448f84f6365413c8e4b1d6e09ec24d848f04424f546f898130ff621543f988810b3e09e41388e5729a65fec29a8e251d2a39ecb3784db210a31e41788e36897f167c444448f84f209c4110827b1d6e4f546ca8e251be2392c7518e5700f2167c247449b87f209c413c8d951c4a37c4725803930261fcc3fd92850f765fbc6e88e7b08323a8a247c409037a344a1d7c5991cc90e1629c853700a60ebc1c2446187fa5fc21d5c53907430b4cc00886e873f11849a885152b1d0b3e110826704fd07868c9957b226d0736386886c8297392490940978756025c28a985d04ee5a9a04bcbf9029612d425e80970f723b0c0e4963506ed072676183732de10656136826f28be078204bd3d1029612fc25e83ab012e12d411781c90e5637645fc857506ea0b9416782e102d24c7428a854f032a073421e80cf14e616040ae848f2602077c13798c3055a03a4a968daa859f409460741cd829612f411784b50392025c2a793d10a2a033c53983ab19c624e20e4c22f029612f404b854f096a4f4428a819914e62fe40098377032a38ac0e581cd02d209fa0cac521073e1dac0cc8802812f052c25e84b517f208bc04b8707318a0ddc1ba8209032e066c009857707ea4d8a04bc3ab02962fe41178173032a5a9c04b848e832b052c0b9822f0aba1d4c3b684bd075612fc9e88bf9013a0e84067805b0392126c223923d0b06582c0ca82c7180229c49db82ce8937052c1d0805b096a08bc067819b03922fe40b9855d0eda12f41d584bf27a20e7c2c08dd9032a0b1c43a848e8743052c25e84b517f20e841d2857f222a08bc1d58986891f12f425a84bf091d0eae0bc814a812f248c04b8af882972fe427f984f02962fdc9a4851527a20eac1978311093513fe27f83aa90eb0f1c6008a712a06211c422887d11da21d42688d092866348243acd2f0e963432420ca0b2d9a385230ac22f00024d94bd943ab875662e430a46378452461a30ac001075602e40598149309d0eae68883ab044209fc117861502de250a30ac3ab2fa6071c57e44ff83ba5f4a24dcc01183630cc6158a711cd23b6a247cce91982324c6788cef1532126c3604475845e00045fb80b30172033c0e197b287675d4403743ab875608bc2ac43ab8a2a0eac0a78475091d0eae420863717f20eccbcd861507550ece4208637045e145427f8bf926862b249fe837706ea60ec1b985750e56) (q (ReplayFast.packedGroup 6 0x4be49e883cb1592156c4c744639fd248247f891e3106646a2230c0f116f9015e02b88ca88b3015c427407d80ae01f222ac057193d114e02b885a88a3015c579443580ae275220fc057262d106602b94428813015c9ac440380ae4a221ffc05726990fee02b933887c7015ca2243e180ae231a1d7c0570f610eb602b87e883f7015c0fd43a180ae1e721c5c0570fb50e1602b874c86d7015c466436980ae2312168c7270e3a15b215dc6770cfa39020f8ca211259053ea0e84d70c6e32a20a6c1d91945045e9e884ca816b2724ac54057857639bc08b80b51cae015c0f8804502930f04a0641179ace3aa41dd83851be102d605a8e9a81e71f443d781170bcd02d675480b501e605946b340f3816a03cc01f85370a660edcac9848e81e7395c05a805703e214dc29985a7008a0e2c1d48d6702ca12ac44a88592aca48c494283f91d625fc473d40b59b7e03cc05a8057039e010c0f885350a6e05d4b828e572c7a4e4420b8d671cf63ac474a83f9130a3aa43f9876a816b03cc0a7849300ae02d4000814d0292070c0679406829303cc05a800100ae010c249814d0292395c24981f119ae5d6c1d48744829b015c0f88089011e022c4ae88e3100e511c168956b06d6396c0a68e2c85a314d429b853309d2156469940b580ae07c416896db016a4e4472b42d1829e015c021849303e20b44b828e572ad6169c66b92310ab2603cae386731d8d0b460a78057008607640e181db13ee2084a918e5700ae07c42d38cd724620b44274980e829f0aec73740f38576015c0f883690ca636fc021935507420eb41d787ff01e6053c2428e4303b25c121d7c057008607c400080ff00560b0c08340f380ae07c4329935500860aec29c8089011e022c04680f30ffe238c242975f1c6239cc7108e6b07f65bf21d6c23304625c121d0c05703e2194c9aa800101fe54640218493075a03cc1d081fd039e5c1491a82c5308a0ebc015808f011a0f84437880f0ffa29a46ee8de11bd259546eb43e180ae02340478073000207c429c85350a660f8c5ac867d27521bac39288a70baa0f8473d43e39c8a604470c43af80ae562c1fc8df12b6e359a1d6c057000203fc02182bb011200ac02d8e6e8743015c0f883a1040e0b0c38043a180ae07c432993550002010c10b88e32bb249221b4cdbf1d52359c1db85930a6e14cc01a8369109a214c4408899095605741c2805703e214d429b8df708a60b0c0748e0a870b164c01a83692fb2215a15dcd671d520aec72b83850fae218a15dc2bb071707c42d38df900ad0aee1d48057008a07c42d38d670716559492e923110ba3ac41fc84611cf50a5615e96ca829b49ac24d4107a576025cae140f3829a1f3202bcd9500ae03cc758840b1be23aa41ff973e81e703cc0838e9481e703cc1f18ea8820f041c07981f11b7e0a5471b80570a6a14dc07b864d08b2222c3fe8ea9134e37c2079c1071b7e015c1b081f10a6a14dc20482bb1d620eb4725872f058a0e846f88e9512ae213444084510c7e03ca1d6cea300ae0d842048d950a6a14cc0de84630a110e8632982c51c0d0aee02b83610bea10c47518409020e36fc6ca81f10a6a14cc48f8853115a141c284853b0df606a472582c505763a54329935519da04bc34184b530350aee02b8d95123e213444081f10a6a14dc229864b01d238dc15d843505de4cec71241079b2a015c01d85350a66100c758840b020e3a8c315960c820f015c2018eb10b3207c41d08e950ca6365429c85351d520eb473781071d360edc2908e7b3146572c26d930d071a332a083c4031d623aa41d68e6f03e20e8474a8d9500ae102c2cc865306c214dc299903908ee041cae5949d1cf610aca718cf50752153c2a88a00875b365402b803b075a0eba201cea907423a5402b83611b2a14d4299859307c6102475181b92f02532a1f1c0570b2607c46ca83e31cf6538c1ffc3bb1acd0f8e20c85e527c6008cc5143a19b2a015c0f897eb110e214c48f8eb10b460e8439683e307fe4aa473d43e38a823aa21d0c0572fd6221445583611b2a14d429984092fda3a8a02bcd9503e2015c1d48e5719ae0f8c6df8df108063a8ca98841307423ac2201c1b907f214d429984030a1239ec45884150ffa4e4c75843e383e2395c2d3989700ad0ba62d38ad283c714540cd823103c5015e02b8d9503e2395c6df845505d23a8c0dc83e33076365475181b907c607c429c85350a6e107c2528b87170a12c4c2944a59b2a3a8c0dc85372f822dec20682211d61107e0dc85390a6e14cc5c48b99071a39bc6b384a91be10f8e0f885a70a7214d429b8533083e0dbc2528b8913162e745cc83e314365212252c5390a6e2e0cbe08b8c883f14e429a853316d62dcc7178b7085d30ba41fc84131cf65fbc43787fd083e1c1a174c1f10b4e36fc29c925d10be60ec00b80191d36359c0b297f51d2a194c1a4909d2bd239ec55684a530aa26bcab082e91586295a252c1f10a7214cc2978ce50e5a1014758445583e2169c6df85390a661154252925d10be60ec00b80191d36359c0b297f51d2a194c1a4909d2bd2615c5569851163512960f885a70a7214d429b853319aa104c28c851f06de28e46878d33301e1294a4a8aac88ab32140d48d9503e2200c74d8d6710d63a8c2ce845489533aa4bed84a88b3b0fe42ce88a911624a143fe88670e0f) (ReplayFast.packedGroup 6 0x404c81a90372099019688b933f23c100ae01581a3253e15f42bb8575254251d4022925d27fa075c0aa814f04de01940ef80c30a3614540ed84f1013a124c0848e3f08ca11c2084c5150a3609bc107806509ba077c06181db09e20274249878908c618c45b0810908e30b1c22e8bc714c636949ca8ca088c7110c2b68a8d08f25fe2032c1df24ea083c28d851503b613c404e849300ca1d643ad849108861f342628a8d003e11c437782c708ba30c4b858bc71b4a118c3cd47cd8186077c3578a1109e20274173928d178e4e545fa414f8056055404480c30346146c28a929f0aee13c412783f3087e02742498965029e1dce3b996c12bde34da32dd1ff23961e547b4415582aa00ac0d181df03b6011492e92a103aa09bc93a89c905aa146ca3a865a85ab0b1c51482d50561196e5258e6908b9055601592a1034627240ef804504de49d428a81d503b64a7c2be925d09e2023c0aa866d058e60ca22ed18322b6447c82a9217103647a20d1c02b253e15f4950804524ba4ff404e826f03ee562c06093d92b1e09dc0d1808910c249d422e8af108f625e445b84bd2d8a056c16a82c712922d3a22ec551116e4d4425c82348057011401581f700564e5c2be857903ae4ff4b1c9391021a011404e8493033605340e781d904de02cc22e935501fe11ec2358e3f097212c423c94b90186196c9078f6d241a473c85996c31281196e551865b05ba256a32dc10516ca4b8cb9c8843108e1f543e28c5b253a2ac455a860119f911760cd932315061d643a7875b28e22904a0390a70fb660ba015c27713ee4ff402281d70f9a00acac580c12b1e068c7638a1701121d6432d935108f6527c258823480574ff40eb87cd04ee27dc022982d2d3a066c05989d130ba4f340f2874f0eb6497411787e9098a11744e5802a8fd31abc71f8811151e18323e6c277008a075c04793d912a204dc4e8985d03ca08bc918925d0aee27343ad93230f9a119426282c70fb71abc30688108f9b27dc4e5857a8e4345fc8fe90b3242219143ed43b5876a414a11ec23d132911be77f81bb1f090eae028935a83af0f049ea83ab03ae48041e0837287570f0423b924083af1fa41e0837306ea15d41bb8013074a11dc857984b07824ff41b9846f08660dd42ba837700260e9423b920308fa58dc00a979b1f1a3fbc3ff91e1300a10ec1d58aab03ad0eae7f787cd075647f20ebc72103ad1ffe169886f0ffa494c45f90588fd30f041ba857506ee004c1d2847706e6612c90183c106e60dd42ba837700260e9423b917b07820dccbcd83750aea0ddc00983a508ee41341e093fd06e60dd42ba837700260e9423b90af0e1e00542bb858d0bea3fbc0db840100ff0bbca1c404d809a01fc9b647db925223f43fe932f117e3bea3ebc03d2bcd1f4626692f28757413485783ab24051f368fe840d1fdd1ec63a9844689074fa424192de8f43460c3cec70d22fd1e5e19f833b067a310a3bccf95207a102c82a476b88564c045bc474d8b36477a34ad52d0ff6002c34a42e984420ba201dc03b006a010476a4745a41e1c3c90844c38aba130a397c22d28791c1e38d87250ad90a9602482a5025d1c063c293ee8de7088413f46c78b22287a315c6b9007a22fca1587f90ad223947cf460b89d604d4c4686f28bcb4e4402386550f9a0af429191488b3b2a5c31b8c908b271de493d457397a24edc549400380062cfa2a6cf511981055e1d196e102ae02d22a0c165266d0e7e021839f2d2114ee20390b28a731fe42b787968a6f0afc59a453580663bd2299c0b9009114c68c1908b1f9a30e48bb4507a2fe46148bd849b2115135e4408572893700f424d44a9898e1614260449b917e1fec3e787f3110256f4c3184fd2535123e1a1910088b71bcc275845b2dad0b5eb8e9742855f19e426542a593d20122121c47d14d506660198a8082a30cd40cc81510e361d3c2548243093619f40f892c1248e4f4415280bf18350a9604e83f9186214c4b60848e82a3090c24d867d033207c496092472ca64f440a8873b03d21db404e80bf0a62123a0a8c243093619f42d3819903e2195415582d7055e054401192c1248e15dc9e887250ada0a944e49438854b007c01180db08823b0c97889f30d7d090e32a849b0cfa066417082aa833351040cc824305c2201c26b4243a8820a941328242854b07c424d867d05da0a942d385770caa4d4492393d1098a5ccca20826f04ca14cc12c85070a464e64217453387f20fd47f445219592142698994008487090c0f8849b262a4f44a2085a704de10c412c89230a0f23ec2848a85192a325c4f88bc113da1482121c1f1093619f417682d5054a510412c81990dda169c9e88243252e386c24984cb071a0e5401596e30a0e382c4a389d92b523acc4be8509150a325464b8bc10a4332643e1854c8a135ce45eb8a9d295a33ea283d4410936169c137804889af09bc4ff44a9a4c2594c0f444a5a49a537a24dc1f126ed123e23187a117f9118eb9c8a75276e2ed20f8ca89066a1b3c247944104de1e0c97c848f29625c7433d86751326498429194411cc20bac376867927a21bec0d481f1127e1efc1e58ac908c5123e33d82eb0d9e1b1c3c192f913ee4f4437d81a9026e123c13f8a2104d656c4b8c80230bd242740f4860b0e3624fc1e5897108c72c24231448f8d9e02fc33d81370f06)))) (q (q (ReplayFast.packedGroup 6 0x1b44021849303b6073c08e80bf05ce04c42ae817c830705bc0ed81cf023a060c36882210985060e11084c682df07644fb81db039e04740599769032e07140b78183096627e441084910ea215720c1c197023a132c0cb80bf030505be05f8477032e00ac761816f1981065e0218a61096e12c405f802b023a0f5c09081d913ee2fec1ca83c482df0004059818303b64ac4015826f038a07640b78f1f1e72065c17e41c5823a389a0cbc1d9023a0a2c17898c302b20bb44108ec318e5060e0e781db0da21574357802b1e02124c0ec800101664ac40a68183104218347a0418390223b0c508898d19b62a5c64892e519b905be9588f01029a02fc249811d02de12cc0be82e71c1505f6090860d2a8505be0009769023a05bc09080fd13f105be78083f9005605a498e81790a6e000404e81cf0386076c5fd814d042e033c0618ec302f2132c2ae876d0b3a25a4461852b0c6e322a092d60b058d048e08e822f02fa185405c939e823b000408e812302de060c4a380d7038e0494a9f81c502f20bac04b822f032e09fc12081e70a4614643c4865709160f2410691cd2aa9079e0c181c7024608bc08e816f038a0494a9f809705d605e44a3800101ae065c13f824109e20f24bcd897113b214845888cc2832f54f404d418385d6049421481971512060a0cbc429038a05e4092822f032e11d41e493fd12e2303a0cbd1bb03ce065c13f4463a8da50e20cbc19b02d6065c1358577272e248460d4429838a08bc23194a3017e10da0e2c22f000207740ec81c50e8e21ac0679407012610a4231842c88530bac0bc81dd03b2000408e81230e8e035c0e2822f10d6033ca038093085204940d493912c721f6c60d987702961ae46178a71195a1d2c685442988522be456483cb198121ae175812502f2025c1e48c0f07922c3c8e647dba42e47ac85c874d1ff11e6e51a87da8da71b4ca36474d880a1d32102c23b04091a8e35189908deb1bd43cd41a38efe068a116c22d02a114d602085348d87169c3614021803e00822c4c5790b11219e58e8b2a90c712ec503485f880a30e2365c6730d9521761a991d6833f067c6b444518c6a114241bcf5b1f01040e08188368e8f05d44d044d189a2514c474809d28b11aa63a397748d4b4d8435486a5064d216e79b8b968fff2de43ff8cf2876b0ed4822466783d2199a427c5a723b920ce118851f237512e625c83ca903708849804803988a50e23ffc4fd19d51fa6b3c97828fb75e4409746b38d66100a3e6c0331a791e6e13383088eb74c8c33989a48e2f00bc38b472182de05d410b471780723c1a377c00116c11b5e36b925b1e0d1b5e01980391dc100ee01d8d9d1e0a00bc7d046d3825e07c4c4c468da16600e47f946678d3a2de232bc65708cd196e0fb87ee80bf0d5402f46319e1e51547a545e387920f140b3925d0d06194c17d938c8b73110c5b080fd174115f680784450ca619545aa455b87ca403a051c0a3117d141e0b283bd0d8d13e61de88d489eb0ef44a6405f805e163c02f44e98b5a16bc20c44dd96c624721d6c3ad10260a1a238c6cf1d39118e1108cf902d1117615a95fc81eb05e407a42f582f22594262427593ee0afcb0c420f836e61b400697a483f337acbca41f78d1a1b5c332876f06d224020e0c04118a500fe01f803d2bb5068e3bd87751a7505ce49586d315d505c62cd8db682ab00dcab18111013e4db2084d5ad117d03d607e82b5297103b633384e881b71d4c2ae40658da21e22015c04524ba075c07682770056019408481ff041e26dcb1c939701b616e42bb857908ce4bcc13789b714c2630c086817303fe0b9c16e8155098a03d42ae415593ee5da2084c27701da011492e81d727fa00ac03295592aca036c2bb857905ce0b7417292f304de27dc04e84930212119c5b08155058e630c08681cf0346157425880f58eda1cf424990fd02e207044c680f483bf3dcc8ea90b923b6485207ac0f5195e317c0fc41c1a2f646148c091772306502422b41a38e7a124c0b88717157a068c27a415594c20ac49b894bb046224d2084c73d013a0484c638107058e08c4222971d26820424283815503471c5c4c68b1f19ce5ce40658d392e1618da076c1a3008a497407641a3808a09bc9ec958f04f609dc9fe955924ba15e401580652f2e119c0d184bd2d6605c49a081090a0e06ec4c68b96834709d40b8d20f03461c82083c0892649036e032802b27fa01140eb95590aee15e497980ed02e209bc0ec81cf26ba068c2ad84bd020e178c2f480db1655068e8bf8a61228505c601595590aee4bcc9fe806501da09dc4e88861183630ac61194e51856306c2ad84f927a230ca076c17104ee03b20b8c04502e204ba076c0652aca00ac0768cbf02ab1c8490740edaab215e4b07406580564ff402281d709e2497494f9475254215dc2be92f300ca149c13781f70a5a12c425d85510182563c13b8af104ba02245b082d5149630c422e8c1b029630bc3bb863318462fcc6158feb185101960ef81db035200ac94f857725e616349509475008a49749fe81d7268209bc09b852509764c140a782490fe61fec3fc927d0f1a1f3c472934100ca415c81a904d20aa191449440658232045407880eb01da445c8ff91b922f63da490180650cb6070435b86b102c60bd44ac414fa172404c85b908b2bbe42ba084d05520ae) (q (ReplayFast.packedGroup 6 0x1c6c58343d9899a0f62279c595122a15a433744eba1ae3ec4877901f21ce3e8c87844b7a41242c47f8885f23c512d67f191d3080a472224bd679156d0f56197827e86f3595c2e143598192540c31b84b7107d0cb60198ae4862b5ddc5244209997613120f7c209040207bc275429d8c420a7201fc03f20210b46b58806e853b1ddc31d423395f62bbc1898ac4802308cc25a801084a70caca1b422f824e4bccb6e41e5acae0b420e7ccab045e34b40e78843104a211c0f28b25067630bc55381a51726087412982dd18c204f41bc81fa845f0b9c61741cf834a4e045c941a5839e2c9404b8d27154e32ac114822f1a5e1dd40d284f10a9623044249502839f30bc1738cab039e333c55391791a5908be0e78ccf27a20f0c6938d2d09425ce465541cf839e2c940f2c2e5185d073e61781cf03ca349c18a8cab27a234bc24f8d192f823424196829d045d0cb66558775154e088c1a6429d865e0a7441f9309108e210c4128aa701960cec111813d2d1607ec145923718fa0bdc1ac83c6862b32ac0f28d2727a234bc3ba8aa7044608bc3c38d2d065e540c42189ab053b0b74630422f878e079469393d1279e08840bf8cab1a5e1dd41188aa7044603241978637069a0274423883f28c21bcc43e93091a4205ac12c9433050e342430d84430abe075c98041e5985e32ac94881cf85ce34b20d2ccab154e025c693822b023a08bc3c0829d02fe069469084f30a96230442481cf07aa34ba0e7caa7065a31f40e794d6834b0a740bf80971a4e0474117819b03ca0c540d28d2e862b0c442a4429d823a633c61741cf86260c545c98d2f27a2349c27a9738834b05fc0e781fd033606945c98c7d0bfe0a7469341cf82fe073c6318d26839f174c5c981cf0622125cae08caa8ba72a9c11580a70a0232ac2e9854b1176492ca0a83c68bff2a9c0c28fab0fbe1e0465545d38f021dec69390891a59168e23e86c889f303440fd44f58926150c24b8f532cf607c45174497823a124c17598511a5a125c68c437989862a9a129c185030e31f469083232d7a611436c8c608137088404d4173a1163ce486b8801230105a62e9811d2599026e04d816905d60b94544868282d3026c0b4953119ae0de42d1800102e62a24c1d95ab27420fe412982e7190a0b04ab094a51bb23f3c4d18769217e3fec39c91ec84a7026c0b495313076335c1bc85f504f2094c34e904288e343c485c921510023dca20ac6b909e908fe11c823f21010b6e8588f07202642e485a84f920d905ce6b0809b04424ac40b4861719ae54c40b98a35190a1a0a0b9cd6102d2105404d82212a62335c30b92b10b460b6c17282e7056e0b04ab08271069e11c43a885ff0ab207fc246869d02e625aa2ffccd709261a744f78619046e2d745ad81af0d82467c5994471813635842d18221256205a430b9531082a0b6c15b82c104e20d3c173956119ae198c2ab849308e2193c30d89ef046e23ac5ae42dbaa96606cbe985590aae1a0417681ff0ea20b6a2e8d3d1025e522c38045cf8b6617421e1c3c303e2026a1e1c3c309e20b9c9e89832878707c4977421581921dfc311822914164e9ca56863728b60f0c421883f0bfe01a44129309051216cc10a85cf2932233c21a88a282ff306c54c83c7019233bc6498a0b107e4c241448843104a52b4311877f04520b9417382dd02fe2c4c6788c5913565a2c191843518ed05fe6498a9904520b9c67896131086209441f88470ef60b7462c82e516260cec0bf88fa861f0cac9a9417fa61221f409e86d1198233bc0ae8cf130ea127c349968b29a25f04670862106d21b540bf8f9d1c2a2a620bfc28b01aa5734a648259086a05fc1878c76832f065c1e446d18da233bc67885c919262a6411483c30c460f1a368c2e718351a8e08e8b768d2b3ce48c083bd22f918560678441074d18362cd81650d2a5d322cecfc100c6456a2c9d2171ff242e44c091ea8a6f0e343034521844a224cb0944e5a72656bc90944c381920f1a25bd30918920a1a24cc0971625122e6058c1d14de2ebc25080c90b2511d628885568853061436e841e883b629c42b87bd036e61b4006938687af0dbc351972885fb5c9c42d427b834e033a120c4e527e1079e85b973f235d073e08e822f03c90716a0b92a52791070e489947f050d065e01583c48307260c0b5417d97a652b4648416f8d7241e20a6c7a12309051e0a381cf0086047417381d902de07c4c46814d2a4604c4bb286af08ba070c13780bf31864e441e58ac90e565444508416f83b2051c17381cf00860474595814d2a4604c4bb280c33172076c04e817d2aae1264523877f0c6d051e08e95d9029a62e40e7818301fe07644fb81c3023a010ca9182c310420f24a5291cd142a429c0ed809d028e492459d816f01b2085c20e80c322fa48144c6872f0b39051e0c180ff03b227dc08e80432a460b74410814d31720f24a5291cd03b604349aa85790fa609ec85d871f028d060e08e814d3172060c1cd8c3083070b0c0a681d913ee060c0cb88210791065e08e95d8830762e408e94a503b2076c0bed0b122fa3dac902920b23f600cc483416f83b227dc02188210e8105360b781db039e0474021814d098a05f408e82ed023a15743a88b3c82fb0474aec811d024205f438f802a82fb05340b7811d03b227dc41083c5098d05360c186cf029a) (ReplayFast.packedGroup 6 0x17a40b4824f01ce3ec412f90ea81cf19141ab859f035208fc07383f904c648347f991570d1a16cc9c987f30df220643f78deb001262942ea911b05de2772131c70d04be56f40198ee084bf1c3401c95bc81cf1914023979b10b2075c1f883a90aee060c21f83f503de1d6c3ac982f0d5e1b5c40897311fea039c7b7424f835210b4c16824f0e9a3fcc2678c2a849f47945098c1a835704ac11f82bf02d2026c90390e922aa42c48fd92090b2216cc323835703564e3c0ae8f6b2b5e27143f983a90fde0dcc2ed841323c506ae8fd83570c8e4814386845710da56f48f188f5007222043f78ff10c96175420b87d082570afc0b4809b008e03f407a920721d242c48fd92090b2208ec2d981ab2d9e04acc57920503523fc4b23870d08ae00e48f191bf22320bfcad841ab808e047492c41938b3e442c12440e78b2e19a4b0d88fd20ee1ff499640ad8bba064a054cf7124a23ce2035c16520c50016054910904da00141fc826f03564c04a27806b01fa0ad451e80991246093c2f88e1113b210cc0b591af212e3f5c9c987f30f1a46b47a38795233216ec21e856d0e42436c09785b3087251847308065159101ae00283f90152442413781ab2602248c41691a702d6133413690971fae459c073903c800b06ac8d79097015244241378fd727261fe441c87fb0f7609b48b38e5302fe10acad882ef000a1c2c035903d270a61b4056831b00120034007807500ee08a40aa83fb03f62032035c0a9221209b48b381ab235e001438791b10df609bc0bf842b2b620bbc218803b0b42425c64091a71a7a450418182bd0d061abc25585bb12fd0016054910904de06ac0bf842b2b6246bc84b8fd727261fdc46e8563278e15bc2ec82ef000a09b412f9385207a01ac0d482632362201c15e82e1025d098e0d591af212e02a4884826f1fae4f1c2b793930ff223948d68bff2ffa46a2035c1ab235e46b431982ef212e02a4884826f1fae4e4c3fc88390fe6206401d826d22ce16848a08c451a7a0a5c18e91a708aa546484791b0800b06ac8d79097015244241378fd7278e15bc9c987f711ba158c3fd87bb0fe6206401d826d235a512400280ab03524e14004903d00d60a6c8a0406b835646bc84b80a9221209bc7eb93930ff61eb401d91ad1e8e5f7403585c902ba04bc15e90792361097e0d591af212e02a4884826f1fae4e4c3fc883904da0c7c8b341f78e2610020d5c0a904e24422054c0a9013646ba054c0a91e8d0346323955303264b2a054c1ab1fae425c01980d10bba166c13b916701520ad41618249228246c40c987f2815303440d58fd7028e010c84b80330152166c0fb91b1235a56bc3f9925521b64bdc1648807228234f492791a683ef03440d58fd704ee459c0a39097006602a42ee88b30fe61fdc93e88dd04c64cac03983f927bd06ae84b80330152166c50440d19e8e02a484b91ad2b5e1fcc93e95471fae034481e91ad1ca6425c2cd85dd1e8e56bc3fb88dd0fea1e443fd87ad01521fcc93e8263001223e412f90db050616cc0078deb035618d492a92f70d2e46a499f919d01020334aa38fd70ff220e40fb8401063a4cd40dd8fd310e610420fbce530df61c3c38987030c0246c48d584590d9e1a0c20d82e5162506ae30181f70b9502a60d580a91fae0a240218147056a4962144d03d051246c40d580a905de0aac8d392c105ba5572155d097117e1fe44728fd7255e0342144c1ab05de425c2cd96530caa46b481e803d056e0aac86d82c904921fcc92a92f71e8d06ae0548fd722820bc4068c27722cd02a6054809d0bea096413f91b101a240f416091ad00f2425c2fa90db27261fec3dd81ab17d246a47a381b38b660ef421c41aba12e00e404e91ab12464a9a068d1b1058246b484b8f4721b616cc21c83a91e022b22054c2ef212e02a481e80d122820ad4a5082c921b63d1cafa87f324aa4bdc8d640d1815240f484b803905de17742cd943505f2191c124932922ce1fdc46e95ff2356077484b859b04921fe44728e53057e265c19b91a90df62ffc84a866b0c461ddc35940a9a12e166c2ee803900f24ca405481ab03660a2412c856922ce0bbc06883af228203bc85240d1a12e4ca412c80790ad202a40d981ab117e1fe447287fb007208e4729810f07f60344a9096270aca15c4a78879909f220c2068c0a9212e166c2ee803900f24ca40d581b3051209642b49167117e1fe447282ef01a221b48a083af85664b02068d09726520fec054810f036606ac45f87fb0f761fcc40c80391ca61c1437e83af0192034472898650c02257a1fdc15f1e8d0ebe1d781fb104a20c4a488d5907f60a0ca684289a12e22fc3fc88e50fe622043fe87fb0472394c75991a70c8a243c07898631b5a1fb43cc975d0db61dbc34786270276034420f40a9a12e09642ee8079265215a445f87f711ba57fc8d587f50f221fec3dd87cf0fe61e3401c809d0b3617d4054929b2a9a469c1fc92f52602174c84a80c922ce1b843bf8229162e535c423883f0f8a21f498480e528620a2420a8795235202c48cc45d3a12e0bbc45f87f711ba57fc8d582590ad2459c01c87fb0f9e4a6c8d387bb2a9a0fe404e85f52602136c37d85d3258245040a2c0ef0289174e197852c8ad302742fa831104fd152640294a8895746648d68ec32cf903ce0b284ab01e6227227ac67f0e4a))) (q (ReplayFast.packedGroup 6 0x163c02385a7272255ac1be83f91f9a45dc098908a8327169c34186870d5e18fc3f8417dac76460c1e0963b23a60d4c7b892131d5a0ea40be83f9272200ac85b9217179208e412396692cfa243437f87090cca1ac43f9861d083105f6b1d817d049e47a20bed63b242605f42ca90b682fb0f04b1d91d31ee2484c0238193005605f20c9c3c12c76474c7b89213008e10840becff7216e04c60298ad726b6477c0ae80e9255903460738005008e335c09898292f365eb42ba858d0aee15e41fc81bf01a20744210841302fa485c7fb90b723d2091c8ef87f303520c5c93e8819267e447c0ec80f522b661146ae826282fb07441fc870f21723fe48f587db128200e442f81a9062e1fcc3fb87b70aa21444942912126ba0b4c90184331a7a4574b9b978702ba14fc0c940d1800a039c0df813119ae011cbcd83f9305215e42c697ad02fa108420981dd01a209547d390a90bb601ec99588d911be4a1447283df099a4d741304255800a039c0988cd7008e06fc0be97ad2f36108406883f908261a9c0ee40d199ae011cbd6979b08420fe420981dd305215e42bb858d1fee42dc90991e9048e477c3f981a90f1a20647b880d1223e0764177825504164d548e9846b2a5d09569008d5d04a903462ef80d104ab03d48ad41d9a48609ac95e89e92db505f60df8cd7008e5e6c1fc97ad04aa10b412f817d242e483c85b9813037a1fe437c883900f20c7c60f911e82fb04c402397ad04aa335c39e81bf2f360fe44fb817d217242cc84181d905de0c7c41c883b11be23f43ae41d9808e5eb412a84372f3505f666b979b008e5eb412f842d07f24e4c9e387f90bba20e40be9211224206f460f831e82fb4e4c3fc883911ca1fec45787f30f1a5e6c1fc970d278e17742b78567305215e466b907904e207642e4817d152d09c61fc8493008e082c9aa935d08d6133427194970af6012c138920d239e17241c44271837a0c84b9c850a84bf0fe47fc8fa70d4e3fda12ac25504bd098e9ae920084bf04c402397ad2426483cbcd927f19ae485c0df98290af2163412387f30ff21e34472982b2402082c9aa91d308d654bc7b8425582625e6c20b8cd707f260a42bc858d04aa42e420b90a921664a0446c88df0f1a239412f8261aeba42ba12fd0b504164d54850846b2a5e3c1a12ac9410fee237499a86090bb609bc88741bf99ae011cbcd83f930521634bd68f39230a460484591832b5e1fdc46e81bf042245fc12a8fcd082e4a048bb42559e724604ad787f911ca460c9e3856f0ce108461fc842108263f34b7b9176837f422c66b80471e724604ad787f711ba1fec3dd87f3250a00ccbd69183230a391cbcd83f9305215e42c6810d0e1a45fc21084130a623f348bb85110e9a207403d97df256e4d7410e917b09aa19140df8ef30fba16bc22841dda42e3fe48f596f72171076690a920d305647fa098ccd702623ce4845932121ae460434a80332e6104c6023837719ae07640ee82e705d605a43cd81312eca2c2424a849c83bb335c023837703b2026c0ee821104aa1cf2108c21108ba5294b2c97a116ba04b4aad90bc84ab011c1bd857906ee335c12f41dd99ae011c1bb837b03b215e404d81dd0842104c12a825fa5060bec28b94a52d0e083212ac09b07f2095412f86b90b92164a12fd215216a1a9c909425589e255c428f8ccc83bb1cf476e898d19a612842538d2b2fa62ca20ecc3f90136482c85886a7241107464c6874483670bf43ff41939ee6475485c8ad7242904ae2c8951f310d039e00280e7032643b409590f10d7241b404d82bf21de05a487386451e2600cc13b8fb127261fe4b1388e5219e19a40e890ea83270afc0c9812b04f22f242d9823b02d206cc35c81d9215e42dc1ab864503ba25343f888d30bb62394854866917fe42cc2fd824f882605fa0eec1d903260ef478341d9832606cc35c8279010a05a413b8ee11ed23dc401c93930c8a589c3fc8f2f11ca07443348f6c8367064c09590b903663dca0c9c09b0325074615c804706c906ae37e84028327484c0959215216a167c023810d04da09dc88e8ff50bba00e49c987f30ff61fdc93e87bb11ba551c13095ff050648340ee908722b2191c10292cf256a3944540954d24be08743f1899c82eb163c85b412b858a335c2d38493008e064c08e80010266008c07d81750e4204ac1e44193a7220b140b485a7008e124c527812f29b21b4ca5c96190bd2076498d860b15720744b9981f10d0e194404d897f085a10fc955412b85d61f84470868510f21c9c30a864e81cf0014073812b240e43a4858920b19ae0ea42d982bf08723daa095c26d01ea0afc0b4809b03263dcc8789217025644820c9c179057e011c66b8bcb0d9e05242f1412b8bba08fc90a92032172259c6b685b32b5e0d5ca6d40e7800a0afc0b4809b0cc6011c095823f0356265c0bc948b0262293c0d4814703a2039c8408d97216a41b47d390af216e2fc485985b3081a0d5c38684572152093c266819310d241da0c9c1932c5d093e738864a832710f4194876681cf011c0bc813101d2522c0a3827502d2026c073915b1fee00e40c988d11a89039e2cf8047026203a40d4816901ce439c8ff8e9122a63fbc8fe8647007210349c9870d0df235143f981ed1ae24f1c8df93b300120b3492a86330bb20dac12a88172665039e023813101d2) (q (ReplayFast.packedGroup 6 0x24f4c0d40ed81da614cab084b32bd1028e8289211216647f42cf80a283b3414490690b323fa1a74230413b86c2034209cc13902761e620dfc18503f5064e6468c47191e089c57a41738b2219141ab82392b5e2bdc05187f30bee5ab20a9c75108f2294a003d263000d04ce136902682634154900849b241d04ae7d390b7081a42ca08fc005216e422c85c8dab20ea2232046c00501ce0344110808c81f70f0409697050d321312046c0470e7a04dc07e80ff01f2047c13f92831c9a27dc07d857f0aee17c42e18fdd011a123425b8763042503f6344813281f7008c07e80fb061e50e208fc4232b1e405a046c1370e7a4a0c7268047078203d40bc8301025a5b6cb82830f01f21244a1182f480e30884046811f01ba46148c18f390752460484580332b5e01c43f993210f1a0f0407a9175227a05cc4e083530f2a191c77981f880e301c48c0411fa30646042c78f3907520434845811f22fa0f0407a9175227a0d4c2d895af23b604ac3f986471bd6440a095c5b11e7200cc8c1858f2b5e476c3f986630c8e1e3439e8ef30f2a08444e19176823f422c1d48f39230602348c080330926163c023811f28564c849c882c32bda05a4a1f8153299e380c86b411f8b66435a046d1811e72422c01986af075201c6b9890d680db034407380050df601b403883c1023e08848c1808d01ba1abc508411f80da01c408f809b0d9e074208fc06d0df6026c06e81d080e301b437d80d101ce00141108071011a0374068806d0d5e0014073822100e2047c38983a9241a230c50c85b321d5047e110811f0d5e45f479c9181211602144b4411f844201c404686fb01bb0b0c341408d83a21e748c24071a306074416181d10b4e483c37d86830d0e5edc61687c90a06611c5a3406d81a2039c002813100da58ec9048193008e42dc03891e906fa0d242d39201242e191435c812a80e358ec85b92092306064c37d8071223e02347fb81db079102362ca963b257202343f9921724fa1794b2a915a80e3064cb1d90b70b2a48248c186fb00e23fdc01c808d242e4e442f283f922b6477c18b8d3d240203740ec408d8b2a4ae43fa879100723ab41d487090dfe1ae4a1584e90ac101c6210808d258501b600280e701a204c40c986fb008e04342c781bf0792076c03886630b4e4e442f2837d07f207740368fe71f4e3f0401995af0fe649f48028fbb01ba3fbc3268ef30b663ec2036c10d0326163c0df86fb0792076c0388663008e169c1be939107f258ec0ee85e5047e0ea403690a9229a1394a1a87f30fea443c3c880dd23c20d5c326811f1462173208fc5b321c903769c889f7008e05a4a8c80ff288e194c2428519023e04b2036c1bf005e04340c9858f0df60f240ed80710cc6011c2d3837d27220fe40ee85e5064a0ea412a908100da097c06f80dc84bf01ec2ed860520ce236418b8819250a0984bef90af099a5462036c02f103a1ed43d3900900d90376840807b005e4e441fc83c904be55cc3d9928501ba5f7c26684d52a3242ba12fd0810e161c0c9c883f913ee011c0d4831704be21bc407881f2a9241dc13090af02d2511c32984852e0a047e1ca972904d2047a130c0f70ea9097e3198ded00f6176c2c797df05a6133470a951910f642bc1c285af1ba5037606e8ded00f600bc94297df05a6133470a951910fe42bc1c5804f147509561fc858f23be0c641618c0083bb3f3484591772726477c2ed807b0fe657ec13992850ee2037c48d97de80e305f437d8193037e0f240ed84f1075201c40ae81dd1c8e4c847e6908b230a00bc9c996ed0dfa1c14a1587fb0fea037c2d685af11361e441b48561116a4cc425741dd8b1e1c3c85c8e0321e101c6b1d89f70df6064c0df83c903b6163c023825503ba0df420983490aee384412f81d3019e01c438790b924063fe401984e50fe6206422e90b922ba50d469e829922420bbc164860724860e34433425fac76011c29697372db6200a12ac04703525c14b9b82550e1e0c5c85c92030f9a457212ad321211644fc8c241dd8fb61c3c7e691770e9a422a0edc42130de076c2ba852f03b64e0c96185a52b160224c5480110f620e9a0dfd63b037e02a20ecd3910b4e011c07f94470ca6558493397050d3e527a0dfd39107f2011c2d3837d0bca55ac0c9858f1e723cbc7708f5d1e0e00e48ef885f062e144469e95191ed1064eb1d921303264604387921483274e441fc80470b4e0df42f2956b2302479c7fa9159216a166c01c91df10be0c5c2888d3d2a3247fa0bed17d0e1e482a098c00501a2039c02383c102fa06fc2d393912ad60df41fc813123ce3fd47b791d100a642d42cd91df10be4d6c0d484bd2ffd04c600281bf27220fe402385a706fa1794ab580e701a204c40be83c10b1e064c7a791c91fc6451c01790a123be217c0d48317097a5c1469e91ca8327001407380d102fa011c0df85a706fa55ac37d83a90b62064c7708f5d1e0e286401c81d88327001407380d102fa011c0df85a706fa04c438783a9021a064c854858f23b5076677986af0c7e19fa0c9c00501ce03440be85db0b620d4c2c781bf0bca1bec1d4823f0586064a0dfc00501ce03440be81310e1e48542c783c123aa58ec05483a9021a476c85c413182fa0f041d48f39230245d42c783530b6204c48c2908b047200ccad7967d0fe61994518890c8263) (ReplayFast.packedGroup 6 0x28f432a82ad05c2562c13781a1008a49d4376897f0ada1c1c3c2827701360a6410c838d2622046e247817e81db1bb41378308802303b4091801104ee026c937958f2c5a056417686750235048e4e3809b04ee50f48658d3f213603b41cf958f2c5a02740ac8151041205741758c3109160fec7618ac9204a048cb3f43fb9aae263a104d5411592303a0a8ca3f09720bb433c8208824711dc26c952c81db04dc04d815103e24f4409180ed05d9048e04d815102b103b604d909b028e06a413b812316ee124caaa8ec3204a59fc23b84d911fd01f603e90b68003000407641e5800207920b9c00102e50fd6000853c86f300041bc43d780020f5a1f8c0010c790fae00085b887bf00042be43b58002156a1d8c00108b50ebe0008bfa875b00042df438b80021cd215dc00105750906000824086fb0004853437380024a3a1b2c0010bc10cf60008a76866f0004767432980022b7218bc0011b81035e00080d6861f000465e430180020faa17fc001201d0bf600093f085f3000450742f580025132179c0012cc50ba6000965685930004bc542c580023902104c0010b8507ae00081ea83df000498341d98002162a0dfcd1d1a61036e19e81be80170fe43f085a72ac2006400586830b4e19fc06d925d002a582c04d943881b751bcac4852c8017026c1b0800b2722591c34e812b01b61034909920120aa05a4b4f40db83b23db40b290508033169c92e983b00561b1400a80db003214bc29684bb2c16384c5f488028033169cc1d80190976036c2a7925d002a582c015939103c60fd433f81d70fc22d4c22285ec80331b3c06d925d00320054009802b03ae4e445f48c03273e03b206dc0db0d9e00ac9c887e10ccd036e015939101b631440f440db81b6075c40886af0d060b0406d85a71c26558492e802d0d8a00ac0eb939106c2002c09581d90b3a34a47b6905123fa028407780610b0d03b62d395612c16082206dd25d0032005c00a81d73076169c28282fd2f6e03b4ab0960b1bb20fcc0f795c5089207f406d42bd880a002a15cc3b72e7d0aae0cb93fc8537279ca27417586c205d214cc4cb30990a5e213897508610a2619892d284d709ac01196db190d09e623e8b1884eb12c41e5405f8476017a139c5f70cb509c6ac1932a84d31c3c0b642218bea198c386873d172d086e0a3899a81d7013c075878a80fb42e4783901300fa42020a6c1d1029908460228ee4841708448e6418d89ae23620bac06d00e105a62ca8174822b4bac2b389b281e3034c7d383612d2a5152069c0c51fe203747ca80d302ca3b82069c0c51fe2002c7fc80d30d723fd2069c09b1fee03747ca800b1ff23e9c45f87fb0f9e03147f88e5f01de3f0408a81a9001a1fe4472889b0fe64a1425f8fef1fae159437d870d1fe60d247f384652e3a11ac26684ad2fbe150c557400b9f4e03747ca800b01a503760628ff11fae039c068806d008e08844fb83a91fee03c42d3939107f23e9c2cd82470fee237430498690ace176c7dd8fe706fa02647fa8a190d5e0b0c06e85d110f2084a078cff900da3f5c06882211fee165c0628ff11f4e091c3fc88e52eba3fbc0b482b51f82191c5ff8ff4818b03147eb80f101a20f0407389f702e7169c02382c30d9e05e4a458a770d06184c94a40f19fae3e5406285a71f4e47747e080ef01a503167d38ff504363fe40b9820b1fde19141ab859f1fae3f0407b80f11f2a039c068806d04423f341e08ff7048e41e47708fe30fe61adc01980532cda2b5c486878d1a8a34f49b682230c6654bc0c682f3018a24ca105cff90b3e3f5c2268ff502e603c47ca80d1041608847f18ff7048e3b842d887f30ff61fd4019966d04361e343d6879108e63ea47e0421b9ff23fd40b98fd701e203d47ca4173875203447ca88bf0fe6220491987fb0f9e167c3fc88e5050a3fbc0b9847716dd05ce45f87f911ca167c2328fc129e63d5ca8d40f19ff248cc12587f50f221fcc3c6859501e23f8cb3e95f101363fdc77081730b2a287cb36952f0f2a058ca6e80cb27ce2242078cff90c563fc47eb83c106fe48cc12587f911ca1fec3e787f3110216541428fef08ee3b846648a1f09e61484645400b9fae48cc2d3800b01de3f0407891dd1fe103c67708ff504964b5447c40d39dc203c406981651fe103c6a9685951fe9034e7eb9233021a169c7fa8595049623fca9687f302ba1e3444086cf23ba3f0406984cd0c963fbc13495610d3a144c28b84c503ae11aca978fe281a73f5c2d38ff523ba3f0404d8ff70d9e48cc12587f311021654a96815f02ba23fc10d87fd0472034c7f383550bb603c400b909d1fde5494326846b0fda131c2d883c11fc503c61aa8ff5047236440a48fe300a659b402a92d907c5034e7eb80f124663fd41e6827304961fcc3c680d304e103c607880ef1fde5c747e042719fae3fd4139810d11fe54b40ae8ee12a5e05947f18ff103ae0f0436784132b561a7417d87e081a711ac13880d31dc109ce2cd82e91fed09c607480f12bd23fba069c03d04921fd43c8846b1fae169c11c88190f1a364447f952d0436057409f81651fe21b3c8ee97a31fea131c7e08fef07520f0413083571fc606143ca95f101a61322134c1651fe20b0436786c284c7029ca2e425f843e1f9a12ac341075908464138f4f07623dba0fcc3a91d1e03441da8ef883bb))))) (q (q (q (ReplayFast.packedGroup 6 0x6040e142938bba01e4017806f0f1e1e943d4927d0fde1edc1498d8e862b108407842f384ee0532171c5c90eee129c17188f312165f2cb7d42e38f8e1f643ab81f5294d097e18a8b46814b08b419882eb05c6097c04d80a503ba38149b484f11646249457d42e385d6097c05283c3045a57b4589827701e2029c562425f85d6026c05283c3045a077412f8de506460c446008b130d7a2b1418a84fb1641029637d822d00d20b8c04d827701e209b405280a71e0e3c7c3af8f7085c70cf417183c304c60bccaf68b4c867b097c11682f30647147417d93ac85e708b41988277078603c4154817e85c708b418884a32b8201a417382e3180e4e2c5f542e983ba1e0c269817e84c70cc4116425f845a0cc4249822d06222d9a116c1dd01360b9c171873d250613c47028493045a5904aa1422d85ce077404d82eb181e4a0c702849305c60d1a10fc77f02ad087617d837483e3005419e41e58f86152a0eec25f0cea19e433d81f10f062d1c5388c0103ba0c441898bf3043e0b1404d8c23039e1cec27881e528f249bc0bf8c2b079e087210fc6a10ada3a9413382f283cb30b44da89b114e20f1c30f81ce83bb19ec60081f1168e087c538825f0cea19e43c186fb03ba026c61681cf139e4ec49dd817f09e213dc423883f108a1cec615887d261223b4116856d03ca186c611977506be0f1c9d7858f0b6e4cca116c69f2d120bca0eec67b03e22d1c0ee8c2b0a26098c0bf8fd11c5e08b2131cc01039e4eec42387c521122b7c53890ab00d25edc60741dd8cf607c45a38187180229c40e7877f2776211c3f2886503ba541c0bf861728f214741918bf283bb097c33d84f12f6e08b417481dc84bf19ec0f8871b0e3a1bb438c86eb168e29c45f98c2b18020c4c1318c2d211204bc56f81cf206a1dfc12f88470fca1f14432832303725edc607806901c10c8e18981852a0e2ea4a59817f013a0f3417d842e84c719ec60081f1168e1bb45f983130dd630ac53884f72761097e5a3825f17e5069619181a4843b087413143af82f628aa1d6c147202d054e3b08152874717d46b642ed8aee0bb21cfc147073d0cce04d8332872b026cb5d437981364be21a1c0330d690136019804c85ab07fc16a433d8e3226b2121c2430ad907261d481c886731c149d9430981362762183c09b240102f613b80bc85fb166440542ed8b060ed2156c59b272614e49e34299954a2a0213cc6011601034e06993fd000909d604d827e84bb129450e422f819e3aaa116cc0f039e29c461197ab180108662329355058d082684190b283830dbc32e41a5ad6a277c0ec419b8fae09dc8c24197944629620acc52d2132149209ad2f3262215fc2bb946d31320cf41bc41238246147413b93fd0a26383c37492f31c1e1ba412e93d10269048e28e8011024504d60bf822f25fe2f3411980690ad5048e392871b0a3a4f44ac58b072ad63b0c607410b811619ec008854701db022c33d801105ca131c16e93d10cee09dc04d926f0cfa065c076838f058a07bc43140edab1634fc98882792e021c1c08d408b85ca022c9e8958b0f0a09dc04d926f1a7e0adc33d86770cfa00442af8ac90796155c0fe82012cb213d49a982fd0fd24c44b88408b85ca19ec00897331a7e021e56486be8023026c008867b1a7e022c9e882e5010e03b4988810b15920f2ca5297111a35042e0458011058619ec69f93d1010e03b4988812303960b9415b88230cb2065c4ed810b072a0eba091c09b023503b604593d100220b741728d3f0cf609dc04e809b0dd6146c99192f90cb21db409140878116004433e862f010e146c0cd83b0810f004416e82e501164f4469f867b04ee0274043882302462b2450a4087802219dc33e808b058a036417293d1020a0b741618d3f056e52c433d866304ee026c1c68cb5060e124c07689d1136e50f41d6844b09221db41e6844d034a04d40ac8545117222d4481889f189a021c63794b3196505663cb8105196e32c46358c4f19722bfc5e286e50d2626ac31183e0826b026c492813517ce056469b41a5820a026c55e9739034a04d45f381599566055e3118358826b5ce404d961528c61d2453e8359177903b6383848108f214cc1fa408b81da34fc13a808a807f070429a803e8117004433b867d056e34fc13780ed2b1e09dc04d926f08ce04d438d820903b213c4045867b02ae18b43838d3f013a0564761820b88fa2b220accc7319162db47338cd082af09dc988815702b108263c28277013649bc2bf893f25e605667618fda826b004433b958f04ee026c076926f08ce1e140458d3f056e24dc04d80051e820d0cb3c833881db004413b809b04de022c15b867b0cfa0b9411a813502b250f40764159ab1634fc38d87250e0e149c17c85f309c20fb449d8487128a120410594a50d7d04d669f867b05765b7c09a9773294a2b24b8887e8826b0ea41e586591fb503b6008826f05ba0b9469f82b70cf60b0c9a08f41000a026c13b90cb2b16426c04e85fd0dd61cec3b681230cb260bc076412395920f2c0c994a52e7215ca076c6eb0df6139c09a9303040e17542bf849107460ea4b02915b240242dc88f97712305022e00882b704ee03b2008c01104ee03b4116826f29de022cac581a1008a49d4ac78a3d0136048c3a98a37000a05fc0a58dab02a3253c97f412384ee0044076822d2b1e) (q (ReplayFast.packedGroup 6 0x49fc80990b304ee108484581bb017e0882001c02b082e0fe421095650fd6000c05180e123ca176c13880c681c31c3401e9047258a4a0201ec70d007a04242b78a8081471fac82a91e9242622fc3f987f9250a239417981cf1d5a1594338886d0eee1ac42b7864322b61064b8e862107b1000e01584212aca04c401584212aca1fac20b83f90d4e000c051870d01c2176c66c8a8081c3411c24d91e0814708e405191fd1d3e479482882470eee0d5c32285db007a1fcc30e87ef1502170434781aa8007108400180c784ee45fa001c41707f25594063904720264154826870d1ae2133c00140c7882e0fe4ab280c724fe42a4857818d3041031e01e849b1ae24802060d18f23021c44389922e816b165c0dc409f907e20ac42387c51096505414993da80bb078c13b985c80b71104121401f8752008438d87250e5a24fc1d383c1003e016c02e95e9013e05749d280b5018e038205ad09b0096030405a930081c3007c00e80130a2e148c0bd827a818f0574396909b009600849f489390a4e0fe4060c0052e7e09f4783409f8e361c9449f83a7003a004c1e080210e5a0774262851d27a203040b34041a6020ea424b40078e4a008439680070a3a60ec84d8041013e36ac97f80c702ba380c6e240c7a7a260ec980958b03ba031c263907126c5031e0089300813f14740bf4041800e1474c1d872d2136008421986fb000a01041dd809f01e23cfc6db8f70813f001c28e983b0e4a1c6c761893f27a2562c1524041808242d2003c02108661cb437d8007013e479c0a592130bb6166c3048db711b203c4942826f2b4e447204fc02103ba027c26080ed0576186c00384cb02ba124c21987310df613c42ca80c701c20014068811d30760c541fc92b91b6e1fec8bb90470f76083a070c1dd013e132c00384c101da0aec063859503ba132c0ae80210e621cb437d800501a255acc1d831507f24ae43fd87f70f762374298820f186241542e48562818f186c06383d1039d031e0ae849309e204746098a6d039e18d42a288bb24961654464825d01c2031c83d411d839e372460940ed8042110c23e8706800f008439680ed023a0d846d584330df6001a08ec3612cfd03b685a843300421cb437d8005215242dc0b4956b1b6e03c204fc11d216a0084396809f2ad604746d580ed08661bec00283b7000f42a485b85db07a6001c94c411d81da027cab580210e5a0474ab58005076e0774106973f07f2004208ec6fb000a01068f3814b0082484a076c09f2ad6008439686fb000a478c85892092e2201060208362813f10cc010872d0df603c404f91e3216205c4904409f81e21cb4219802103ba1beca5280ed023a335c068876b08564c042d085271532133404f81271b6e0f6c9099285109a2892093d1e7057242a2076c72d004203b4093983b02cf4c040bf41278ca6008439685170856119c2d385c481db0774a52820d00424d1c3b093d7088d008638d872503ba03b401083f90826021c33e812702ce0f9415d83f105f224fc260820d1d8650020b3c72d0e62008420d85172c5e09fa093c72d0e621c9438d80210836021c33b867d08260f1449f935f04fd021e01081dd28da238429184130a2e03b40b381eb04161c1c04381270761021e392871b0042145c0ee946d02ce07ac157841301da036404342af87ee00744f5420b8876588c7a241eb8042104c1e5816701da1c6c39281dd0b761c1c327824308fa0b8426241678042104c20d851707f203b4398872d04fe58bc3b382d70076426c1e28ec303ba51b4002816706ce5144244885703d60abc3d787fd02ba0b441248f06804303b43928731060e0de41dc80212ad6082c76183c5039e2d045368c0b182614345d6420b8e5a1c94398830706f20084ab5909b03ba0ee4ac5938311c2136c07685bb0e0e082c1e582a580220e92105c3792b16049c23e84c502ba00144dc945526ce42ba093c20b068900860ee872d0e620c1c1dc84e108624d4c32a86850b4e008400281271d86302ca2a8b1482cf13041068508824f03b401081dd060e0ee4270873108624d4c32a86850b4e163439687250e36136c2dd8707024e1aac043c4c1041a021a093c655100e090c093817e8043077418383b909c21cc421893530e5a1c9438d8379084e09fca3683f30caa1a142d389090796059c0108243087a0a949a2443183ba1cb439883b908c6109e04c827e8773042c398872d04fe0adca274307884e042c0ee946d0861049e00280f1024e4c4c3bc840b25da06dc1dc8306886305ac398872d085f4bcc13f40ed8a3a144c0ee842f01da51b4979442f8a3a144c213c73102d609d220fc05111f10fee11c85b10b1e56bc48695bf0fe50fd6387918087db1c34493856f20f10fae064822308110d1e1a385a487c75154002427b84f64df21f0c23129350f3e61f8601187909e613c8b0481ff1bbc07f83ea876b3c1c85c90770a7642cc3868954876327d4666439fb08614b20dcc1b90e1a27ea041c08307c50da6af888cf11ae1e343fe952f25b609247814111836e1f3c3dd97b10221024e0498f3c86bf1c341564037837200dcaa64141828207ea19ec6b924d1037619e834710360d8406e83478e460e7a19ec7b902f21cfa191c62d0be5070e3b786db09fa1c5448b891112060da431986ba80c300bc03087928313062422780c9030a) (ReplayFast.packedGroup 6 0x27c0de81e4813f03243be863681131434311822b22de4a4406493b91e722c5c72e80510b82171c04f94ac809f0f1c0e7802d0a1a188c1158087186245bc6009291019226c44da831106564ee458b8bf3108e17042e380db295a26fc027809e810f3004016822d07860c445a393b1005a026c9f5850109ee30cc1748c2a805b2ed40438a75187a3004505884511da20fc4159309108e1f14114833b005a0ea44dd89bd0c46032442594ad2a02244ca0a802f04b201e42ee858f0b66014404e827501120a4c05283a1027a04e42a440a59226014403c802f0311022653a83cf014e0cd45a6408794ea30f46008a0b108a23b43bf9515176900b60438c3d14ea30043bf802d28b5021e6098c3d14ea01a457182eb18623004505884511da30ec5da402d81922ed200fc003005a007c1868a5c803f300431182290696300400186af15ce4e743a5801f2f82309a016cc010006188c01680c91b3e4f7430080a7061a2d42016ca5114f208943008c54803f180410a8c3680273b4c77b84051dfd001e72490c68007001c17d851d275a001c96987850006001c28e80130c223004617877f14e2055c1e34013845a23840f78a7e800f000c3c293d10136004cc068a450abe07fc003802d03ba51b469f85a70d86021c187817f30ee007c550402d82fe004c003800327a22914097980d09e2026c37d802d011209dcc3b8349209e3dac90591fb15ee42c2044c1cf27a2387c600877f14e2031c5a3402d8026073c04480070f0a157c10081ff00064f44522980d09e2026c01692831c9a387c600877f014a12345388d35018f029cba48bf2814b073c1a4844715be29c48b68c22805b000c9e88277005902260098a4500064f4435e980d045a0c442788c0104be29c2003d3d10006026c009980d148a05fc003812300260f2a003c00701120f2c60740078796001a044ca71039e03c40538ac505c62e52009c01302fe000c9e8802d81e20aa4538401f855203c2009c01302fe026c0018785003e16149d28513181e073c13b802d0e6e30c437485c925e6052a00fc01f0006004c6188adf14e245e4600402d813a0ea4069802b026a59fc0a8814a803f000c015817f013609dc016926f026a007a016c17f005609dc04d87851bca1cdc37492f3003f0f8c6d54013800612ec003cc0f014a29c2001c09b01ce05fc19880ed01ce031c3c293d1000e387c94187371c9a1b9c016801301ba000cac5958f2ab2602c00f84670aea0224bf982d5091a0e9c15540dd800e00b400993d10662039c3c287370dce1ba470f827f01ba0b7413540dda74a0b7c2368376805b0cc43c287370dd2039c063816b085d004e1988785000e1cdc07680e727a24c04ac78013003f027406e85a480270d6c163400784c603b407380c70f0a4f4433b867d060e004c980958b2b1e119c6d5801f148a157c0ff800707520f8a003c0070b7a5964b88401fa60236ac9e8958b0e361e1400f800713d600147619454803f4c0438d8785078a12c449f801f03b209bc191401381da1c6c07380c7060e19f433b83310f0a4f4437d821d2ab249749d2827f0026005c233802d03fe157c4bc815b05b20422016c677018e03b4073925d002e119c9e88331002a004c33e955904fe1e1410e93a507524e441b0871b060e1bec2a186bd02121d8401681a7022661dc2af83c9040224fc22383a708d61aaca3e8d8b029603c42ce80f30236415415e9046823716540db8eba81e740d40798f38822715441e0821705fe5b8a016c7610d16497401683310cfa556413f83a90cee198c13186fb05de0b3c3528327060229ac2d587bf109e124c2ce8d8b0296092ca1587f30ff2585440c8839063a09848bd4109a4ba00b400a93912ab20d842b685eb2df20b2417787bf109e16746c5814b018a092c3f987f9103220e4130917b209a03d60db831e81db039c0638785301a15740ff82010662098c12997970e7650f433e81ef01da60d41f7817f091e4974aac81f081db19f439d81ef287a12a4076983907de046a076d83b06ee075c9b48e09002e044a073c26328d20804af6851d05f6031c3c28289066219dc33e873b287a0d9414b9835307212a2063c09b066249ba051c3a9206a05d455b401b8536006a041c02b0b4259fc7838005006a427c212938307f242a4482884d24fa09bc13b90772116047cb2a829521010156963824c802300ac00286cf078a3b0c0e7866309265cfc1fc860119a6042c0088c3114da3044be68c008057000c0228149005605cc9a0402b8056105c21095650146031c13b80551ee23db477c8f5d0fae3ce202ac277018e028c0018bef075201140a486630056105c21095650926027442780550b365d343f987fb0fea1e343d6879101c2020c8e79175208a1f5c8e44083ab9259b4111808281c348348f391810fae414a041d67d0f2a54bcaf880cb0d22495cbd380e280ab08e482a8ead23d2484c8e9915b19fa0d54125805315ae03bc3f9878b0446057c02a8082818f09dcab28003216a05a4015927f082e42a421083f92116230c427908112da49b2051c003008a05240b9400386c200ac20b83f92aca000c8f592170bb6028c03690b903323dca051c00320ae559490b802b0842484420b91eb033642e2001c00300560d8406880e700da01c404680bf02f203d433980bd16ad000e01584210006))) (q (ReplayFast.packedGroup 6 0x20c049851904fe58bc215406581f60db40208519003e0b9c0bc84c501260b0c094813700ca0f0423581c7024206a415a809b010609fc32b80c708260fe40ba8315047e1f6c044807300f650e48f490a90baa0e8c13840fb803e0b0c020813700ca0f041738179098a11ac1d481d303520b7415a809b0106305c9cb87970b1a15dc13f94390ece490ca2780732dd6040c1c187db01e208fc08980890daa1c5c8d9859d029612d41238647211e50241a983690fe61874b8586b10fde17e420c4041803e0b9c1618179013603fc00192831046010402380fa8083007c041817901fe000c41182e7098a026c02080930856145cb1782748083007c07f800310460b9c0bc84c501360b0c7268a3f2db60ad404185271a0a162402080fd0aee50e207ed35f04e901060bc801f01fe000c2938d0505ce1314411809b0106067c07e8047008103fe0bc96db003e0b9c16e809b010603fc297852d0a9e341408f811b2f36059a08dc4b104fe046ca1c411f81fe007c15a809b010637ea07fc01f05ce0b0c0bc809b010604341fc80ff0826047c41184c70a9e14442d48123024e079c55b870f29ed049e05480052eae09a434d412399a609fc0fc85f12c5e56c42dd839905f20c1431c411f803e0b0c04d80ff082616a4041803b07f205e433996db05ce0ad408683a9078a047c28884b1005e62b4120863f03ce001405194f70e1e192208fc4c50a520e4c2c483e903b103fe1d7801f058605e404d8083023e048c02383c106da03fc36541238106026c215411f827610aa041d09f07f200ac041811da9da001208dd6f9284615fc2c186ac82270d8403640898e2e1be485a8f07215e420404490a0822344848c287b7242d04263f581ec81ef518428f816b02cd03ce526821f01a632a2076c0f120a642d408887fb2a11039e39e81d10d3a2e9c2e48ba481cb073c5438ae11939037604d8f7081b7026ca2b80d38e52537a065cf532db252b40a140c784ca277c19b40a598a22fc204fd0ef216e59ac3cf40978f12280a049c38d07ce0bb406c862f078a0db41b781d9066e117c9be408981ee2172033c40d06bd0186172801e809f000cbb9402f887a024a016c9191601007e6008a71005a000c19d8229005e073c3bf8067108e20fc00f87c526120fe40278c33168e1d0c4da89b1078e188c06493db1d7252b442581fb0bee0292027c04f02ba00bc097804f00c230c453881f5137e05840af813f011200b482784b118510186044802d00ce007c42387c514e2013c11484bb0f3601840fa80e502be05848274061805a019c00f80890f0e12ec23a8a71039e0fe442387c5107e1dfc027802f04520cec04b897712f62d2c03083a101922cc2030c22903e6062c0c7863700c2039204bc02d00ce007c0448787097611d46158067107e29c4114833b030e130c1d04067839e282c538401f839e013c0178a71003e025c5bc916d00cd025e42387c5012e00b4001802f14e22d4461080a7282a2ee2033c04f1862073c3bf8a71005e02241d4802d00ce027a00fc02d000600bc0e7804f02ba02240638b43003e16d2063c84714e200bc044802d0006031c5a88c21232a5dda063c089005a12ec3c38a71039e00bc114809716f2180435484f10aad025e0e78a71259205fa027c04f18622b7cbc8802c809f073c04b808914e200b400180c715ce30dc25e97c1009e309a063c097005e2b7c5a380c702fe505c4238865005a022425e93a52a0a1d442888c2b23e6451461440c7805e0224538802d2592036c04fcb492f822d1204bc1cf0d2200bc0448a7104520cec01680031416211c41f87e5013e2d1c3a18adf259205fc04d93a52a0a1d4c27885110d524bec61581c3013a0714c6b8451079a0434bc792b3085500be016809715be00b4044802f061a000c0d18c312f8210cc0d483a914e230bc614806784520d344218903111e1f5424f813f27a65f0c29094dd1142014c03385c1070e1f2c94d402f805a29c41148003018e00bc6208c270efe535c06e8c210a3e4ffa017cc2301a630c43ba80c7035202241d48a7104520cec06581cf13c6623ca6b8601108e20fc42287c510fa23b496e93cb1c2a0a7401780532ade55cc2d887b30f1a0e2434884512341034e016830d0111031e04d802d0006034c6128c27018e30643008a71184a08a49d386231761034e016809714e208a400180d318822b9c3bf80dd1842147c9ff974681bb00b40018c4101b71d2c53840d38136031c1888a7101a61d2c0bf40d38eea29c404d8bb70c520d62063c02d000628d428f868303a102260448c31005a5e4456f81cf14e2031c92588451415031e5388c0f00d2212c1e3409f805a000c619408994e2073c114802d0006022466991790b922b9c04b809f005a000c04481cf14e2334c2e48229162e2ee2044c1cf0efe29c404494d7108a23b46078c3b078d022653881cf045200b4001831901122d04a888d4f182a3d245d6408994e2073c114802d000645e42e48089012e027e94585b481130c641888a71039e00b4001809b04522aec56c8d4f09321344568402d805a29c2043c26526f9013e1928840805b300401681cf078e013c619828d1415013e0e783c70c463004016822b010e30c41cd916f181e013c5a386a304264b92027c0871862073c1e3802d045626c44da8c010efa013c044831317e6) (q (ReplayFast.packedGroup 6 0x4d7a02ec2b7056a026c159804906ea0ddc2bc846d05de03340ac80c300ba06a4a52917d241205f418f40cd8df6000ca52917d28960c7a061c2b301570964048402385ba0acc13a809504b2026c17282e7056a0f1c0118087a132021a011c2b304ea0b9c172825901360f1c0118003010f073c07996d9043e065a011c2e705ca0b741598275002a021c04a82b7056a01241b6836f07520f24011809396ae0f72048c1cf012252b45488aa91fc217248c04091a0b6322a043c09504b20ad404d83c70566021c84c8090810f021c0018091a94a03ca043c087039e322ca568a90810f049c34a408183460d3202dc0c9019a02aa017c3a9005e61da025c6b909e500be07884eb19060cf40a5402380460e5c0d24023853e021a00ac2dd056609d404a825901360ad41e3849300460acc13a804901360adc3f58247002a0bbc16e87f910720b9417382b5009600bc9e0971d01f900be04d82b72f2e0bbc02487eb048e1fe441c802f0306181c23280d90c5e50b47ef83710136016c048402f879a026c15b979704ca0a7c1508259056a0f1c024802f07820db4081835d01021314049814d0d3a5e545c5408189620e2cbb6962e805f0c0c04d84cb005e0204048c14d19a5020617787eb048e1fe441c966718ae27943878080805f2dd42d185bb005e15b42aa84de80970acc13a804901360adc3f58247002a0994181829f05420bbc24982dd012a09643fc883905ca0b9c15a83c7075e03fc025805b0122030c00180f2818714bc258839e81231af426580030a9e14b4277815308f64b7c061861b050e4c2441f81cf2e82322a02dc1d72cce315c4f2870f01e203d40fc404b80921af412c8f8d0fd6091c3fc88e50ff61f3c3f988810f1a0f1c1fc805b07520f041b7836d26fa040c02585ab01225c74232851108d614c41c480f123a6472482288a523a902467c687eb048e1fe447287fb0f761fcc92a878d068203c4275809104ae5e5406a95cd26b655cc40a81810281016e35e849304b21fac1e384cb00061444b8e805b0232073c66f8c8b069a52b408d4119ade2315c14281f880b7153c04a8b7500b624fc11740ff80920acc13a809b056e0ad420983490c0e01243f582470fe61e343fc88e503ae0724219809189d659348e991cb23aa4abc8ba401589260b7413a809504b20ad404d83c7002a008e84c80f2802b09d4ad882dd0926096415a809b078e03fc00a802301220ac42bc885906f610b44308adb0a9e03ca07fc2752b620b7404d947d2872005c151857706f621641e0842d0ece0ebcb4d866c81fb27bc0a680818d3a0c7a027c04f046d012600f82b5056e026c1e380ff05160b9416e804901022b2407e40818092026c15a82b705ba0b941e380ff0516020407ec1a9007e1e8c3fc88e50ff61f3c3f99255263a515408c8123025e041454d80fd0006331c12d4119807e3ce481a91811d7e434c8b98a27023213cc064822307fe4bda040c04905ba0b9417382b501360f1c07f83a9022e132c66381cf20b6188c10f8a9b04a24e9a024c09b056a0adc16e82e5078e03fc14586bd009204840408123807e1e8c3fc883911ca1fec3e787f324aa4c741a081cf025e188c07e870f1252547432186410eee0dac424834d063a0c845438c4b15f606141f5412180922b22040d455007e3ce481a916b0c1a1b8a024c3e30102000c04d82b5007e0adc3d187f911ca1fec3e787f311020b7417282e7263a0f1c07f83a9098e048c024826f12b60484093c1cf20b6087c7f0412187520482024c29f01360ad415b85a905ba03fc0248275012a09940d2937d073a3b0a091c3a92aba03dc090d0351e860a1479d408185ca1af404d82b5056e0b741e380ff05160484137882312b60ea409182ef24ea00fc3d187f711ba1fe447287fb0f9e1fcc92a931d28aa020409780fd0eba1c3c1fc975d0a4e17f48da40fda8aa00fc82091c301fa18c486e95b50d8e4bdc1f5852a8103515401f87a30ff223943f9925524fa4c7479c903523021b8c8b990ff1d7e434c2798a271b1e032497b80810811048ea2a809d01360ad401f82b70f461fdc46e87f911ca1fcc98e83c701fe0a2caae8127025e04c431f8645056246dc091958e826319c449486fb14be1c24a0d8b5a825f515401f87a30ff61f3c3f9925520ae47148e38f4d21be56d4b9892f7065a0facba94127a3021b8c8b990ff21a6258c8b4412387f21d72090c49301fe09d412c809b078e03ce07981ce823f064c0e78a15295a4a4c08dca9514b220f453d4103812a0694a3e405b8aa2153c02d84de81ff0acc00f40fda082470c36f90dc81f71be407840f7846e2d7430c8b5b233e06ba05dc2310a3e02ec37840d7802a007413281a0818f482490590b100ce4812044d15f2312488c91093752251020e3008cd280cb026c54981cf191a087c5e840418106007c04d804100ca208c28f979b01ee09d2032c041038e074c00f81a905ce0b7415a81790136020c032854f0a2a12c49fd827f140a0df408d80cf05de56241e2830b0b1a020c0ba811301e20c7c38b8835107220643fc8249210209848574065803e0104094812105ce0ad416181790136020c26280650b52022406b83950a36026c13f816b02fe0c241c680c681af026c292858902fe09fc184944f071a0b14063c0d708950226032801f05ce05e426280410136) (ReplayFast.packedGroup 6 0x1fec3d687f3103249541b0801500921034031809320ae43c402888f915da488c1a4826d243644bc03c8a3a8127024c80f850721d1024e2d9841504da031cc3b9119069223c48fd4049803e0b0415f80cd003e0afc16080931f1a0b9432380492b3e5434a9c91c11b363ecc16585b30f3e09b41978ef31f7a1af420880ab85020bdc1d0887081270054055915c804700dc00f82c101360afc7c687a30fe61fac00a80231fea484c92a92cf00c60d4c02990ed2e5a024c323829104da619489c4093840a1774136911c804700dc1fc81d7003e0b0404d82bf1f1a1e8c3fd87cf0fe649543c687eb00465d4404980b70186408c87180ef06a62b5c1a1966c81870fe40eb83610f3e4154077953726b6103c438887728621e548e940b78fea1e443f992550136005481890d122964bdc3cf835315ae290cb3693f7044603541ff83428127026c00a80931f91008e00f82c1016e43c400f82c101360afc7c687a3006e0fe40eb80b700ba1fcc92a92f704da008c8ea828f009902de04d8037003e01741fc81d705820afc7c687a30ff223943f98647238202dc02690e0816f191c1fc81d70b6609b41978331009a02dc29684b5221a136c47891ca816f075c8e7405d86c2005403180c4809b0d4c1fd4037803e0b0404d82bf1f1a1e8c3fd87cf002a017401b804d016748948b2965b20c9013601b805d003e0b0404d82bf1f1a1e8c3fa87910ff61eec3d687cf0fe6206492a87eb05ca013404ad0fb20ae107c914404d9f1a0054012850721ea3ffc8b0805125ee1e7c077953926b6016ca9b91f104da4884209832f066244b435e8c9b012900de01b805d003e0b0404d82bf1f1a1e8c3fd87cf009a414c0779245240d013600a9158806f05fc00f82c1057e02cc82b809b1f1a1e8c3fd87ad0fea1e4402e80b701861eec0268036816705fc00f82c101360afc7c687a30fe6206405b805d019e54e4a86803d0c8e0ce492a87fb0f5a1fd43c880c30f760b94059804d803e0b0404d87a30fee23743fd87bb0fe61fac209804c819f007c160809b0f461fd43c882bf209e105480f40c38186033682b9001083e3ee2061c0492b3e00f47fd831502fd02de02e801f0582026c15f8f8d0f461fd43c8801522ba02dc2839154816f40bc20a901c815700547c885071f85017602e817e8127007c160809b057e3e343d187f50f221fcc40c92550fd63f94055405d803e017404982c101360afc7c687a30ff61f3c3f5808720aa03bc05b9537241d02de20990ef075647a2055c01f05820afc04d900d1f363edca8695390dbe1e7c1968d470a561adc1118623019210d41368fbe812705fc02e801f0582026c15f8f8d0f461fdc46e87fb0f761fcc3f580870126104c026905321da26248f3404d803e0b0415f80b701de013487883ab23d5013600f82bf058202dc077881924aa0b9411c86472a1a54e419c833f01560d54477882f23be01ec2ed8ef301d6013406f8633278e16bc21440aba1ca1e7c02d826d065e02ac88740b7a0ae407c7ec90468127007c04382c10126483403392148127007c04382c101360afc7c687a30ff61eec0499057006f484401b826d2241024e00f805d010e0b0404d82bf1f1a1e8c3fd87bb0fe6206492a82e50c8e0ce4049950d2a7200f4059d0eb0f3e016c136832f223602ae35e8095850610d2049c01f010e0b0404d82bf1f1a1e8c3fb88dd20a257fc099408786c2031202ec09b002a456c0bf8015003e0b048ae809b057e3e343d187fb0f761fcc92a87eb05ca0b9c02e808708264564816914d219e1e7c97b835511de477c03d805b1466037c08783ff164d021e00a902d007a455a02ec0151f2200f418a8fc480933e3c20a8f96804b408c20a905e804703c48909871242d006e99f91f6802b007c1598049078e026c15a82b705ce0b9416e8015008a09bc4ad801b026e02fc9398579004a041c011805d07c208c4336405d839e188c3b9819706b25b62012c049017e4ff409b802b008a00941e4802f83aa072c05980bf078e033c9be8101151a0e34c3a8aa1037e329411484d1039d00964ad80238352012401587eb00b9006e00a826f05660b744ad80490056026c15b87eb048e1fe447287f324fa0ad49ec80872ab2602cac7857900e60ac401282ef01ae14b40d9801b004644940179107205244d49859132810f005413782b305ba01240158045013a0b9417382b7056a026c1e380b7084610840e7809316ae3f84043829f24ea0db41e4937d072e06940fe85590ed220a4b4140938d2a0f72043c1272ae10176827969f23f500be7948eef097e3c82011cd8f267e412c8fc8f650a0e47da00dc01b225e448c89692af2209006e6c7933f23e1005615983c7056a0adc17382e505ba09d404a80150046006c04d9797190a01741e4802f2e3a1194b9d853709d900be0c1802f02fd017605582748037008c00a82dd056609d404a809b00920adc3f582470ff220e417282e7078e01740438003026e08d41e48095019e006c232942d07260dc47ef401b8a4e274c00d95b0810f0acc1e3809b05ce0b9413a825905ba025415a8087004614bc16e82b304ea025415a8159078e0b9c172809b00920adc3f582470ff220e400a805d07520f24061801b0125030eaae84650692099c1c691a5090a120c7c9855309bd006e15093e90c0e0e441c7801b06e2)))) (q (q (ReplayFast.packedGroup 6 0x61b403d824f23cd003e0198023001209143f9927d2302005400783f91fea3924031840d2a92513c898400f8926007c011800901e20034161809b006609143fb88dd0fe649540608563278e159c2eb85d9241a485487683ed29521ddc02b400d804600248c08033048a1fdc2cd80f10f6e166c8c0809b241a414c88e8ef101c21c4c20080990be201fa004c09b003e56bc3fa8791001e00341618009241243bc20a92168013007c00682c3001e00241fc95af0fe649f404d8015002e5e6c0788063080a007c161802306c20b94173806d02ea0f24046954906fe01240df838d1a1a40fc23880258c8e05ba00bc03306c203c420680d1242243acb2383a91e1500360078009003e008c17282e701360054163800d0b2a00cc00592090006027c08296d91e923d4a006c01f002a008c163800f00120fe4ad787fb0f9e00cc173809b001660ec1d480f100c610342028017077261dc872800d208d005e34e964700d64142007c00907f2007cad787f50f221fe441c87fb0f5a1fcc92a85950066008c1b0809b002a075c00782c7021a0104bcd83a9002e5d4404383b324ee460c036940921de029c2e6879f273a0c8200bc3f903ae16541b0805d018a10340ef91cf0c8e0132007c3f903ae007cad787f30f1a165401982e505ce026c00a983b24ba0ea400b859d01e2002cb5880030cee49dc26280a108d628eca9791cb096a474cbe2840d239d002600f809b001e002401e82c30066009201ec009001e026c90483bd21de4154006c16506590026007809b21de003c00480230082021cad787f324aa026c00a879f04ea09649b9803d20a900260078023001a002201bd0d9232e10548c64009803e00cc04d80090586009690483bd21de3c2c90b4009ab5e1fec3dd87ad0f9e00cc00a894b004a02bc004920911f24152012cfff1f9201ac7cd400d801e008c1b0809b001a021c907809b0046007cad7918305861fd43c887f910721fcc92a859506c206f408490ef029a03442d9879f06420ea410f85cc801b56bc3fa87910ff220e43fd87bb0b2a00cc04d894b03d22de413a842d078e56c417780c503da02bc006918321de4154bd2831b0b6601a49ce85cc801f003c01180250082007c161810d2b5e1fdc46e859500660d8417282e701360054078806d01a202349e393350752028c1e485db009206fc01b838d02222ce48f54049802a44649b991e2806f4cac35c856714310096011809b003e003c16195af0ff220e4019836101e2053406893c700e20ea42b385d52856009476e81bd01f60c7c039807e804b008c0788361001e03441d4809b003e0b0c0a6810d0b2a0f0415681de801f008c0078025006e03c2007c025001e56bc3fd87ad0b2a008c04d80f10d3a09d40f6817711f24814333842d2b620bbc0fb917c804b007c00a8023058e198cad787f3250a49543fb8595006648ec012903501e2407c3db879f204e40fc1699373208d009601195af206a1fdc46e87f910721fcc92a8595006603c434e901f20a21edc0f6879f12e61c4ca568320801f008c1b08025001e031401bc24f2b5e1fec3dd87f324aa49f42ca8015006e03bc02480510f3e00f49ad954922ed012686b89fd21c900f6ad787fb0f7600cc02d8015006e03bc3fa87910fe649542ca805125ee4d6c165917730da06dc107807703da058c03482550c46351a01bd14d16d244f2007c025003e008c1b082e503d21af4ad787fb0f76165401980c50d3a03ecaa681ed02ee0f1c006800f00ee01d40aa815f04aa188c31294fe804b007cad7801500460b1c33187f3250a49543fb859500660d8481a923b004a031480f90450f6e1e7c0eb903f08260b4c823402580460d8481a95af0fee23743fc88390fe649542ca809b018a1a7480f905103da1e7c4b98713043e0c82011c2770136007c16087eb057e0c4400a8f8d0f461fcc3fc88e5004600dc02480251d0a00f478c8f8b259e191c10285fb10d900f600a8e85009200f420684051ee6220440c8ef92b2e54e478a8f7b1ebe16cc1a48f7530c623c40c84049802a485c7c48f352b2e3dfa012c0370046007c160809b057e3e343d187f310321fac00a8239004a3bf478c8f331dce3df46b98f8b00ce191ca8684bf1f060b341568f790e0a1bf41a48f63039e0d5430e8402807b00547758ed72b2e3b8a01bc0231ede007c01182c101360afc7c687a30fea1e443f987eb002a00dc1fc8e8503ae00f478d8ee91dfe3d64077835300b261941368f26807b3dcc1fc81d710323e343238087081a101477c80ef2a720bbc01e8f131eba3d3c1a48205039217e4788403d9e2e3d541a98059040a61949b685d5036a3c8a01bc02301363dc4012c01f00460b047b980231e26007c15f80231f1a009432385b31de63be401e8f5d049e3db2012c0151e5d008e00f82c101360afc7c687a30fea1e443fd87ad0f9e1fcc40c92550fd60d8400a803700460124059801f057e3e3416082e50136005404a80250a0e43d47ff91611d8a014497b879f01de54e4165953704da0cbc9ad912d0d7a02ac2074049804600dc00f82c101360afc7c687a30ff61eb43f5801500923fd4967806306fe014c03c922720ae20dc2f340798ff61f3c3f980792042596c87940798c8e08142ee85fb04da40ac993912a8093008c01b801f0582026c15f8f8d0f461fd43c887f911ca) (q (ReplayFast.packedGroup 6 0x27400b80138012004a00bc6bd002b296458980c901c6492c4228081160a134458040118012000c3798259211603c4004801100273c1c0048db48023296458983bf014e52b455f400f8012007c16082da8017020c0e740098016002406e400b8016515400b400b802e002404d816c8013008400b801f00160afc0048f3912821fcc161826f00260fe41fe821b0035002600f800b05ca00240218147001e004a004c017003e00ccba687f300160b0c15f80090136004c205801100822784a2a4011880e102c1a880330b36005411c8c0d1f8a3ed480383bb0b66191cadf83808017007c17382e505ba002401f974d002e002c010802305823ce4012810b0022026c00992fd011e007c00482e505ce3db4a2a83a91d862b2426585bb0b462aaa012ca55002d008e00f801504ee0b1a008c7f711ba1fec42a84070e2625cca0c8b13153e31740138d008017005c010801f001200fcba687fb10aa1fcc440859b05ce005401193f518f609dc163800b29da0fe4724810b22b2483490380112c1602c497998b123fd008e00b894f20a5008600b873301e1005e00480048027002408e400b8012253c0024009803e0b9404d801500460024006800b1e72004c161826f028e1fac9ec82470fe61fe493e88e5002e005479a8f652caa3c9a00dc0151ece3cb40568f1c80273ce400f8015058e60fc00d8f891f06166c009401b802a165400d8f3508de3aec77f401b8b2a3db4009c9410fee237400a871325023bdc0108f2c8017005400f82e500460024006809b0066002c8c08013058609bc0a387eb0f464f643f987f724fa2374012913703c2006a012c015004a458c91680ad226100967248713266a4a0488940138046005400f82e50012003400591810056026c163983f00264594912854120c9004e2d380332e9a1fec3fb87ad11ba004c01290f720c201442f383a917dd00962cd80150e264a048249151004306ec75d40138056417490f87d7246247ba006d56b08421694163400b8016007cad787f50f221fe447287f324fa002401580230136005400682c304de051c01b93d900260ef4025915d227659548fc401380264582006c09b0046002401595af0ff61eb4005800d0f9e00841de905502ca2c2c45e90f88043026c01180090056007cad787fb0f5a002c0068015058e169c3f9927d22c209bc9188013a25a59548f8400da06a436420f918c80170024005800d08420d1a006c01f0012002c0a3804505ca003c006801f0012002c161814727b209bcad787f50f221fdc46e85950056008c04d80130042074499a911a804316540198713266a4a0414c84152199004e00a80890e264cd49409110801b007c004800b028e0114172800d001f0fe48d1400d80460024005814727b209bcb15803306c201b4540400b803e00240118015058e08440058009003e005401182c72ad656bc3fd87ad0f9e00341de800f02ca22f458590ea801f0054163956b013a0ef4ad787fb115e1fcc92a8595002a407c828902d25ee1e7c042852b1c061c4c1658453044e06c4287400d803e002c004801500460b1cab585a7013600ac9028713246241fa005c009004640d4019800b077a1832005c02b22f90026011801f013600540048f3900163ccc7c4859b12821fe4472800d05863e2c3879760801b0024005809b1f12008c79c8ee7002a3ccca1a8f2526d61d347b1937301363e249b58ee7002a007c16389410ff220e43fd87bb0072166c79c82e7001a3e0c177800e8017002404d8f710136008c004801f0016004c16180151ed63cbc7b980a90049005e00a8f2f1eda07347b9401381e2002c04d80230012007c79c82e7002a005c01e8e850042004c0db8144807b005c00f802301e2002c00485951e720b9c0108f5d13fa3be2010c015058e169c2098021007a19fcb0585bb1c22025cb5a909916ad002e0048023003e0b9c00a80f100920104163804d07f2101400583b91eb901360248023008203c401c8009310e1fdc2ca8f39002a1edc77c8f1f036e1d349b98f5c809303c40048049081a3db2024c023003e005c16180f100720024c4387f711ba3ce40248635003e0b0c3fc88390fe61e3404d802300123ce41b08f6d1e2602a406881bd06420ea41e08109141a59347a7404980aa25cc7c3401781e200e40118009003e621c3fc88390ff61eec2ca8f3905ce00541638ed90e9a09d400682ef2b623d84007c40d0072007c173809b015e01cca1c85d51cc6582a006c015063e1bec38996311e61002604d8009242600cc00f8023001209143fd87ad0fe649f48c082e505ce00542cd800f001a3fd400b83f91c924b3c031834906fe0d4c0299549007a0b1c02393972f3615dc1d4806f24ee02841a18a3b01d2486490e9127025a0dcc3878099026e0ca40df403d8b4e1efa00bc0090046007c00b82c3006609143fb88dd0ff223948c0875d2429005e00480232302003c0068ff5006609143fb859b0f6e1fec3dd8015002e414c0b280ec802f4604895905d30da01ec9b991ee801b003c019801f0046002412287f911ca1fec3e79181002e0034206920c801b007c0048033048a1fe4472800d058600548ac920d039a485200bc0151ffa400c7e381cd20160b0c2c08f98801f008c0049181003e0b9c00a800f00820b1c00b8e490042002a00bc033048a1fec3dd80f120a6) (ReplayFast.packedGroup 6 0xebc1638823098e000c2a780131da2075c2d1847f04fe14442f784df08823e4a009c00919a61c3c85c40118012002c8458361002a018439e801719a609fc1e382590022034439e80e70049002e0048015003e018400682b3057e42dc004836117e2004c0058ed103ae4644209801b001203c4783906d2026365c26c805f2151002e0048f8d0662002c136801b1e0e41b480990811b2e41dc12780ef047a42a2009cf8d002500960048f0d12de01a4532401780121c3c862401580c2003400f83a9002e0054012809d00560f1401982b7006e1af400d80090cc60f141bf84931e0e41b4840967509ba183cb0b80e4806f00ac0024033801242dc004800d0056001404e86bd0066010413783b48067002484d803f00363c1c0048493211641b485c80510e1e00cc9ab83f91b5614ec32280b1215d00ce00f827d2b360d9c08a884d10a6214431a925511ca237401985cf25ee1e7c4d580c90f824a72019c00920d61d748394031801242da013c009000a422c078901308d253da012c00d002a005c1e3827f04b2124c079401b801242d200ac277003e0b0415f82b306220ea4006801b04da00241e083611f1a2fc400a40178752003400f8003002e0094137802b004e0eb40ce96a2804f007c01580030752009c15b960b005f002484d908b21023c1c83690b52026001485b9077101216cc07782f10bba42a417e8dd3216655dc8574027803e00ac1e3800307520b74163895b0012007c163828b007e426c8458f0720da42d485c9013000a053c8578fe109ba13fc0d683eb26cd009600b800d003e00941618041004d00b61e0836d085a56c4b5a830a804f002485c90b7216608241104025802e003400f83a9004a002458a909b156e03c4809841d0009009613f8003078200946ec96310b4e006433f81c10ca20c5c013842d07be153c56d4027ac5e4c7c153820714590096004908b06c23e342588bf1058e1194010c009018a404c0db814e802f003413b801f04da0b0415f82b306220ea400b801b801201f400240178012000c00f82bf1f1a029416082b306c20f0400ac0091b2e4204062906d202642dc83b89612141004e0049081018a42e480990b7016a42ca006c00d001242c2006c01f001a0afc00a802300260b9c0ae82c3057e005c0a38043003600845679283217a5cca010c147056a19cc05e401b828e31d200bc3c705ce057415f827f04b23d4cb6c94ad032d004e00f800d057e0b0c011801502ba0f1c16e82e7056a000c009801b04de051cb92903b002e067438f401b82ba09fc00d81292f420024a27854d06ee42b200dc3c704fe0964001815d0121004e001801f001a00541e382e705860afc15a801304de051cb928023002e0f2c210834f16ad005e0048147013a086c9ef8d8916b62d74b3c861928a6080c10f86b918e24574178907c802709fc011801b2f42005a003c0090026001c54c8c93295a33fa00dc00302ba006c1e58047025a5b6c5ab80f90dea0f5c0df8ca5063258ca00dc27f002f513c0048d8b02fd005615f8015002e0b9c1728a592e6a0f1c10f81ce802f005415f8003003609bc0a382e705ca008c00b83c68037000c00a82c3057e0ad413f8259078e0b9c17280110026006c01197a115820efc2e48b2e8037002413f8b13289e5e6c8564015857e005400d814700860b9401291a28037005415f827f04b20b9c172802114b1005600482bf056a000c00d826f028e009c17383c7002a0f2c210908b069e06ba00ac1470d7a027400a402780060f24a8281db0795006e00182bf04fe09641e382e50022044c1e540138012431c1fa90c88023296459694ad16090036009800c801f000c008400d8012007c0078765078e0b741738027013a02fc00690b1065e00b400d8014805b29641148afa801b002400f800f0eca0b9c16e8027017e2c4c52c83c7065e06a41d4800d20de43048618f09211a4054baa8051006201bc94387ab0c02087cbe4400d85ce0b74013800d026e0f2a006c0bf013a0f1c173832f0eca00340828014801b02e4173832f0eca0f241e5931b005e0032013c76514b20f1c19783d5190a096427880270cc2296c065891901a62c02013c009190a13c41ea82590eca2c4c013801114b6249413c90b6804f002409b8e61215900860658a5a80230cbc9cf8b530462065426f8124801f007c03082e7078e0044007827704de004c00490b10046005c00dc0032949005e004809d01ee2cbc1df86f7161a172485a400f8022018400f800f002609fc12c83c705ba0b9c52c80230036000c52d94a501b65ce4580401180c2007c0078011002e09bc0108013004b002413783cb21161084012873d056e4dbc1194025801206bc37b87692165008600480030796422c21085590aae07f43a79721002606ba00bc01f001e01841e382dd05ce1bcc12c802100260f1c1738a5914b6005c01180cb01b6533401640238012422a010c0090006422c009801b80120d0452c8017165e0efc4b78faf0c6a188ca569333160a2ba440987030d260e12008c00f00c20f1c00f82dd05ce1af4008801b2b1e004c52c80c9013a0054071808b24960b1cbcb92831c9a22ec422937909e215b4971876d2e79006e008800f00c21bcc12c8013078e29645898a5b002e14346c18b00802f296455f94ad159500460078061078e007c17380030022))) (q (ReplayFast.packedGroup 4 0xdd2002c009003e0b9c00582e5000200340088117000a59fc4618cd2800b00ac0f4979b3052208c2bb80bb10660074a1c40018022007c173800b001a001c000909b0012007c16182b7075206a48409013000a03bc9c3400185ce0f0416182e505ba00ac9cf827f026e003c00040078012004400f82e7001600340038041216e002400f82c717e206a400a83c5007e053c23b865f0431005e58a8026802b00245f8802b1f1a0024845802b06c242e4809802101e20d2445290a8800f002485b83a9000e00240028f072172005485940078012007c173800b06662fc4008800d00560f0484581e91f4a005c15a812906fa0bd413f83c704b202640168007281208fc6cb812b11b642a200ac035080e00a4386856f12a5004600f82e7065e002e006801f00c20054005801100260adc1618009005659fc137801f0046013c37a802e8027002400f800d005659fc85b82dd0926008c00980032f2e064c278891900c9004613b800b8012007c00582c1002a018416e800d2b56422c0019571024e0f1a005c009002a007c03082dd0d7a00342498bf1001600ecb3f8b1500623ddc0e7800506a2006c1b38633109a2144783906d24aa237411d85b30b9e1e7c1398cd330d2000c198811e8017002485b8009003e002c845801500c20b7400680110082) (q (ReplayFast.packedGroup 1 0x147cb0580192cfe06540178274800f0004008801f05ce002c00682e5000a01040038013001259fc00b8030800f010416e802b104608c433086cd0af2) (ReplayFast.packedGroup 0 0x26c004800d003e0b9c00580110002001c15b82c305ca001426580030462)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38827 : (runProg 6 (evenMask 217) (s38827,get4 s38827 0) p38827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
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
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h42 h84 h86 h88 h92 h104 h106
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u28 := (R u92 Z1394 92)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38827 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,Z7030,(R u1 Z3 1)⟩,⟨(R u79 Z744 79),(R (R Z4542 u96 96) u120 120),(R (R Z7821 u40 40) u104 104),(R u79 Z744 79)⟩,⟨Z1932,(R (R (R (R Z5535 u26 26) u42 42) u96 96) u106 106),Z1932,Z1932⟩,⟨Z2767,(R Z6230 u82 82),Z2767,Z2767⟩⟩,⟨⟨(R u1 Z211 1),Z3697,(R (R (R Z7220 u40 40) u82 82) u104 104),(R u1 Z211 1)⟩,⟨Z1141,(R (R (R Z4842 u42 42) u72 72) u106 106),Z1141,Z1141⟩,⟨Z2225,(R (R Z5692 u42 42) u106 106),Z2225,Z2225⟩,⟨Z3013,Z6608,Z3013,Z3013⟩⟩,⟨⟨(R u65 Z446 65),Z3858,Z7436,(R u65 Z446 65)⟩,⟨Z1490,(R (R Z5009 u96 96) u120 120),Z1490,Z1490⟩,⟨Z2363,Z5816,Z2363,Z2363⟩,⟨Z3185,(R Z6747 u68 68),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z619 15),(R Z4146 u96 96),(R (R (R Z7715 u40 40) u104 104) u116 116),(R u15 Z619 15)⟩,⟨Z1783,Z5164,Z1783,Z1783⟩,⟨(R u113 Z2531 113),(R Z6034 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),(R Z6877 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3572,(R (R Z7065 u83 83) u116 116),(R u65 Z26 65)⟩,⟨(R u15 Z762 15),Z4646,Z7844,(R u15 Z762 15)⟩,⟨Z1968,(R Z5558 u26 26),Z1968,Z1968⟩,⟨(R u63 Z2814 63),Z6315,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z251,Z3735,(R (R (R Z7258 u40 40) u82 82) u104 104),Z251⟩,⟨Z1268,(R (R (R Z4883 u42 42) u72 72) u106 106),Z1268,Z1268⟩,⟨Z2259,(R Z5730 u96 96),Z2259,Z2259⟩,⟨(R u127 Z3051 127),(R (R Z6638 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z491,Z3882,(R (R Z7473 u40 40) u104 104),Z491⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5037 u42 42) u106 106),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2390,(R (R (R Z5844 u42 42) u106 106) u120 120),Z2390,Z2390⟩,⟨Z3213,(R Z6787 u68 68),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4360 u87 87) u120 120),Z7743,(R u79 Z658 79)⟩,⟨Z1813,(R Z5187 u120 120),Z1813,Z1813⟩,⟨(R u49 Z2551 49),(R Z6090 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3335,(R Z6907 u82 82),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,Z7135,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4706,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2022,(R (R Z5585 u26 26) u120 120),Z2022,Z2022⟩,⟨(R u49 Z2914 49),Z6496,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3764,(R (R Z7284 u82 82) u116 116),(R Z295 u72 72)⟩,⟨(R u92 Z1327 92),Z4911,(R u92 Z1327 92),(R u92 Z1327 92)⟩,⟨(R Z2289 u106 106),(R (R Z5754 u42 42) u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3096 u28 28),Z6666,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z3996 u26 26) u72 72),(R (R Z7590 u40 40) u104 104),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5105 u26 26),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5895,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3233 63),(R (R Z6836 u68 68) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z695,(R (R Z4410 u26 26) u120 120),Z7764,Z695⟩,⟨Z1846,(R (R Z5455 u87 87) u96 96),Z1846,Z1846⟩,⟨Z2652,(R (R Z6144 u40 40) u104 104),Z2652,Z2652⟩,⟨Z3394,(R (R Z6964 u40 40) u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z146,Z3649,(R Z7167 u116 116),Z146⟩,⟨(R Z1046 u22 22),(R (R Z4757 u72 72) u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2130 u106 106),(R (R (R Z5635 u42 42) u106 106) u120 120),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2961,Z6556,Z2961,Z2961⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3816,(R (R (R Z7363 u40 40) u83 83) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z4973 u26 26),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2330,(R (R Z5789 u42 42) u106 106),Z2330,Z2330⟩,⟨(R u63 Z3137 63),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z574,(R (R Z4040 u72 72) u120 120),Z7625,Z574⟩,⟨Z1712,(R (R (R Z5141 u42 42) u96 96) u106 106),Z1712,Z1712⟩,⟨(R u49 Z2509 49),(R Z5988 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),(R Z6859 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z718,Z4498,(R (R Z7797 u40 40) u104 104),Z718⟩,⟨Z1897,(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),Z1897,Z1897⟩,⟨(R u113 Z2727 113),(R Z6191 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3454,Z7000,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3517,(R Z7034 u116 116),(R u1 Z8 1)⟩,⟨(R u79 Z748 79),(R (R Z4561 u42 42) u106 106),(R (R Z7825 u40 40) u104 104),(R u79 Z748 79)⟩,⟨Z1942,(R (R Z5541 u26 26) u96 96),Z1942,Z1942⟩,⟨(R Z2778 u22 22),(R Z6260 u83 83),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z221 65),Z3704,(R Z7239 u82 82),(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),(R (R Z4855 u72 72) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2236,(R Z5708 u96 96),Z2236,Z2236⟩,⟨(R Z3017 u106 106),Z6622,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u65 Z452 65),Z3863,(R (R Z7446 u40 40) u104 104),(R u65 Z452 65)⟩,⟨Z1495,(R (R Z5014 u42 42) u106 106),Z1495,Z1495⟩,⟨(R Z2370 u42 42),(R (R (R Z5820 u42 42) u106 106) u120 120),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3190,(R (R Z6759 u68 68) u82 82),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z630 15),Z4170,Z7723,(R u15 Z630 15)⟩,⟨Z1789,Z5168,Z1789,Z1789⟩,⟨(R u113 Z2538 113),Z6062,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z6881 u68 68) u116 116),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3578,Z7078,(R u65 Z31 65)⟩,⟨(R u15 Z766 15),(R (R Z4656 u42 42) u106 106),Z7848,(R u15 Z766 15)⟩,⟨(R Z1972 u104 104),(R (R (R Z5566 u26 26) u42 42) u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2826 63),Z6346,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z268 u22 22),Z3742,(R (R (R Z7265 u40 40) u82 82) u104 104),(R Z268 u22 22)⟩,⟨Z1282,(R (R (R Z4887 u42 42) u72 72) u106 106),Z1282,Z1282⟩,⟨(R Z2263 u42 42),(R (R (R Z5734 u42 42) u96 96) u106 106),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3062 127),(R (R (R Z6643 u40 40) u104 104) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z502,Z3886,Z7479,Z502⟩,⟨(R u86 Z1534 86),(R (R Z5041 u42 42) u106 106),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2397 u106 106),(R (R Z5848 u42 42) u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3217,(R Z6792 u68 68),Z3217,Z3217⟩⟩,⟨⟨Z671,(R (R Z4378 u26 26) u96 96),(R (R Z7749 u40 40) u104 104),Z671⟩,⟨Z1818,(R (R Z5419 u26 26) u87 87),Z1818,Z1818⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6102 u82 82),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3353,(R Z6912 u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3619,(R Z7149 u116 116),(R (R Z87 u68 68) u82 82)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4724 u120 120),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2028 u104 104),(R Z5599 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2927 49),(R (R Z6506 u40 40) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3771,(R (R Z7291 u82 82) u116 116),(R u15 Z308 15)⟩,⟨Z1341,Z4917,Z1341,Z1341⟩,⟨Z2293,(R (R Z5768 u42 42) u106 106),Z2293,Z2293⟩,⟨(R u92 Z3107 92),(R Z6690 u116 116),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4004 u72 72),Z7601,(R u79 Z539 79)⟩,⟨(R Z1629 u28 28),(R Z5109 u26 26),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨Z2477,(R (R Z5927 u40 40) u104 104),Z2477,Z2477⟩,⟨(R u63 Z3241 63),(R Z6843 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z705,Z4438,(R (R Z7769 u40 40) u104 104),Z705⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R Z5462 u87 87) u96 96),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2664,Z6156,Z2664,Z2664⟩,⟨Z3412,Z6969,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z159,Z3663,(R (R Z7175 u82 82) u83 83),Z159⟩,⟨(R u86 Z1059 86),(R (R Z4814 u26 26) u72 72),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2135,(R (R (R Z5656 u42 42) u96 96) u106 106),Z2135,Z2135⟩,⟨(R Z2986 u42 42),Z6568,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z406,Z3826,(R (R (R Z7378 u40 40) u83 83) u104 104),Z406⟩,⟨(R u92 Z1436 92),(R Z4980 u96 96),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z2343,(R (R Z5796 u42 42) u106 106),Z2343,Z2343⟩,⟨(R u127 Z3152 127),(R Z6729 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z589 u28 28),Z4070,Z7691,(R Z589 u28 28)⟩,⟨(R Z1736 u42 42),(R Z5147 u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2515 49),(R (R (R Z6004 u40 40) u68 68) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z722,Z4510,(R (R Z7801 u40 40) u104 104),Z722⟩,⟨Z1905,(R Z5509 u26 26),Z1905,Z1905⟩,⟨(R u113 Z2738 113),(R Z6203 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3460,Z7011,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3536,(R Z7043 u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z752 79),(R Z4610 u120 120),(R (R Z7829 u40 40) u104 104),(R u79 Z752 79)⟩,⟨(R Z1946 u40 40),(R Z5545 u26 26),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2796,(R Z6272 u83 83),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z232 65),Z3721,(R (R Z7245 u82 82) u116 116),(R u65 Z232 65)⟩,⟨Z1251,(R (R (R Z4861 u42 42) u72 72) u106 106),Z1251,Z1251⟩,⟨Z2241,(R Z5716 u96 96),Z2241,Z2241⟩,⟨(R u63 Z3024 63),(R (R Z6629 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z480 u26 26),Z3873,Z7463,(R Z480 u26 26)⟩,⟨Z1500,Z5021,Z1500,Z1500⟩,⟨Z2376,Z5831,Z2376,Z2376⟩,⟨Z3196,(R (R Z6770 u68 68) u83 83),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z634 15),Z4186,Z7728,(R u15 Z634 15)⟩,⟨Z1798,(R (R Z5174 u42 42) u106 106),Z1798,Z1798⟩,⟨(R u49 Z2543 49),(R (R Z6073 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,Z6888,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,Z7105,(R u1 Z37 1)⟩,⟨(R u79 Z788 79),(R (R (R Z4664 u42 42) u106 106) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1976 u104 104),(R (R (R Z5570 u26 26) u42 42) u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6415,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R Z273 u22 22),Z3749,(R (R (R Z7273 u40 40) u82 82) u104 104),(R Z273 u22 22)⟩,⟨Z1287,(R (R Z4898 u72 72) u120 120),Z1287,Z1287⟩,⟨Z2273,(R Z5743 u96 96),Z2273,Z2273⟩,⟨Z3073,(R (R Z6647 u40 40) u104 104),Z3073,Z3073⟩⟩,⟨⟨(R Z509 u106 106),Z3943,(R Z7483 u116 116),(R Z509 u106 106)⟩,⟨(R u86 Z1544 86),(R (R Z5088 u26 26) u87 87),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2401,(R (R Z5852 u42 42) u106 106),Z2401,Z2401⟩,⟨Z3222,(R Z6814 u68 68),Z3222,Z3222⟩⟩,⟨⟨Z681,(R (R (R Z4393 u26 26) u42 42) u106 106),(R (R Z7753 u40 40) u104 104),Z681⟩,⟨Z1826,(R (R Z5423 u26 26) u87 87),Z1826,Z1826⟩,⟨(R u49 Z2597 49),Z6118,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3366,(R (R (R Z6925 u40 40) u83 83) u104 104),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R (R Z7154 u40 40) u104 104),(R u1 Z91 1)⟩,⟨Z935,(R (R Z4737 u26 26) u72 72),Z935,Z935⟩,⟨(R Z2104 u42 42),(R Z5607 u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2943 113),Z6540,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3794,(R Z7330 u83 83),(R u15 Z317 15)⟩,⟨(R Z1364 u28 28),(R (R Z4952 u26 26) u87 87),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2303,(R (R Z5772 u42 42) u106 106),Z2303,Z2303⟩,⟨(R u92 Z3116 92),Z6710,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4022 u42 42) u72 72) u106 106),(R Z7609 u116 116),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5114 u26 26),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2493,(R Z5954 u68 68),Z2493,Z2493⟩,⟨(R u127 Z3249 127),(R Z6850 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z709,(R Z4458 u120 120),(R (R (R Z7779 u40 40) u104 104) u116 116),Z709⟩,⟨Z1879,(R Z5469 u87 87),Z1879,Z1879⟩,⟨(R Z2672 u20 20),Z6166,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3420,Z6988,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3671,(R (R Z7184 u82 82) u83 83),(R Z167 u20 20)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R (R (R Z4819 u26 26) u42 42) u72 72) u106 106),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2198,(R Z5662 u96 96),Z2198,Z2198⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z6576 u40 40) u104 104),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z415 1),Z3831,(R (R (R Z7382 u40 40) u83 83) u104 104),(R u1 Z415 1)⟩,⟨Z1452,(R Z4999 u120 120),Z1452,Z1452⟩,⟨Z2348,(R (R Z5800 u42 42) u106 106),Z2348,Z2348⟩,⟨(R u127 Z3163 127),(R Z6735 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z595,(R (R Z4096 u42 42) u106 106),Z7695,Z595⟩,⟨Z1754,Z5152,Z1754,Z1754⟩,⟨(R u49 Z2521 49),(R Z6015 u68 68),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3266 63),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4519 u96 96),Z7810,(R u15 Z730 15)⟩,⟨Z1919,(R Z5522 u26 26),Z1919,Z1919⟩,⟨(R u113 Z2745 113),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3467,(R (R Z7017 u40 40) u104 104),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3553,(R (R Z7050 u82 82) u116 116),(R u65 Z22 65)⟩,⟨Z758,Z4628,(R Z7834 u116 116),Z758⟩,⟨Z1958,(R Z5551 u26 26),Z1958,Z1958⟩,⟨(R Z2800 u120 120),Z6307,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z3729,(R Z7253 u82 82),(R u65 Z239 65)⟩,⟨(R Z1259 u26 26),(R (R (R Z4869 u42 42) u72 72) u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2249,(R Z5723 u96 96),Z2249,Z2249⟩,⟨(R u63 Z3037 63),(R (R Z6634 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z3878,(R (R Z7469 u40 40) u104 104),(R (R Z484 u26 26) u42 42)⟩,⟨Z1516,(R (R Z5029 u42 42) u106 106),Z1516,Z1516⟩,⟨Z2383,(R (R (R Z5840 u42 42) u106 106) u120 120),Z2383,Z2383⟩,⟨Z3208,(R (R (R Z6776 u68 68) u83 83) u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4342 u42 42) u87 87) u106 106),(R (R Z7734 u40 40) u104 104),(R u79 Z647 79)⟩,⟨Z1808,Z5179,Z1808,Z1808⟩,⟨(R u49 Z2547 49),Z6078,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,(R Z6898 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3602,Z7126,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4694,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2002 u40 40),(R (R Z5578 u26 26) u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6434,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z290 86),Z3760,(R (R (R Z7277 u40 40) u82 82) u104 104),(R u86 Z290 86)⟩,⟨Z1320,(R Z4903 u72 72),Z1320,Z1320⟩,⟨Z2277,(R Z5748 u96 96),Z2277,Z2277⟩,⟨Z3085,(R (R Z6652 u40 40) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z513 15),Z3971,(R Z7487 u116 116),(R u15 Z513 15)⟩,⟨Z1553,(R Z5098 u87 87),Z1553,Z1553⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5871,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3226,(R (R (R Z6832 u40 40) u68 68) u104 104),Z3226,Z3226⟩⟩,⟨⟨Z689,(R Z4402 u26 26),Z7758,Z689⟩,⟨Z1833,(R (R Z5430 u26 26) u87 87),Z1833,Z1833⟩,⟨(R u49 Z2610 49),Z6138,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3376,(R Z6931 u83 83),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,(R Z7160 u116 116),(R u1 Z104 1)⟩,⟨Z1023,(R (R (R Z4744 u42 42) u72 72) u106 106),Z1023,Z1023⟩,⟨Z2109,(R (R Z5618 u42 42) u106 106),Z2109,Z2109⟩,⟨(R u113 Z2953 113),(R (R Z6544 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3810,(R Z7351 u83 83),(R u79 Z344 79)⟩,⟨(R u92 Z1377 92),(R Z4967 u26 26),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2319,Z5784,Z2319,Z2319⟩,⟨(R u63 Z3126 63),(R Z6720 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4032 u72 72),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5134,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2502 u104 104),(R (R Z5968 u68 68) u83 83),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3253 127),(R Z6854 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z714,Z4478,(R Z7784 u116 116),Z714⟩,⟨Z1892,(R (R (R Z5481 u42 42) u87 87) u106 106),Z1892,Z1892⟩,⟨(R u49 Z2705 49),(R Z6176 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3439,Z6996,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3682,(R Z7197 u82 82),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z4825 u26 26) u72 72),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2218,(R (R Z5688 u42 42) u106 106),Z2218,Z2218⟩,⟨Z3002,(R (R Z6602 u40 40) u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z434 65),Z3847,(R Z7393 u83 83),(R u65 Z434 65)⟩,⟨Z1465,(R Z5004 u96 96),Z1465,Z1465⟩,⟨Z2356,Z5810,Z2356,Z2356⟩,⟨Z3175,(R (R (R Z6741 u40 40) u68 68) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u92 Z607 92),(R Z4134 u26 26),Z7708,(R u92 Z607 92)⟩,⟨Z1761,(R (R Z5158 u42 42) u106 106),Z1761,Z1761⟩,⟨(R u113 Z2527 113),(R Z6022 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),(R (R Z6871 u68 68) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z4528 u42 42) u96 96) u106 106),Z7817,(R u15 Z739 15)⟩,⟨Z1924,(R Z5531 u26 26),Z1924,Z1924⟩,⟨Z2756,(R Z6212 u82 82),Z2756,Z2756⟩,⟨Z3493,(R (R Z7021 u40 40) u104 104),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,(R Z7031 u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z745 79),(R (R Z4543 u96 96) u120 120),(R (R Z7822 u40 40) u104 104),(R u79 Z745 79)⟩,⟨Z1933,(R (R Z5537 u26 26) u96 96),Z1933,Z1933⟩,⟨(R Z2775 u22 22),(R Z6232 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z212 1),Z3699,(R Z7222 u82 82),(R u1 Z212 1)⟩,⟨Z1142,(R Z4848 u72 72),Z1142,Z1142⟩,⟨Z2229,Z5704,Z2229,Z2229⟩,⟨(R Z3014 u106 106),Z6614,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u65 Z447 65),Z3860,(R (R Z7437 u40 40) u104 104),(R u65 Z447 65)⟩,⟨Z1491,(R Z5010 u96 96),Z1491,Z1491⟩,⟨Z2364,(R (R Z5817 u42 42) u106 106),Z2364,Z2364⟩,⟨Z3186,(R (R (R Z6748 u68 68) u82 82) u83 83),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z620 15),Z4154,(R (R Z7716 u40 40) u104 104),(R u15 Z620 15)⟩,⟨Z1786,(R (R Z5165 u42 42) u106 106),Z1786,Z1786⟩,⟨(R u113 Z2534 113),(R Z6036 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3291 127),(R (R Z6878 u68 68) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3574,(R Z7066 u83 83),(R u65 Z28 65)⟩,⟨(R u15 Z763 15),(R (R Z4652 u42 42) u106 106),Z7845,(R u15 Z763 15)⟩,⟨Z1969,(R (R (R Z5559 u26 26) u42 42) u106 106),Z1969,Z1969⟩,⟨(R u63 Z2815 63),(R (R Z6322 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z256,Z3738,(R Z7260 u82 82),Z256⟩,⟨Z1271,(R (R (R Z4884 u42 42) u72 72) u106 106),Z1271,Z1271⟩,⟨Z2260,(R Z5731 u96 96),Z2260,Z2260⟩,⟨(R u127 Z3056 127),(R (R Z6639 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z496,Z3883,Z7474,Z496⟩,⟨(R u86 Z1531 86),(R (R Z5038 u42 42) u106 106),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2394,(R (R Z5845 u42 42) u106 106),Z2394,Z2394⟩,⟨Z3214,(R Z6789 u68 68),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z659 79),(R Z4370 u26 26),Z7744,(R u79 Z659 79)⟩,⟨Z1814,Z5189,Z1814,Z1814⟩,⟨(R u113 Z2572 113),Z6094,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3341,(R Z6908 u82 82),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,Z7136,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4712 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2024 u104 104),(R Z5587 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2917 49),Z6499,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z300,Z3765,(R Z7285 u82 82),Z300⟩,⟨(R u92 Z1330 92),Z4913,(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨(R Z2290 u106 106),Z5757,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3097 u28 28),Z6672,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u15 Z529 15),(R Z3998 u72 72),Z7592,(R u15 Z529 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5106 u26 26),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2454,Z5903,Z2454,Z2454⟩,⟨(R u63 Z3234 63),(R Z6838 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z702,(R Z4418 u26 26),(R Z7766 u116 116),Z702⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2653,Z6146,Z2653,Z2653⟩,⟨Z3395,Z6966,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z148,Z3651,Z7168,Z148⟩,⟨(R Z1048 u22 22),(R (R (R Z4761 u42 42) u72 72) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2131 u106 106),(R Z5651 u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2965,(R Z6558 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3817,(R Z7368 u83 83),(R (R Z377 u24 24) u40 40)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z4975 u26 26),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2338,Z5791,Z2338,Z2338⟩,⟨(R u63 Z3139 63),(R Z6726 u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z576,(R Z4042 u72 72),(R Z7627 u116 116),Z576⟩,⟨(R Z1733 u42 42),(R Z5144 u96 96),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2510 49),(R Z5998 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3258 127),(R (R Z6860 u68 68) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z719,Z4500,(R (R Z7798 u40 40) u104 104),Z719⟩,⟨Z1899,(R (R (R Z5492 u42 42) u87 87) u106 106),Z1899,Z1899⟩,⟨(R u113 Z2731 113),(R Z6194 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3455,(R (R Z7002 u40 40) u104 104),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3521,(R Z7035 u116 116),(R u1 Z9 1)⟩,⟨(R u79 Z749 79),(R (R Z4564 u42 42) u106 106),(R (R Z7826 u40 40) u104 104),(R u79 Z749 79)⟩,⟨Z1943,(R Z5542 u26 26),Z1943,Z1943⟩,⟨(R Z2779 u22 22),(R Z6264 u83 83),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z225 65),Z3706,(R (R (R Z7241 u40 40) u82 82) u104 104),(R u65 Z225 65)⟩,⟨Z1235,(R (R (R Z4856 u72 72) u96 96) u120 120),Z1235,Z1235⟩,⟨Z2237,(R (R (R Z5710 u42 42) u96 96) u106 106),Z2237,Z2237⟩,⟨Z3018,Z6624,Z3018,Z3018⟩⟩,⟨⟨Z455,Z3864,Z7448,Z455⟩,⟨Z1496,Z5015,Z1496,Z1496⟩,⟨Z2372,(R (R Z5821 u42 42) u106 106),Z2372,Z2372⟩,⟨Z3192,(R (R Z6760 u68 68) u82 82),Z3192,Z3192⟩⟩,⟨⟨(R u15 Z631 15),Z4174,(R Z7724 u116 116),(R u15 Z631 15)⟩,⟨Z1791,Z5171,Z1791,Z1791⟩,⟨(R u113 Z2540 113),Z6064,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,(R (R Z6882 u68 68) u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R Z7079 u116 116),(R u65 Z34 65)⟩,⟨(R u15 Z767 15),(R (R Z4658 u42 42) u106 106),(R Z7849 u116 116),(R u15 Z767 15)⟩,⟨(R Z1973 u104 104),(R (R (R Z5567 u26 26) u42 42) u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2829,Z6410,Z2829,Z2829⟩⟩,⟨⟨(R Z270 u22 22),Z3745,(R Z7267 u82 82),(R Z270 u22 22)⟩,⟨Z1283,(R (R (R Z4888 u42 42) u72 72) u106 106),Z1283,Z1283⟩,⟨(R Z2264 u42 42),(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u127 Z3063 127),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z506,(R Z3895 u72 72),(R Z7480 u116 116),Z506⟩,⟨(R u86 Z1535 86),(R Z5051 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2398,(R (R Z5849 u42 42) u106 106),Z2398,Z2398⟩,⟨Z3219,(R Z6808 u68 68),Z3219,Z3219⟩⟩,⟨⟨Z676,(R Z4384 u26 26),(R (R Z7750 u40 40) u104 104),Z676⟩,⟨Z1820,(R (R (R Z5420 u26 26) u87 87) u96 96),Z1820,Z1820⟩,⟨Z2594,(R Z6104 u82 82),Z2594,Z2594⟩,⟨Z3355,(R Z6913 u82 82),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3620,Z7150,Z88⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4726 u120 120),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2029,(R (R (R Z5601 u42 42) u96 96) u106 106),Z2029,Z2029⟩,⟨(R u49 Z2930 49),(R (R Z6507 u40 40) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3773,(R Z7292 u82 82),(R u15 Z309 15)⟩,⟨Z1355,(R Z4918 u120 120),Z1355,Z1355⟩,⟨(R Z2294 u106 106),(R (R Z5769 u42 42) u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3109,Z6694,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4006 u72 72) u96 96),Z7603,(R u79 Z543 79)⟩,⟨(R Z1630 u24 24),(R Z5110 u26 26),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2478 u40 40),Z5931,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3244 63),(R Z6846 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z706,(R (R Z4444 u42 42) u106 106),(R (R Z7776 u40 40) u104 104),Z706⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R Z5463 u87 87) u96 96),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R Z2669 u20 20),(R Z6158 u116 116),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3413,Z6982,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3665,(R (R Z7177 u82 82) u83 83),(R Z162 u20 20)⟩,⟨(R Z1075 u87 87),(R (R (R Z4815 u26 26) u72 72) u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2189,(R Z5659 u96 96),Z2189,Z2189⟩,⟨(R Z2987 u26 26),Z6571,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z408 1),Z3828,(R (R (R Z7379 u40 40) u83 83) u104 104),(R u1 Z408 1)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z4981,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2344,(R (R Z5797 u42 42) u106 106),Z2344,Z2344⟩,⟨(R u127 Z3153 127),(R Z6730 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z590 u28 28),Z4074,Z7692,(R Z590 u28 28)⟩,⟨(R Z1737 u42 42),Z5149,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2516 49),(R Z6006 u68 68),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3263 127),(R (R (R Z6864 u40 40) u68 68) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z723,(R Z4515 u96 96),(R (R Z7802 u40 40) u104 104),Z723⟩,⟨Z1906,(R (R Z5510 u26 26) u96 96),Z1906,Z1906⟩,⟨(R u113 Z2739 113),(R Z6204 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3463,Z7012,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3540,(R (R (R Z7046 u40 40) u82 82) u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z753 79),(R Z4612 u120 120),(R (R (R Z7830 u40 40) u104 104) u116 116),(R u79 Z753 79)⟩,⟨Z1955,(R Z5547 u26 26),Z1955,Z1955⟩,⟨(R u86 Z2797 86),(R Z6276 u83 83),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z233 65),Z3722,(R Z7246 u82 82),(R u65 Z233 65)⟩,⟨Z1254,(R Z4864 u72 72),Z1254,Z1254⟩,⟨Z2242,(R (R (R Z5718 u42 42) u96 96) u106 106),Z2242,Z2242⟩,⟨(R u63 Z3025 63),(R (R Z6630 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z481 u42 42),Z3874,(R Z7465 u116 116),(R Z481 u42 42)⟩,⟨Z1503,(R (R Z5022 u42 42) u106 106),Z1503,Z1503⟩,⟨Z2377,Z5834,Z2377,Z2377⟩,⟨Z3197,(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),Z3197,Z3197⟩⟩,⟨⟨Z643,(R (R Z4316 u26 26) u87 87),(R Z7730 u116 116),Z643⟩,⟨Z1799,(R (R (R Z5175 u42 42) u106 106) u120 120),Z1799,Z1799⟩,⟨(R u49 Z2544 49),(R (R Z6074 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3321,Z6891,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,Z7118,(R u1 Z38 1)⟩,⟨(R u79 Z791 79),(R (R Z4668 u42 42) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1977,(R (R (R Z5571 u26 26) u42 42) u106 106),Z1977,Z1977⟩,⟨Z2860,Z6418,Z2860,Z2860⟩⟩,⟨⟨(R u86 Z281 86),Z3756,(R (R (R Z7274 u40 40) u82 82) u104 104),(R u86 Z281 86)⟩,⟨(R u92 Z1315 92),(R Z4899 u72 72),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2274,(R Z5745 u96 96),Z2274,Z2274⟩,⟨Z3074,(R (R Z6648 u40 40) u104 104),Z3074,Z3074⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z3946 u42 42) u106 106),Z7484,(R Z510 u106 106)⟩,⟨Z1545,(R (R Z5091 u87 87) u96 96),Z1545,Z1545⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5853,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3223,(R (R Z6815 u68 68) u116 116),Z3223,Z3223⟩⟩,⟨⟨Z682,(R (R (R Z4394 u26 26) u42 42) u106 106),Z7754,Z682⟩,⟨Z1827,(R (R (R (R Z5424 u26 26) u42 42) u87 87) u106 106),Z1827,Z1827⟩,⟨(R u49 Z2598 49),Z6126,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3372,(R Z6927 u83 83),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3637,(R (R (R Z7155 u40 40) u104 104) u116 116),(R u1 Z92 1)⟩,⟨Z937,(R (R Z4740 u72 72) u96 96),Z937,Z937⟩,⟨(R Z2105 u42 42),Z5608,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2946 113),(R (R Z6541 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3797,(R Z7343 u83 83),(R u15 Z318 15)⟩,⟨(R Z1366 u28 28),(R (R Z4955 u87 87) u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2304,(R (R Z5773 u42 42) u106 106),Z2304,Z2304⟩,⟨(R Z3118 u116 116),(R Z6713 u68 68),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4024 u42 42) u72 72) u106 106),(R (R Z7612 u40 40) u104 104),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5116 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2496,(R Z5958 u68 68),Z2496,Z2496⟩,⟨(R u127 Z3250 127),(R Z6851 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z710,Z4466,(R (R Z7780 u40 40) u104 104),Z710⟩,⟨Z1881,(R Z5472 u87 87),Z1881,Z1881⟩,⟨(R Z2673 u20 20),(R (R Z6172 u82 82) u83 83),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3432,Z6990,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z194,Z3672,(R (R Z7187 u82 82) u83 83),Z194⟩,⟨(R u86 Z1111 86),(R (R Z4820 u26 26) u72 72),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2212,(R (R Z5665 u42 42) u106 106),Z2212,Z2212⟩,⟨(R (R Z2991 u26 26) u42 42),Z6587,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z423 1),Z3832,(R (R Z7389 u83 83) u116 116),(R u1 Z423 1)⟩,⟨Z1454,Z5001,Z1454,Z1454⟩,⟨Z2350,(R (R Z5801 u42 42) u106 106),Z2350,Z2350⟩,⟨(R u127 Z3164 127),(R Z6737 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u92 Z601 92),Z4116,Z7696,(R u92 Z601 92)⟩,⟨Z1757,Z5153,Z1757,Z1757⟩,⟨(R u49 Z2524 49),(R (R Z6017 u68 68) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4520 u96 96),Z7811,(R u15 Z732 15)⟩,⟨Z1920,(R (R (R Z5525 u26 26) u42 42) u106 106),Z1920,Z1920⟩,⟨Z2750,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2750,Z2750⟩,⟨Z3488,(R (R Z7018 u40 40) u104 104),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3557,(R Z7051 u82 82),(R u65 Z23 65)⟩,⟨(R u15 Z759 15),Z4634,Z7836,(R u15 Z759 15)⟩,⟨Z1959,(R (R (R Z5552 u26 26) u42 42) u106 106),Z1959,Z1959⟩,⟨Z2806,Z6310,Z2806,Z2806⟩⟩,⟨⟨Z244,Z3730,(R (R Z7254 u82 82) u116 116),Z244⟩,⟨(R Z1260 u26 26),(R Z4871 u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2250,(R Z5724 u96 96),Z2250,Z2250⟩,⟨(R u127 Z3045 127),(R (R Z6635 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z3879,(R (R Z7470 u40 40) u104 104),(R (R Z485 u26 26) u42 42)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5032,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2384,(R (R Z5841 u42 42) u106 106),Z2384,Z2384⟩,⟨Z3209,(R (R Z6777 u68 68) u83 83),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4344 u42 42) u87 87) u106 106),Z7736,(R u79 Z648 79)⟩,⟨Z1809,Z5181,Z1809,Z1809⟩,⟨(R u49 Z2548 49),Z6081,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3326,Z6899,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3604,Z7129,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4696,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2015,(R Z5580 u26 26),Z2015,Z2015⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6438 u116 116),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z291,Z3761,(R Z7278 u82 82),Z291⟩,⟨Z1321,(R Z4907 u26 26),Z1321,Z1321⟩,⟨Z2285,(R Z5749 u96 96),Z2285,Z2285⟩,⟨(R Z3093 u28 28),Z6656,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u15 Z517 15),(R Z3974 u72 72),Z7488,(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5102 u26 26),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5872 u120 120),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3227,(R Z6833 u68 68),Z3227,Z3227⟩⟩,⟨⟨Z690,(R Z4405 u26 26),(R Z7760 u116 116),Z690⟩,⟨Z1834,(R (R (R Z5436 u42 42) u87 87) u106 106),Z1834,Z1834⟩,⟨(R u113 Z2632 113),Z6140,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3378,(R (R Z6939 u40 40) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,Z7163,(R u65 Z127 65)⟩,⟨Z1037,(R Z4747 u72 72),Z1037,Z1037⟩,⟨Z2121,Z5621,Z2121,Z2121⟩,⟨(R u113 Z2955 113),Z6547,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3811,(R (R (R Z7355 u40 40) u83 83) u104 104),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1393 u83 83),(R (R Z4968 u26 26) u96 96),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2326,Z5785,Z2326,Z2326⟩,⟨(R u63 Z3127 63),(R Z6721 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z562,(R Z4034 u72 72),(R (R Z7616 u40 40) u104 104),Z562⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5135 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2503,(R Z5970 u68 68),Z2503,Z2503⟩,⟨(R u127 Z3254 127),(R Z6855 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z715,Z4482,(R Z7788 u116 116),Z715⟩,⟨Z1893,(R (R (R Z5488 u42 42) u87 87) u106 106),Z1893,Z1893⟩,⟨(R u49 Z2706 49),(R Z6182 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3446,Z6997,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3684,(R Z7198 u82 82),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4828 u72 72),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2219,(R (R Z5689 u42 42) u106 106),Z2219,Z2219⟩,⟨Z3004,(R (R Z6603 u40 40) u104 104),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z437 65),Z3848,(R Z7397 u83 83),(R u65 Z437 65)⟩,⟨Z1470,(R (R (R Z5005 u42 42) u96 96) u106 106),Z1470,Z1470⟩,⟨Z2357,(R Z5811 u120 120),Z2357,Z2357⟩,⟨Z3177,(R Z6744 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u92 Z610 92),(R Z4135 u26 26),(R (R Z7712 u40 40) u104 104),(R u92 Z610 92)⟩,⟨(R Z1762 u106 106),Z5159,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2528 113),(R Z6024 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),(R Z6874 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4530 u96 96),(R (R Z7818 u40 40) u104 104),(R u15 Z741 15)⟩,⟨Z1929,(R (R Z5532 u26 26) u96 96),Z1929,Z1929⟩,⟨Z2761,(R Z6216 u82 82),Z2761,Z2761⟩,⟨Z3495,Z7027,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,Z7032,(R u1 Z5 1)⟩,⟨(R u79 Z746 79),(R Z4546 u96 96),(R (R Z7823 u40 40) u104 104),(R u79 Z746 79)⟩,⟨Z1934,(R (R Z5538 u26 26) u96 96),Z1934,Z1934⟩,⟨(R Z2776 u22 22),(R Z6244 u83 83),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u1 Z213 1),Z3701,(R Z7223 u82 82),(R u1 Z213 1)⟩,⟨Z1148,(R (R Z4850 u72 72) u96 96),Z1148,Z1148⟩,⟨Z2230,(R Z5706 u120 120),Z2230,Z2230⟩,⟨(R Z3015 u106 106),Z6616,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z449 65),Z3861,Z7439,(R u65 Z449 65)⟩,⟨Z1493,(R Z5011 u96 96),Z1493,Z1493⟩,⟨Z2368,(R (R Z5818 u42 42) u106 106),Z2368,Z2368⟩,⟨Z3188,(R (R Z6754 u68 68) u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z621 15),Z4158,(R (R Z7717 u40 40) u104 104),(R u15 Z621 15)⟩,⟨Z1787,Z5166,Z1787,Z1787⟩,⟨(R u113 Z2535 113),Z6042,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3293 127),(R Z6879 u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,Z7072,(R u65 Z29 65)⟩,⟨(R u15 Z764 15),(R (R Z4653 u42 42) u106 106),(R Z7846 u116 116),(R u15 Z764 15)⟩,⟨Z1970,(R (R Z5563 u26 26) u120 120),Z1970,Z1970⟩,⟨(R u63 Z2821 63),(R (R Z6323 u40 40) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z258,Z3739,(R (R Z7262 u82 82) u116 116),Z258⟩,⟨Z1273,(R (R (R Z4885 u42 42) u72 72) u106 106),Z1273,Z1273⟩,⟨Z2261,(R (R (R Z5732 u42 42) u96 96) u106 106),Z2261,Z2261⟩,⟨(R u127 Z3057 127),(R (R Z6640 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z497,Z3884,Z7475,Z497⟩,⟨Z1532,(R (R (R Z5039 u42 42) u106 106) u120 120),Z1532,Z1532⟩,⟨(R Z2395 u106 106),(R (R Z5846 u42 42) u106 106),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3215,(R (R Z6790 u68 68) u116 116),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z660 79),(R Z4374 u26 26),Z7746,(R u79 Z660 79)⟩,⟨Z1815,(R Z5191 u120 120),Z1815,Z1815⟩,⟨(R u113 Z2573 113),Z6096,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3351,(R Z6909 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,(R (R Z7138 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4716,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R Z2025 u104 104),(R (R Z5591 u42 42) u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2920 49),Z6503,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3767,(R Z7289 u82 82),(R u15 Z302 15)⟩,⟨Z1333,(R (R Z4914 u42 42) u106 106),Z1333,Z1333⟩,⟨(R Z2291 u106 106),(R Z5758 u120 120),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3100,Z6681,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z530 15),(R Z4000 u72 72),Z7597,(R u15 Z530 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5107 u26 26),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2475 u40 40),Z5915,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3235 63),(R Z6839 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z703,(R Z4426 u96 96),(R Z7767 u116 116),Z703⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R Z5460 u87 87) u96 96),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2655,Z6148,Z2655,Z2655⟩,⟨Z3397,Z6967,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z150,Z3658,(R Z7170 u116 116),Z150⟩,⟨(R u86 Z1057 86),(R Z4767 u72 72),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2133 u106 106),Z5652,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2966,Z6562,Z2966,Z2966⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3820,(R (R (R Z7370 u40 40) u83 83) u104 104),(R (R Z378 u24 24) u40 40)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R Z4976 u26 26) u120 120),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2340,Z5792,Z2340,Z2340⟩,⟨(R u63 Z3140 63),(R Z6727 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z580,(R Z4046 u72 72),(R Z7630 u116 116),Z580⟩,⟨(R Z1734 u42 42),(R (R Z5145 u96 96) u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2511 49),(R (R (R Z6002 u40 40) u68 68) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),(R Z6861 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z720,(R Z4502 u120 120),(R (R Z7799 u40 40) u104 104),Z720⟩,⟨Z1900,(R (R (R Z5493 u42 42) u87 87) u106 106),Z1900,Z1900⟩,⟨(R u113 Z2732 113),(R Z6196 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3456,Z7007,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3524,Z7036,(R u1 Z12 1)⟩,⟨(R u79 Z750 79),(R (R Z4596 u42 42) u106 106),(R (R (R Z7827 u40 40) u104 104) u116 116),(R u79 Z750 79)⟩,⟨Z1944,(R Z5543 u26 26),Z1944,Z1944⟩,⟨(R u86 Z2788 86),(R (R (R Z6266 u40 40) u83 83) u104 104),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z226 65),Z3716,(R Z7243 u82 82),(R u65 Z226 65)⟩,⟨Z1247,(R (R Z4857 u72 72) u96 96),Z1247,Z1247⟩,⟨Z2238,(R Z5713 u96 96),Z2238,Z2238⟩,⟨(R u63 Z3019 63),Z6626,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z459,Z3866,(R (R Z7454 u40 40) u104 104),Z459⟩,⟨Z1497,Z5016,Z1497,Z1497⟩,⟨(R Z2373 u42 42),(R (R Z5822 u42 42) u106 106),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3194,(R (R (R Z6761 u68 68) u82 82) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z632 15),(R Z4178 u120 120),Z7725,(R u15 Z632 15)⟩,⟨Z1796,(R (R Z5172 u42 42) u106 106),Z1796,Z1796⟩,⟨Z2541,Z6066,Z2541,Z2541⟩,⟨Z3318,(R Z6884 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3591,(R (R Z7100 u40 40) u104 104),Z35⟩,⟨(R u15 Z768 15),(R (R Z4660 u42 42) u106 106),(R Z7850 u116 116),(R u15 Z768 15)⟩,⟨(R Z1974 u104 104),(R (R (R Z5568 u26 26) u42 42) u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2846 127),Z6411,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z271 u22 22),Z3746,(R Z7270 u82 82),(R Z271 u22 22)⟩,⟨Z1285,(R Z4894 u72 72),Z1285,Z1285⟩,⟨(R Z2265 u42 42),(R (R (R Z5736 u42 42) u96 96) u106 106),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3068,(R (R Z6645 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R Z507 u106 106),(R Z3931 u96 96),Z7481,(R Z507 u106 106)⟩,⟨Z1536,(R Z5055 u120 120),Z1536,Z1536⟩,⟨(R Z2399 u106 106),(R (R (R Z5850 u42 42) u106 106) u120 120),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3220,(R Z6810 u68 68),Z3220,Z3220⟩⟩,⟨⟨Z677,(R Z4386 u26 26),(R (R (R Z7751 u40 40) u104 104) u116 116),Z677⟩,⟨Z1821,(R (R Z5421 u26 26) u87 87),Z1821,Z1821⟩,⟨(R u49 Z2595 49),(R Z6108 u83 83),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3357,(R (R Z6914 u82 82) u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,(R (R Z7152 u40 40) u104 104),(R u1 Z89 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4730,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2083,(R Z5603 u96 96),Z2083,Z2083⟩,⟨(R u49 Z2932 49),(R Z6522 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3774,(R Z7299 u83 83),(R u15 Z314 15)⟩,⟨Z1356,Z4919,Z1356,Z1356⟩,⟨Z2295,(R (R Z5770 u42 42) u106 106),Z2295,Z2295⟩,⟨(R u92 Z3110 92),(R Z6702 u116 116),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4014 u72 72),(R (R Z7605 u40 40) u104 104),(R u79 Z544 79)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5111 u26 26),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R Z2479 u40 40),Z5939,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3247 63),(R Z6847 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z707,Z4446,(R (R Z7777 u40 40) u104 104),Z707⟩,⟨Z1871,(R Z5464 u87 87),Z1871,Z1871⟩,⟨(R Z2670 u20 20),Z6162,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3417,(R (R Z6985 u40 40) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3668,(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),(R Z164 u20 20)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z4816 u26 26) u72 72),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2191,(R (R Z5660 u96 96) u120 120),Z2191,Z2191⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z6574 u40 40) u104 104),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z411 1),Z3829,(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),(R u1 Z411 1)⟩,⟨(R (R u92 Z1443 92) u96 96),(R Z4991 u96 96),(R (R u92 Z1443 92) u96 96),(R (R u92 Z1443 92) u96 96)⟩,⟨Z2345,(R (R Z5798 u42 42) u106 106),Z2345,Z2345⟩,⟨(R u127 Z3154 127),(R (R Z6731 u68 68) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z591 u28 28),(R Z4078 u96 96),Z7693,(R Z591 u28 28)⟩,⟨Z1750,(R (R Z5150 u42 42) u106 106),Z1750,Z1750⟩,⟨(R u49 Z2517 49),(R Z6013 u68 68),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3264,(R (R (R Z6865 u40 40) u68 68) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z727 15),(R Z4517 u96 96),Z7808,(R u15 Z727 15)⟩,⟨Z1911,(R (R (R Z5514 u26 26) u42 42) u106 106),Z1911,Z1911⟩,⟨(R u113 Z2743 113),(R (R (R Z6205 u40 40) u82 82) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3464,Z7014,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3542,(R Z7048 u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z754 79),Z4618,(R (R (R Z7831 u40 40) u104 104) u116 116),(R u79 Z754 79)⟩,⟨Z1956,(R (R Z5548 u26 26) u120 120),Z1956,Z1956⟩,⟨(R u86 Z2798 86),(R Z6292 u83 83),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u65 Z237 65),Z3725,(R Z7249 u82 82),(R u65 Z237 65)⟩,⟨(R Z1256 u26 26),(R Z4866 u72 72),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2247,(R Z5721 u96 96),Z2247,Z2247⟩,⟨(R u63 Z3030 63),(R (R Z6631 u40 40) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z3875,Z7467,(R (R Z482 u26 26) u42 42)⟩,⟨Z1504,Z5024,Z1504,Z1504⟩,⟨Z2378,(R (R Z5838 u42 42) u106 106),Z2378,Z2378⟩,⟨Z3200,(R (R Z6774 u68 68) u83 83),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z645 79),(R Z4320 u87 87),(R Z7731 u116 116),(R u79 Z645 79)⟩,⟨Z1800,(R (R Z5176 u42 42) u106 106),Z1800,Z1800⟩,⟨(R u49 Z2545 49),(R (R Z6075 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3323,(R (R Z6894 u40 40) u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3598,(R (R Z7121 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z4672 u42 42) u106 106),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1993,(R (R Z5574 u26 26) u120 120),Z1993,Z1993⟩,⟨Z2870,(R (R Z6422 u40 40) u104 104),Z2870,Z2870⟩⟩,⟨⟨Z282,Z3758,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z282⟩,⟨(R u92 Z1317 92),(R Z4900 u72 72),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2275,(R Z5746 u96 96),Z2275,Z2275⟩,⟨Z3079,(R (R Z6650 u40 40) u104 104),Z3079,Z3079⟩⟩,⟨⟨(R Z511 u106 106),Z3954,Z7485,(R Z511 u106 106)⟩,⟨(R u86 Z1546 86),(R Z5094 u87 87),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5865,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3224,(R Z6816 u68 68),Z3224,Z3224⟩⟩,⟨⟨Z683,(R (R (R Z4395 u26 26) u42 42) u106 106),Z7755,Z683⟩,⟨Z1828,(R (R Z5427 u26 26) u87 87),Z1828,Z1828⟩,⟨(R u49 Z2608 49),Z6128,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3373,(R Z6928 u83 83),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,(R (R Z7156 u40 40) u104 104),(R u1 Z101 1)⟩,⟨(R Z940 u20 20),(R Z4742 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2107 u42 42),(R (R Z5610 u42 42) u106 106),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2947 113),(R (R Z6542 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3799,(R Z7344 u83 83),(R u15 Z320 15)⟩,⟨(R u92 Z1370 92),(R (R (R Z4959 u42 42) u87 87) u106 106),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2313,Z5779,Z2313,Z2313⟩,⟨Z3124,(R (R Z6714 u68 68) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z555 79),(R Z4028 u72 72),(R (R Z7613 u40 40) u104 104),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5128,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2499,(R (R Z5962 u68 68) u82 82),Z2499,Z2499⟩,⟨(R u127 Z3251 127),(R Z6852 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z712,(R Z4470 u96 96),(R (R Z7781 u40 40) u104 104),Z712⟩,⟨Z1885,(R (R (R Z5474 u42 42) u87 87) u106 106),Z1885,Z1885⟩,⟨Z2700,(R Z6174 u82 82),Z2700,Z2700⟩,⟨Z3434,Z6993,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3675,(R Z7194 u82 82),(R u1 Z195 1)⟩,⟨(R u86 Z1112 86),(R (R Z4822 u26 26) u72 72),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2214,Z5671,Z2214,Z2214⟩,⟨Z2992,Z6598,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z424 1),Z3842,(R Z7390 u83 83),(R u1 Z424 1)⟩,⟨Z1456,(R Z5002 u96 96),Z1456,Z1456⟩,⟨Z2351,Z5803,Z2351,Z2351⟩,⟨(R u127 Z3165 127),(R Z6738 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u92 Z603 92),Z4118,(R (R Z7698 u40 40) u104 104),(R u92 Z603 92)⟩,⟨(R Z1759 u106 106),Z5155,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2525 113),(R (R Z6018 u68 68) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),(R Z6869 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4522 u96 96),Z7813,(R u15 Z735 15)⟩,⟨Z1922,(R Z5528 u26 26),Z1922,Z1922⟩,⟨Z2753,(R Z6210 u82 82),Z2753,Z2753⟩,⟨Z3489,(R (R (R Z7019 u40 40) u104 104) u116 116),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3560,(R Z7055 u83 83),(R u65 Z24 65)⟩,⟨(R u15 Z760 15),Z4636,(R Z7841 u116 116),(R u15 Z760 15)⟩,⟨Z1960,(R Z5555 u26 26),Z1960,Z1960⟩,⟨(R u63 Z2808 63),Z6311,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z247,Z3732,(R Z7255 u82 82),Z247⟩,⟨Z1262,(R Z4872 u72 72),Z1262,Z1262⟩,⟨Z2251,(R (R (R Z5725 u42 42) u96 96) u106 106),Z2251,Z2251⟩,⟨(R u127 Z3049 127),(R (R Z6636 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z486,Z3880,(R (R (R Z7471 u40 40) u104 104) u116 116),Z486⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5033 u120 120),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2388,(R (R Z5842 u42 42) u106 106),Z2388,Z2388⟩,⟨Z3210,(R Z6785 u68 68),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z656 79),(R Z4348 u87 87),(R (R Z7741 u40 40) u104 104),(R u79 Z656 79)⟩,⟨Z1811,Z5183,Z1811,Z1811⟩,⟨(R u49 Z2549 49),Z6082,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,(R (R Z6901 u82 82) u83 83),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R (R Z7130 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4698 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2016,(R (R Z5581 u26 26) u120 120),Z2016,Z2016⟩,⟨(R (R Z2885 u24 24) u40 40),Z6442,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z292 86),Z3762,(R Z7279 u82 82),(R u86 Z292 86)⟩,⟨Z1324,Z4909,Z1324,Z1324⟩,⟨Z2286,(R (R Z5751 u96 96) u120 120),Z2286,Z2286⟩,⟨(R Z3094 u28 28),Z6658,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u15 Z518 15),(R Z3978 u72 72),(R (R Z7581 u40 40) u104 104),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5103 u26 26),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5879,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3228,(R Z6834 u68 68),Z3228,Z3228⟩⟩,⟨⟨Z691,(R Z4407 u26 26),Z7761,Z691⟩,⟨Z1838,(R Z5439 u87 87),Z1838,Z1838⟩,⟨(R u113 Z2634 113),(R (R Z6142 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3380,Z6941,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3645,(R Z7164 u116 116),(R u65 Z129 65)⟩,⟨Z1038,(R (R Z4754 u26 26) u72 72),Z1038,Z1038⟩,⟨Z2122,Z5624,Z2122,Z2122⟩,⟨(R u113 Z2956 113),Z6548,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z354,Z3813,(R Z7360 u83 83),Z354⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z4969 u26 26),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2327,(R Z5787 u120 120),Z2327,Z2327⟩,⟨(R u63 Z3128 63),(R Z6722 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z565,(R (R Z4038 u72 72) u120 120),(R (R Z7617 u40 40) u104 104),Z565⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5136,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2504 u104 104),(R Z5972 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3255 127),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z716,(R (R Z4488 u42 42) u106 106),Z7790,Z716⟩,⟨Z1894,(R (R (R Z5489 u42 42) u87 87) u106 106),Z1894,Z1894⟩,⟨(R u49 Z2707 49),(R Z6183 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3451,(R Z6998 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3686,(R Z7201 u82 82),(R u1 Z206 1)⟩,⟨(R u86 Z1122 86),(R Z4834 u72 72),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2223,(R (R (R Z5690 u42 42) u106 106) u120 120),Z2223,Z2223⟩,⟨Z3009,(R (R Z6604 u40 40) u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z440 65),Z3849,(R (R Z7416 u40 40) u104 104),(R u65 Z440 65)⟩,⟨Z1471,(R Z5007 u96 96),Z1471,Z1471⟩,⟨Z2358,Z5813,Z2358,Z2358⟩,⟨Z3182,(R (R Z6745 u68 68) u116 116),Z3182,Z3182⟩⟩,⟨⟨(R Z613 u68 68),Z4138,(R (R Z7713 u40 40) u104 104),(R Z613 u68 68)⟩,⟨(R Z1763 u106 106),Z5160,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2529 113),(R Z6026 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3272 63),(R (R Z6875 u68 68) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4534 u96 96),(R (R Z7819 u40 40) u104 104),(R u79 Z742 79)⟩,⟨Z1930,(R (R Z5533 u26 26) u96 96),Z1930,Z1930⟩,⟨Z2764,(R (R Z6222 u82 82) u116 116),Z2764,Z2764⟩,⟨Z3496,(R Z7028 u116 116),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3506,Z7033,(R u1 Z7 1)⟩,⟨(R u79 Z747 79),(R Z4550 u96 96),(R (R (R Z7824 u40 40) u104 104) u116 116),(R u79 Z747 79)⟩,⟨Z1941,(R (R (R Z5539 u26 26) u96 96) u120 120),Z1941,Z1941⟩,⟨(R Z2777 u22 22),(R Z6256 u83 83),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z218,Z3703,(R Z7238 u82 82),Z218⟩,⟨(R Z1153 u24 24),(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2235,Z5707,Z2235,Z2235⟩,⟨(R Z3016 u106 106),(R Z6618 u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z450 65),Z3862,Z7440,(R u65 Z450 65)⟩,⟨Z1494,Z5012,Z1494,Z1494⟩,⟨(R Z2369 u42 42),(R (R Z5819 u42 42) u106 106),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3189,(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4164 u42 42) u106 106),(R Z7720 u116 116),(R u15 Z622 15)⟩,⟨Z1788,Z5167,Z1788,Z1788⟩,⟨(R u113 Z2537 113),Z6050,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3296 127),(R Z6880 u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3577,(R (R Z7075 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R u15 Z765 15),(R (R Z4654 u42 42) u106 106),(R Z7847 u116 116),(R u15 Z765 15)⟩,⟨(R Z1971 u104 104),(R Z5565 u26 26),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2824 63),(R (R Z6324 u40 40) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z262,Z3741,(R Z7263 u82 82),Z262⟩,⟨Z1280,(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),Z1280,Z1280⟩,⟨Z2262,(R (R (R Z5733 u42 42) u96 96) u106 106),Z2262,Z2262⟩,⟨(R u127 Z3061 127),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z499,Z3885,(R Z7476 u116 116),Z499⟩,⟨Z1533,(R (R Z5040 u42 42) u106 106),Z1533,Z1533⟩,⟨(R Z2396 u106 106),(R (R (R Z5847 u42 42) u106 106) u120 120),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3216,(R Z6791 u68 68),Z3216,Z3216⟩⟩,⟨⟨Z669,(R Z4375 u26 26),(R (R Z7748 u40 40) u104 104),Z669⟩,⟨Z1817,Z5192,Z1817,Z1817⟩,⟨(R u113 Z2575 113),Z6098,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3352,(R (R (R Z6910 u40 40) u82 82) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,(R (R Z7145 u40 40) u104 104),(R u65 Z70 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4718,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R Z2027 u104 104),(R Z5598 u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2921 49),(R (R Z6505 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3769,(R (R Z7290 u82 82) u116 116),(R u15 Z305 15)⟩,⟨(R Z1339 u82 82),Z4915,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R Z2292 u106 106),Z5759,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u92 Z3101 92),Z6688,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4002 u72 72),(R (R Z7598 u40 40) u104 104),(R u15 Z531 15)⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R (R Z5108 u26 26) u42 42) u106 106),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R Z2476 u40 40),(R (R Z5926 u40 40) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3238 63),(R (R (R Z6841 u40 40) u68 68) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z704,Z4434,Z7768,Z704⟩,⟨(R (R Z1868 u68 68) u116 116),(R (R (R Z5461 u87 87) u96 96) u120 120),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨Z2658,Z6154,Z2658,Z2658⟩,⟨Z3399,(R Z6968 u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z152,Z3661,Z7172,Z152⟩,⟨(R u86 Z1058 86),(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2134 u106 106),(R Z5653 u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2976,Z6564,Z2976,Z2976⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3823,(R (R (R Z7377 u40 40) u83 83) u104 104),(R (R Z379 u24 24) u40 40)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z4978 u26 26),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2342,Z5795,Z2342,Z2342⟩,⟨(R u127 Z3151 127),(R (R Z6728 u68 68) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z588 u28 28),(R Z4068 u26 26),(R (R Z7690 u40 40) u104 104),(R Z588 u28 28)⟩,⟨Z1735,(R Z5146 u96 96),Z1735,Z1735⟩,⟨(R u49 Z2514 49),(R (R (R Z6003 u40 40) u68 68) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),(R Z6862 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z721,(R Z4504 u120 120),(R (R (R Z7800 u40 40) u104 104) u116 116),Z721⟩,⟨Z1901,(R Z5504 u87 87),Z1901,Z1901⟩,⟨(R u113 Z2733 113),(R Z6202 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3458,(R (R Z7009 u40 40) u104 104),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3525,(R Z7042 u82 82),(R u1 Z14 1)⟩,⟨(R u79 Z751 79),Z4598,(R (R Z7828 u40 40) u104 104),(R u79 Z751 79)⟩,⟨(R Z1945 u40 40),(R (R (R Z5544 u26 26) u42 42) u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u86 Z2789 86),(R (R (R Z6268 u40 40) u83 83) u104 104),(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u65 Z227 65),Z3719,(R Z7244 u82 82),(R u65 Z227 65)⟩,⟨Z1248,(R (R Z4858 u72 72) u96 96),Z1248,Z1248⟩,⟨Z2240,(R Z5715 u96 96),Z2240,Z2240⟩,⟨(R u63 Z3023 63),Z6628,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z460,Z3868,(R (R Z7461 u40 40) u104 104),Z460⟩,⟨Z1499,Z5020,Z1499,Z1499⟩,⟨(R Z2374 u42 42),Z5828,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3195,(R (R Z6762 u68 68) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z633 15),(R Z4180 u120 120),(R Z7727 u116 116),(R u15 Z633 15)⟩,⟨Z1797,(R (R Z5173 u42 42) u106 106),Z1797,Z1797⟩,⟨(R u49 Z2542 49),Z6070,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3319,(R Z6885 u83 83),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,Z7102,(R u1 Z36 1)⟩,⟨(R u79 Z785 79),(R (R (R Z4662 u42 42) u106 106) u120 120),(R Z7852 u116 116),(R u79 Z785 79)⟩,⟨Z1975,(R (R (R (R Z5569 u26 26) u42 42) u106 106) u120 120),Z1975,Z1975⟩,⟨(R u127 Z2849 127),Z6412,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z272 u22 22),Z3747,(R (R (R Z7272 u40 40) u82 82) u104 104),(R Z272 u22 22)⟩,⟨Z1286,(R Z4897 u72 72),Z1286,Z1286⟩,⟨(R Z2268 u42 42),(R (R (R Z5737 u42 42) u96 96) u106 106),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3071,(R (R Z6646 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R Z508 u106 106),Z3939,Z7482,(R Z508 u106 106)⟩,⟨(R u86 Z1543 86),Z5056,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R Z2400 u106 106),(R (R (R Z5851 u42 42) u106 106) u120 120),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3221,(R (R (R Z6811 u40 40) u68 68) u104 104),Z3221,Z3221⟩⟩,⟨⟨Z680,(R Z4390 u26 26),(R (R Z7752 u40 40) u104 104),Z680⟩,⟨Z1822,(R (R Z5422 u26 26) u87 87),Z1822,Z1822⟩,⟨(R u49 Z2596 49),Z6110,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3359,(R Z6915 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3633,(R (R Z7153 u40 40) u104 104),(R u1 Z90 1)⟩,⟨Z934,(R Z4733 u72 72),Z934,Z934⟩,⟨Z2099,(R Z5604 u96 96),Z2099,Z2099⟩,⟨(R u113 Z2940 113),Z6539,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3793,(R (R (R Z7325 u40 40) u83 83) u104 104),(R u15 Z315 15)⟩,⟨Z1361,Z4920,Z1361,Z1361⟩,⟨Z2300,(R (R (R Z5771 u42 42) u106 106) u120 120),Z2300,Z2300⟩,⟨(R u92 Z3113 92),(R Z6706 u116 116),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4018 u72 72),Z7607,(R u79 Z545 79)⟩,⟨Z1659,(R (R Z5112 u26 26) u120 120),Z1659,Z1659⟩,⟨Z2492,(R Z5943 u116 116),Z2492,Z2492⟩,⟨(R u127 Z3248 127),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z708,Z4452,(R (R Z7778 u40 40) u104 104),Z708⟩,⟨Z1873,(R (R (R Z5466 u42 42) u87 87) u106 106),Z1873,Z1873⟩,⟨(R Z2671 u20 20),Z6164,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3418,Z6987,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3670,(R (R Z7183 u82 82) u83 83),(R Z165 u20 20)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4817 u26 26) u72 72),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2197,(R Z5661 u96 96),Z2197,Z2197⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R Z6575 u40 40) u104 104),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z414 1),Z3830,(R (R (R Z7381 u40 40) u83 83) u104 104),(R u1 Z414 1)⟩,⟨Z1447,(R (R Z4995 u42 42) u106 106),Z1447,Z1447⟩,⟨Z2347,(R (R (R Z5799 u42 42) u106 106) u120 120),Z2347,Z2347⟩,⟨(R u127 Z3162 127),(R Z6733 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u92 Z594 92),Z4092,(R Z7694 u116 116),(R u92 Z594 92)⟩,⟨Z1751,Z5151,Z1751,Z1751⟩,⟨(R u49 Z2518 49),(R Z6014 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4518 u96 96),(R Z7809 u116 116),(R u15 Z728 15)⟩,⟨Z1918,(R (R Z5521 u26 26) u96 96),Z1918,Z1918⟩,⟨(R u113 Z2744 113),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3465,(R (R Z7016 u40 40) u104 104),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3543,(R Z7049 u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z757 79),(R (R Z4624 u42 42) u106 106),(R (R Z7832 u40 40) u104 104),(R u79 Z757 79)⟩,⟨Z1957,(R Z5550 u26 26),Z1957,Z1957⟩,⟨(R u86 Z2799 86),Z6298,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u65 Z238 65),Z3726,(R (R (R Z7250 u40 40) u82 82) u104 104),(R u65 Z238 65)⟩,⟨(R Z1257 u26 26),(R Z4867 u72 72),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2248,(R (R Z5722 u96 96) u120 120),Z2248,Z2248⟩,⟨(R u63 Z3031 63),(R (R Z6632 u40 40) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z3876,(R (R Z7468 u40 40) u104 104),(R (R Z483 u26 26) u42 42)⟩,⟨Z1510,Z5025,Z1510,Z1510⟩,⟨Z2382,(R (R Z5839 u42 42) u106 106),Z2382,Z2382⟩,⟨Z3201,(R (R Z6775 u68 68) u83 83),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z646 79),(R Z4324 u87 87),Z7732,(R u79 Z646 79)⟩,⟨Z1801,(R (R Z5177 u42 42) u106 106),Z1801,Z1801⟩,⟨(R u49 Z2546 49),(R (R Z6076 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,Z6896,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3601,Z7123,(R u1 Z40 1)⟩,⟨Z811,Z4676,Z811,Z811⟩,⟨(R Z2001 u40 40),(R Z5576 u26 26),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6423 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z283 86),Z3759,(R (R (R Z7276 u40 40) u82 82) u104 104),(R u86 Z283 86)⟩,⟨(R u92 Z1318 92),(R (R Z4902 u72 72) u120 120),(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨Z2276,(R (R Z5747 u96 96) u120 120),Z2276,Z2276⟩,⟨Z3082,(R (R Z6651 u40 40) u104 104),Z3082,Z3082⟩⟩,⟨⟨Z512,Z3959,(R Z7486 u116 116),Z512⟩,⟨(R Z1549 u96 96),(R (R (R Z5095 u42 42) u87 87) u106 106),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5869 u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3225,(R Z6829 u68 68),Z3225,Z3225⟩⟩,⟨⟨Z688,(R (R (R Z4396 u26 26) u42 42) u106 106),Z7757,Z688⟩,⟨Z1832,(R (R (R Z5428 u26 26) u87 87) u120 120),Z1832,Z1832⟩,⟨(R u49 Z2609 49),Z6130,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3375,(R Z6930 u83 83),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3641,(R (R Z7157 u40 40) u104 104),(R u1 Z102 1)⟩,⟨(R Z941 u20 20),(R Z4743 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2108 u42 42),Z5611,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2952 113),(R (R Z6543 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3800,(R (R (R Z7346 u40 40) u83 83) u104 104),(R u79 Z341 79)⟩,⟨(R u92 Z1371 92),(R Z4962 u87 87),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2318,(R Z5783 u120 120),Z2318,Z2318⟩,⟨(R u63 Z3125 63),(R Z6718 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4030 u72 72),(R (R Z7614 u40 40) u104 104),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5131 u42 42) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2501 u104 104),(R (R Z5964 u68 68) u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3252 127),(R (R Z6853 u68 68) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z713,Z4476,Z7782,Z713⟩,⟨Z1886,(R Z5477 u87 87),Z1886,Z1886⟩,⟨(R u49 Z2701 49),(R Z6175 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3437,(R (R Z6994 u40 40) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3680,(R (R (R Z7195 u40 40) u82 82) u104 104),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R (R Z4823 u26 26) u72 72) u120 120),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2217,(R (R Z5673 u42 42) u106 106),Z2217,Z2217⟩,⟨Z2998,Z6600,Z2998,Z2998⟩⟩,⟨⟨(R u1 Z426 1),Z3843,(R (R Z7392 u83 83) u116 116),(R u1 Z426 1)⟩,⟨Z1464,(R Z5003 u96 96),Z1464,Z1464⟩,⟨Z2352,Z5807,Z2352,Z2352⟩,⟨(R u127 Z3166 127),(R Z6740 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z604,(R Z4133 u26 26),(R (R Z7705 u40 40) u104 104),Z604⟩,⟨(R Z1760 u106 106),Z5156,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2526 113),(R (R Z6019 u68 68) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),(R Z6870 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4526 u42 42) u96 96) u106 106),(R Z7815 u116 116),(R u15 Z737 15)⟩,⟨Z1923,(R (R Z5529 u26 26) u120 120),Z1923,Z1923⟩,⟨Z2755,(R Z6211 u82 82),Z2755,Z2755⟩,⟨Z3491,(R (R Z7020 u40 40) u104 104),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3561,(R (R (R Z7061 u40 40) u83 83) u104 104),(R u65 Z25 65)⟩,⟨(R u15 Z761 15),(R Z4638 u120 120),(R Z7843 u116 116),(R u15 Z761 15)⟩,⟨Z1967,(R (R Z5556 u26 26) u120 120),Z1967,Z1967⟩,⟨(R u63 Z2811 63),Z6312,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z249,Z3733,(R Z7257 u82 82),Z249⟩,⟨Z1267,(R Z4875 u72 72),Z1267,Z1267⟩,⟨Z2252,(R Z5728 u96 96),Z2252,Z2252⟩,⟨(R u127 Z3050 127),(R (R Z6637 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z488,Z3881,(R (R Z7472 u40 40) u104 104),Z488⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5036 u42 42) u106 106),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2389,(R (R Z5843 u42 42) u106 106),Z2389,Z2389⟩,⟨Z3211,(R (R (R Z6786 u40 40) u68 68) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z657 79),(R Z4352 u87 87),Z7742,(R u79 Z657 79)⟩,⟨Z1812,Z5186,Z1812,Z1812⟩,⟨(R u49 Z2550 49),Z6086,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3328,(R Z6906 u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,Z7133,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4700 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2019,(R Z5583 u26 26),Z2019,Z2019⟩,⟨Z2912,Z6448,Z2912,Z2912⟩⟩,⟨⟨(R u86 Z293 86),Z3763,(R Z7283 u82 82),(R u86 Z293 86)⟩,⟨(R u92 Z1326 92),(R Z4910 u96 96),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2287,(R Z5752 u96 96),Z2287,Z2287⟩,⟨(R Z3095 u28 28),(R Z6662 u116 116),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z3994 u26 26) u72 72),Z7589,(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5104 u26 26) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5890 u83 83),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3229,(R Z6835 u68 68),Z3229,Z3229⟩⟩,⟨⟨Z694,(R Z4408 u26 26),(R Z7763 u116 116),Z694⟩,⟨(R Z1843 u40 40),(R (R (R Z5447 u42 42) u87 87) u106 106),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R (R Z2645 u83 83) u116 116),(R (R Z6143 u40 40) u104 104),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3392,Z6944,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3647,Z7165,(R (R Z139 u68 68) u83 83)⟩,⟨(R Z1045 u22 22),(R Z4756 u72 72),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2125,(R (R Z5632 u42 42) u106 106),Z2125,Z2125⟩,⟨(R u113 Z2958 113),Z6552,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z364,Z3814,(R Z7361 u83 83),Z364⟩,⟨(R u92 Z1423 92),(R (R (R Z4972 u26 26) u42 42) u106 106),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨Z2329,Z5788,Z2329,Z2329⟩,⟨(R u63 Z3136 63),(R Z6723 u68 68),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z567,(R (R Z4039 u72 72) u120 120),Z7623,Z567⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5138 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2505 u104 104),(R Z5986 u68 68),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3256 127),(R Z6858 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z717,Z4494,(R Z7795 u116 116),Z717⟩,⟨Z1896,(R (R (R Z5490 u42 42) u87 87) u106 106),Z1896,Z1896⟩,⟨(R u49 Z2719 49),(R Z6190 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3452,Z6999,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3688,(R Z7219 u82 82),(R u1 Z207 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z4838 u72 72) u96 96),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2224,(R (R Z5691 u42 42) u106 106),Z2224,Z2224⟩,⟨(R Z3012 u106 106),Z6606,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z441 65),Z3854,Z7434,(R u65 Z441 65)⟩,⟨Z1478,(R Z5008 u96 96),Z1478,Z1478⟩,⟨Z2362,(R Z5815 u120 120),Z2362,Z2362⟩,⟨Z3184,(R Z6746 u68 68),Z3184,Z3184⟩⟩,⟨⟨Z618,Z4142,(R (R Z7714 u40 40) u104 104),Z618⟩,⟨Z1765,Z5161,Z1765,Z1765⟩,⟨(R u113 Z2530 113),Z6030,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),(R Z6876 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4538 u96 96),(R (R (R Z7820 u40 40) u104 104) u116 116),(R u79 Z743 79)⟩,⟨Z1931,(R (R Z5534 u26 26) u96 96),Z1931,Z1931⟩,⟨Z2765,(R Z6226 u82 82),Z2765,Z2765⟩,⟨Z3498,Z7029,Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38827 ok38827)
