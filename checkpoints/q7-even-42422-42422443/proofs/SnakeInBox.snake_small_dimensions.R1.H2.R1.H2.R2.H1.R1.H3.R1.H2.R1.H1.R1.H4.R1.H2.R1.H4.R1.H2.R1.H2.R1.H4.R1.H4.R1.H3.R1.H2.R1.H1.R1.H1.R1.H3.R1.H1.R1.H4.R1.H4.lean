import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s26813 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116987276527599660) (lf 57349) (lf 57349)) (node (lf 33538661834789) (lf 7896071249239915102252) (lf 33538661834789) (lf 33538661834789)) (node (lf 104576584825608357357895706) (lf 882810542673657912) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410180968632) (lf 129753513033766) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 13892706443) (lf 900827140743299136) (lf 13892706443) (lf 13892706443)) (node (lf 138001260109979) (lf 963880277192015924) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852630117) (lf 13153894408) (lf 7852630117) (lf 7852630117)) (node (lf 3383707) (lf 13556711498) (lf 3383707) (lf 3383707))) (node (node (lf 999903581216882830) (lf 6346436645261274316816) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 118211393167559) (lf 1080969471202066496) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925227) (lf 103363488743436) (lf 1925227) (lf 1925227)) (node (lf 3359063) (lf 1098979471933505592) (lf 3359063) (lf 3359063))) (node (node (lf 129204361732267) (lf 92367298658344) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893181585) (lf 108864469516296) (lf 13893181585) (lf 13893181585)) (node (lf 7986896979) (lf 8707628904894762926116) (lf 7986896979) (lf 7986896979)) (node (lf 783715955024183312) (lf 8707854105766852788298) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 4630814725) (lf 1008901984982138926) (lf 4630814725) (lf 4630814725)) (node (lf 101717107957927) (lf 94566322176044) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605909) (lf 945864786217418822) (lf 68725718605909) (lf 68725718605909)) (node (lf 68726792364093) (lf 107763548586026) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1237015) (lf 107215269625920) (lf 1237015) (lf 1237015)) (node (lf 68723839311917) (lf 1117010363385823284) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892455) (lf 882806686598234120) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 6936804531906789441586) (lf 3326245) (lf 3326245))) (node (node (lf 88255274414891845003001860) (lf 837748701165731856) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259986953) (lf 981894675970031688) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 7453331359479384997900) (lf 1941613) (lf 1941613)) (node (lf 3162467) (lf 909830484728037436) (lf 3162467) (lf 3162467))) (node (node (lf 33538124849165) (lf 900812290088566824) (lf 33538124849165) (lf 33538124849165)) (node (lf 102158438020456222141603906) (lf 1062972117002059788) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867061) (lf 801730899531415588) (lf 68727597867061) (lf 68727597867061)) (lf 981891930814890000))) (node (node (node (lf 9740205152082650513412) (lf 131952334995508) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 35737953558569) (lf 837765196524503086) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843297) (lf 765688905285599240) (lf 1843297) (lf 1843297)) (node (lf 2056439) (lf 127555295051826) (lf 2056439) (lf 2056439))) (node (node (lf 1532059) (lf 1080977171206242382) (lf 1532059) (lf 1532059)) (node (lf 11806208975238779568160) (lf 7896107283534492270646) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1908841) (lf 1062958370958917640) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 9002920932959310135346) (lf 3391803) (lf 3391803))) (node (node (lf 127005875364007) (lf 9150548910053085855760) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053955576127045770) (lf 1117005965339295822) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1957999) (lf 8707754992490189996044) (lf 1957999) (lf 1957999)) (node (lf 3539313) (lf 9002902928456405270596) (lf 3539313) (lf 3539313))) (node (node (lf 1062944631225090188) (lf 1008898683830009896) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327672045637) (lf 14966636582) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986667575) (lf 7748515306650433257508) (lf 7986667575) (lf 7986667575)) (lf 837761900606865448))) (node (node (node (lf 1155085) (lf 1080971125167358006) (lf 1155085) (lf 1155085)) (node (lf 16711622825) (lf 1008906378532012084) (lf 16711622825) (lf 16711622825)) (node (lf 1925351) (lf 90165859352584) (lf 1925351) (lf 1925351)) (node (lf 8657969249) (lf 120958896275516) (lf 8657969249) (lf 8657969249))) (node (node (lf 270363) (lf 1117010368419266646) (lf 270363) (lf 270363)) (node (lf 1663171) (lf 1116994970223018042) (lf 1663171) (lf 1663171)) (node (lf 136905372803301) (lf 7453223273088327909388) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260743) (lf 9002857885863061717048) (lf 3260743) (lf 3260743))) (node (node (lf 57728185999369) (lf 8855211866882985787432) (lf 57728185999369) (lf 57728185999369)) (node (lf 1495254456089477132) (lf 981902374833176662) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 13577380161132323242088) (lf 8707908114877520871436) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3391869) (lf 8707854102468317904964) (lf 3391869) (lf 3391869))) (node (node (lf 1071961176664260750) (lf 1008900880973856812) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106603593) (lf 14966931530) (lf 48934106603593) (lf 48934106603593)) (node (lf 66527500640313) (lf 1098968476817227812) (lf 66527500640313) (lf 66527500640313)) (lf 107213926858796)))) (node (node (node (node (lf 77978150488493595035746308) (lf 95668450787374) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64325524332597) (lf 7600959372857044434988) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510733373595) (lf 1098983324787834936) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255135803) (lf 8560118003799113007142) (lf 8255135803) (lf 8255135803))) (node (node (lf 7600842263877932630150) (lf 107215269298240) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9224227824150620029082) (lf 109959484866612) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852564517) (lf 14764703752) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 134153975529546) (lf 3326217) (lf 3326217))) (node (node (lf 303139) (lf 774698304234946576) (lf 303139) (lf 303139)) (node (lf 118211393151111) (lf 8265105220901695832128) (lf 118211393151111) (lf 118211393151111)) (node (lf 8255266891) (lf 120955675049996) (lf 8255266891) (lf 8255266891)) (node (lf 3490135) (lf 9003056044246666379320) (lf 3490135) (lf 3490135))) (node (node (lf 6862972516324592599178) (lf 8264961092519480180776) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16175079625) (lf 120959097602056) (lf 16175079625) (lf 16175079625)) (node (lf 16846332147) (lf 107763145932836) (lf 16846332147) (lf 16846332147)) (node (lf 878301992559493136) (lf 1098993765584666706) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 4765048839) (lf 107214597963828) (lf 4765048839) (lf 4765048839)) (node (lf 135802102669479) (lf 963864886579478572) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389402717) (lf 990902981514461258) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672121417788) (lf 129753781469226) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1499287) (lf 963880282359513160) (lf 1499287) (lf 1499287)) (node (lf 12685107373) (lf 1117015860944044084) (lf 12685107373) (lf 12685107373)) (node (lf 7986798631) (lf 882808885621522440) (lf 7986798631) (lf 7986798631)) (node (lf 3359023) (lf 8560136024794692288562) (lf 3359023) (lf 3359023))) (node (node (lf 1026915284316102818) (lf 900799095949033488) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 57730333745161) (lf 109959484964936) (lf 57730333745161) (lf 57730333745161)) (node (lf 68727060930605) (lf 8707709956493916209164) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342691) (lf 8707809062073997606972) (lf 3342691) (lf 3342691))) (node (node (lf 103915460059301) (lf 9150485872852442087464) (lf 103915460059301) (lf 103915460059301)) (node (lf 133055269986498) (lf 860285396368900132) (lf 133055269986498) (lf 133055269986498)) (node (lf 112434676557187077582389332) (lf 6936804524210208047140) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 1080971122617221136))) (node (node (node (lf 5033271307) (lf 136347495456820) (lf 5033271307) (lf 5033271307)) (node (lf 66524816023605) (lf 900815588623450158) (lf 66524816023605) (lf 66524816023605)) (node (lf 12987084341976450695200) (lf 76971719622664) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023615) (lf 108863999754296) (lf 2023615) (lf 2023615))) (node (node (lf 14698373275) (lf 117660831105108) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 1116992771199762486) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66527500509225) (lf 990907372917112840) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408193) (lf 9002956961756329164850) (lf 3408193) (lf 3408193))) (node (node (lf 8486322021408760414342) (lf 1116971880747565072) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7315480645) (lf 1008923970718318676) (lf 7315480645) (lf 7315480645)) (node (lf 7449960527) (lf 8560199054298754662412) (lf 7449960527) (lf 7449960527)) (node (lf 3277175) (lf 8560199085085080240196) (lf 3277175) (lf 3277175))) (node (node (lf 1433647) (lf 783720896652492844) (lf 1433647) (lf 1433647)) (node (lf 65426915254343) (lf 909832139498405930) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130775) (lf 9002893903664964468772) (lf 16712130775) (lf 16712130775)) (lf 900827139132686376))) (node (node (node (lf 11610988683) (lf 864793393975787578) (lf 11610988683) (lf 11610988683)) (node (lf 67624059232283) (lf 900822184887795764) (lf 67624059232283) (lf 67624059232283)) (node (lf 1990891) (lf 11140382728) (lf 1990891) (lf 1990891)) (node (lf 17249018081) (lf 108864805060676) (lf 17249018081) (lf 17249018081))) (node (node (lf 221207) (lf 1080983768276009050) (lf 221207) (lf 221207)) (node (lf 6778691653) (lf 1008908579434659898) (lf 6778691653) (lf 6778691653)) (node (lf 136904835899561) (lf 8707601870102859120652) (lf 136904835899561) (lf 136904835899561)) (node (lf 3457357) (lf 882806687940509752) (lf 3457357) (lf 3457357))) (node (node (lf 128105521160357) (lf 783718699776720936) (lf 128105521160357) (lf 128105521160357)) (node (lf 12322848423038629232654) (lf 1117010363654537302) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1657395039200706664) (lf 6789149506826970382372) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3539325) (lf 990900775847395398) (lf 3539325) (lf 3539325))) (node (node (lf 32439284441139) (lf 7379517379178834346028) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526426882121) (lf 15570821224) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445145505848) (lf 8707908128071660404772) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 864785697394393132)))) (node (node (node (node (lf 1335435) (lf 878307492130979886) (lf 1335435) (lf 1335435)) (node (lf 1499191) (lf 8855337969871575646252) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 105015977639996) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 882796792335859750) (lf 16846250203) (lf 16846250203))) (node (node (lf 1224988445433233416) (lf 981891934036115520) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 35738222026805) (lf 117653516222516) (lf 35738222026805) (lf 35738222026805)) (node (lf 15638241477) (lf 891810587452260360) (lf 15638241477) (lf 15638241477)) (node (lf 3490065) (lf 15838576728) (lf 3490065) (lf 3490065))) (node (node (lf 1351843) (lf 864770297587728400) (lf 1351843) (lf 1351843)) (node (lf 8486466154191170060422) (lf 981890280205271104) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726091) (lf 7231952416195958210572) (lf 15906726091) (lf 15906726091)) (node (lf 3318163) (lf 7748515319844572790844) (lf 3318163) (lf 3318163))) (node (node (lf 8633913991695749628042) (lf 8264979106917989695528) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131956429406408) (lf 860280996711710732) (lf 131956429406408) (lf 131956429406408)) (node (lf 16577880243) (lf 127554355527716) (lf 16577880243) (lf 16577880243)) (node (lf 878307490117713936) (lf 1062970465587003480) (lf 878307490117713936) (lf 878307490117713936)))) (node (node (node (lf 13355901063) (lf 107215269134388) (lf 13355901063) (lf 13355901063)) (node (lf 9076653869361651925158) (lf 1008900882853265452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794719) (lf 1062964973599031378) (lf 794719) (lf 794719)) (node (lf 1007727) (lf 8707746001783609655338) (lf 1007727) (lf 1007727))) (node (node (lf 14429905047) (lf 1008916280780783688) (lf 14429905047) (lf 14429905047)) (node (lf 516155) (lf 136347764326452) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 1044938474622779400) (lf 15638257863) (lf 15638257863)) (node (lf 3522863) (lf 7453376416366379712562) (lf 3522863) (lf 3522863))) (node (node (lf 30239724216359) (lf 900799098633388048) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638012101) (lf 9150548940839411433544) (lf 15638012101) (lf 15638012101)) (node (lf 132507057873069) (lf 882782498684698636) (lf 132507057873069) (lf 132507057873069)) (node (lf 3342697) (lf 1062952873400926268) (lf 3342697) (lf 3342697))) (node (node (lf 130304812884139) (lf 981877083783987240) (lf 130304812884139) (lf 130304812884139)) (node (lf 48933972369477) (lf 909832139095752740) (lf 48933972369477) (lf 48933972369477)) (node (lf 136355885498596) (lf 9002839860469435924516) (lf 136355885498596) (lf 136355885498596)) (lf 107212048400400))) (node (node (node (lf 11476770955) (lf 878304194132918326) (lf 11476770955) (lf 11476770955)) (node (lf 12953526455) (lf 981880382318870574) (lf 12953526455) (lf 12953526455)) (node (lf 843877) (lf 765702099425329160) (lf 843877) (lf 843877)) (node (lf 2105473) (lf 127555697705016) (lf 2105473) (lf 2105473))) (node (node (lf 12684845197) (lf 131954482479188) (lf 12684845197) (lf 12684845197)) (node (lf 140750441922748) (lf 7379562422871689527354) (lf 140750441922748) (lf 140750441922748)) (node (lf 108807751488355205487591464) (lf 134148203937800) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3522881) (lf 8560280139982768406578) (lf 3522881) (lf 3522881))) (node (node (lf 22542605918217) (lf 6862963506918730334248) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315480589) (lf 1080983764853276756) (lf 7315480589) (lf 7315480589)) (node (lf 16175194319) (lf 8707809035685718540300) (lf 16175194319) (lf 16175194319)) (node (lf 3473785) (lf 8117513256112264724548) (lf 3473785) (lf 3473785))) (node (node (lf 11142328850567594852366) (lf 8264925065921484406828) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804116164807) (lf 12819300408) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 8117477209723059650596) (lf 16577781975) (lf 16577781975)) (lf 963877533915988008))) (node (node (node (lf 3154255887) (lf 963872585778118714) (lf 3154255887) (lf 3154255887)) (node (lf 94905178124558541550600218) (lf 900825483422728244) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990819) (lf 1062940778772611080) (lf 1990819) (lf 1990819)) (node (lf 17248821441) (lf 120959433146436) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269911) (lf 1080987066810892384) (lf 1269911) (lf 1269911)) (node (lf 125357748953282) (lf 7896107289032050409536) (lf 125357748953282) (lf 125357748953282)) (node (lf 132506789159081) (lf 7231889365801174908940) (lf 132506789159081) (lf 132506789159081)) (node (lf 3440975) (lf 9002893914660080746552) (lf 3440975) (lf 3440975))) (node (node (lf 1044936279962468516) (lf 900812289283096616) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16040714443) (lf 1117024657305698416) (lf 16040714443) (lf 16040714443)) (node (lf 141303419347177) (lf 8707610890496253411364) (lf 141303419347177) (lf 141303419347177)) (node (lf 3506559) (lf 9003056051943247773766) (lf 3506559) (lf 3506559))) (node (node (lf 133603213631667) (lf 819749698503360556) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526963769417) (lf 16376127604) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303956283577) (lf 97867675353126) (lf 141303956283577) (lf 141303956283577)) (lf 927836092177694764)))) (node (node (node (node (lf 2483101701) (lf 95668451049518) (lf 2483101701) (lf 2483101701)) (node (lf 65424633159703) (lf 8265069181109560524844) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332555817045) (lf 1044942878508122180) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727732084845) (lf 8707908129171172032550) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 9731956877) (lf 1080971125838446656) (lf 9731956877) (lf 9731956877)) (node (lf 68723570860085) (lf 136347495596084) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906676901) (lf 990889780730806280) (lf 15906676901) (lf 15906676901)) (node (lf 3178789) (lf 134155183489116) (lf 3178789) (lf 3178789))) (node (node (lf 1351717) (lf 79173159125008) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 1116998269026631744) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250187) (lf 8707691942095406694412) (lf 16846250187) (lf 16846250187)) (node (lf 3473761) (lf 8707746011679214305340) (lf 3473761) (lf 3473761))) (node (node (lf 59926403964965) (lf 8265006128515753967656) (lf 59926403964965) (lf 59926403964965)) (node (lf 1080987069697294480) (lf 882810539720867852) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 9224480056519836713138) (lf 6936777502612443775012) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 89619862028304) (lf 1099008059235991640) (lf 89619862028304) (lf 89619862028304)))) (node (node (node (lf 22541129293829) (lf 117660831105076) (lf 22541129293829) (lf 22541129293829)) (node (lf 1515577) (lf 1116988373152989230) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 1098999268176199772) (lf 1843423) (lf 1843423)) (node (lf 2105591) (lf 103366038880306) (lf 2105591) (lf 2105591))) (node (node (lf 6107127827) (lf 109964250021960) (lf 6107127827) (lf 6107127827)) (node (lf 1564859) (lf 8265006136212335362102) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 107758045659144) (lf 16577781959) (lf 16577781959)) (node (lf 3359031) (lf 8560181060790966075442) (lf 3359031) (lf 3359031))) (node (node (lf 88859811120682653817520134) (lf 1080943082922999824) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410416439435) (lf 9150593976835685220424) (lf 120410416439435) (lf 120410416439435)) (node (lf 1080994218402152620) (lf 9002893890470824935436) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3441009) (lf 9003002003250161090620) (lf 3441009) (lf 3441009))) (node (node (lf 130303739076749) (lf 92367298920488) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327135158341) (lf 1044940127917113380) (lf 64327135158341) (lf 64327135158341)) (node (lf 16645005540) (lf 8707709969688055742500) (lf 16645005540) (lf 16645005540)) (lf 92369915904040))) (node (node (node (lf 11476885643) (lf 963877534855512118) (lf 11476885643) (lf 11476885643)) (node (lf 16711622839) (lf 95665833803822) (lf 16711622839) (lf 16711622839)) (node (lf 1925349) (lf 846766893925957640) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 108864268189756) (lf 8658067521) (lf 8658067521))) (node (node (lf 1810573) (lf 1008923975214694486) (lf 1810573) (lf 1810573)) (node (lf 581699) (lf 900822185693216826) (lf 581699) (lf 581699)) (node (lf 132506789404841) (lf 90169349013516) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293509) (lf 7453331383668640809016) (lf 3293509) (lf 3293509))) (node (node (lf 57727112241161) (lf 774711500521963560) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315628045) (lf 123153624596564) (lf 7315628045) (lf 7315628045)) (node (lf 16040911023) (lf 1062926485121859596) (lf 16040911023) (lf 16040911023)) (node (lf 3219847) (lf 1044942872669519940) (lf 3219847) (lf 3219847))) (node (node (lf 131403384971407) (lf 900814488306352172) (lf 131403384971407) (lf 131403384971407)) (node (lf 1108007568553951382) (lf 14966882372) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 8560235096289913225252) (lf 2039929) (lf 2039929)) (lf 1116985077504344104))) (node (node (node (lf 9731956871) (lf 1008913531397734458) (lf 9731956871) (lf 9731956871)) (node (lf 138001394393259) (lf 1008911876090232884) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315726437) (lf 1062942977795899400) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 13288276038) (lf 3219847) (lf 3219847))) (node (node (lf 1237135) (lf 123158389555296) (lf 1237135) (lf 1237135)) (node (lf 43435608825863) (lf 900825486912454720) (lf 43435608825863) (lf 43435608825863)) (node (lf 8855486620552901755048) (lf 8560054939110678544396) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162451) (lf 945857082723811384) (lf 3162451) (lf 3162451))) (node (node (lf 32438747504683) (lf 981877083783725096) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714383) (lf 105015306240008) (lf 16040714383) (lf 16040714383)) (node (lf 1153054011731837160) (lf 7231889378995314442276) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 756694357259911184) (lf 990902974870650954) (lf 756694357259911184) (lf 756694357259911184))) (node (node (lf 133053390676130) (lf 8264979109117012951084) (lf 133053390676130) (lf 133053390676130)) (node (lf 67626072694811) (lf 945860937054306354) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445854497302812360888) (lf 108862791794726) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 981879287706239020))))) (node (node (node (node (node (lf 155655) (lf 1116999921515298860) (lf 155655) (lf 155655)) (node (lf 64325524299827) (lf 8265006130714777223212) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510733439179) (lf 105015709204536) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 134151559610406) (lf 2056315) (lf 2056315))) (node (node (lf 11745222791) (lf 927847087293972544) (lf 11745222791) (lf 11745222791)) (node (lf 138001260044443) (lf 1008916274136809524) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315693637) (lf 13288128520) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 120959835799626) (lf 3178761) (lf 3178761))) (node (node (lf 4362346513) (lf 7379454313390888255504) (lf 4362346513) (lf 4362346513)) (node (lf 113812943986823) (lf 1116998268757901376) (lf 113812943986823) (lf 113812943986823)) (node (lf 8255283307) (lf 107761535320076) (lf 8255283307) (lf 8255283307)) (node (lf 3408215) (lf 8707854095871248138296) (lf 3408215) (lf 3408215))) (node (node (lf 102815948431499) (lf 7084369471799921393704) (lf 102815948431499) (lf 102815948431499)) (node (lf 16175079631) (lf 111063492804616) (lf 16175079631) (lf 16175079631)) (node (lf 8255332435) (lf 97867541135396) (lf 8255332435) (lf 8255332435)) (node (lf 89619861766160) (lf 9003074068540780544074) (lf 89619861766160) (lf 89619861766160)))) (node (node (node (lf 1105927) (lf 1080959579020197934) (lf 1105927) (lf 1105927)) (node (lf 101717107957911) (lf 8043744281021662281772) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369947) (lf 108864469663814) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658419804) (lf 108863060230186) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3691175955) (lf 927851487487967304) (lf 3691175955) (lf 3691175955)) (node (lf 68723570810925) (lf 1008926169741606964) (lf 68723570810925) (lf 68723570810925)) (node (lf 7047274567) (lf 891813885987192840) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 8707691962986127622194) (lf 3162407) (lf 3162407))) (node (node (lf 88255274414894044026257412) (lf 837748703850086416) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57730333745221) (lf 1008916274136907848) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727060930667) (lf 7748479264659274694668) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195235) (lf 8117477222917199183932) (lf 3195235) (lf 3195235))) (node (node (lf 59927477723173) (lf 7896107275837910876200) (lf 59927477723173) (lf 59927477723173)) (node (lf 102158438002440724053245970) (lf 1098983321835044876) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306044981) (lf 8117369123332002562084) (lf 66528306044981) (lf 66528306044981)) (lf 1008895936393117712))) (node (node (node (lf 9740205152083120300038) (lf 131954482479156) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 66524816023607) (lf 7379562416274619760686) (lf 66524816023607) (lf 66524816023607)) (node (lf 12987084341976450695256) (lf 9395339272) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2056431) (lf 134152364916786) (lf 2056431) (lf 2056431))) (node (node (lf 1794203) (lf 1080977173353726030) (lf 1794203) (lf 1794203)) (node (lf 11806492703664705601592) (lf 9150485880549023481910) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66528037642313) (lf 1098987168514752520) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440955) (lf 945853784188928050) (lf 3440955) (lf 3440955))) (node (node (lf 6715398561535624495238) (lf 963849493416689680) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053962173196812426) (lf 113258019848270) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211047) (lf 7748542315054057996300) (lf 7584211047) (lf 7584211047)) (node (lf 3178869) (lf 7748542345840383574084) (lf 3178869) (lf 3178869))) (node (node (lf 1062952877763674252) (lf 9150666016837537234984) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12544308438262711230532) (lf 12819185706) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 113038991888536552793096246) (lf 882795692824231972) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 864783498371137576))) (node (node (node (lf 1140957189) (lf 1116992774085738550) (lf 1140957189) (lf 1140957189)) (node (lf 1116998273120780456) (lf 1116992771199516724) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1990887) (lf 1044925280483049480) (lf 1990887) (lf 1990887)) (node (lf 8657969217) (lf 127555966140476) (lf 8657969217) (lf 8657969217))) (node (node (lf 270359) (lf 117660831416406) (lf 270359) (lf 270359)) (node (lf 1728707) (lf 102262903570490) (lf 1728707) (lf 1728707)) (node (lf 132506789388489) (lf 738667310608580620) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342663) (lf 7305793459875714990136) (lf 3342663) (lf 3342663))) (node (node (lf 101716168335525) (lf 9150359772062875484200) (lf 101716168335525) (lf 101716168335525)) (node (lf 1695823) (lf 9150593984532266614870) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171752) (lf 9003074034455920082956) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3416479) (lf 9003002007648207601732) (lf 3416479) (lf 3416479))) (node (node (lf 1071961176664227982) (lf 1116987273641361452) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 66526426882133) (lf 1564760) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445950943320) (lf 8560280132286187012132) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 819749701120606252)))) (node (node (node (node (lf 1138823) (lf 819750800632234030) (lf 1138823) (lf 1138823)) (node (lf 64325255864357) (lf 900814489111822380) (lf 64325255864357) (lf 64325255864357)) (node (lf 120410684874907) (lf 882810542942093372) (lf 120410684874907) (lf 120410684874907)) (node (lf 114248065300118170422165562) (lf 8560136018197622521894) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1187857) (lf 963875884313002048) (lf 1187857) (lf 1187857)) (node (lf 9224227824150619963546) (lf 113255335444532) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6778560549) (lf 15570108424) (lf 6778560549) (lf 6778560549)) (node (lf 3375377) (lf 14093582418) (lf 3375377) (lf 3375377))) (node (node (lf 319523) (lf 7379472327789397770256) (lf 319523) (lf 319523)) (node (lf 8486466157489772093634) (lf 8855401031261475225664) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7181262891) (lf 127552744914956) (lf 7181262891) (lf 7181262891)) (node (lf 3359067) (lf 9003074058645175894072) (lf 3359067) (lf 3359067))) (node (node (lf 8633913991695816810658) (lf 9150404808059149271080) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 15101141137) (lf 127556167467016) (lf 15101141137) (lf 15101141137)) (node (lf 16443662547) (lf 108862657576996) (lf 16443662547) (lf 16443662547)) (node (lf 837759150552727568) (lf 9003002015344788996178) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 11208351879) (lf 102265520603188) (lf 11208351879) (lf 11208351879)) (node (lf 100617327796375) (lf 8265123224305089069100) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369941) (lf 1062960575552520266) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792886373586534460) (lf 801734198066298922) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1761431) (lf 963880284506996808) (lf 1761431) (lf 1761431)) (node (lf 12953559213) (lf 123153624596532) (lf 12953559213) (lf 12953559213)) (node (lf 6912794663) (lf 891816085010481160) (lf 6912794663) (lf 6912794663)) (node (lf 3408175) (lf 9002857882564526833714) (lf 3408175) (lf 3408175))) (node (node (lf 125355601207458) (lf 7896107262643771342864) (lf 125355601207458) (lf 125355601207458)) (node (lf 13490512069) (lf 8043744296414825070664) (lf 13490512069) (lf 13490512069)) (node (lf 7584194605) (lf 7305793435686459179020) (lf 7584194605) (lf 7584194605)) (node (lf 3178857) (lf 9002956967253887303740) (lf 3178857) (lf 3178857))) (node (node (lf 95119232770189) (lf 900812292772921384) (lf 95119232770189) (lf 95119232770189)) (node (lf 133055538421954) (lf 860288694903832612) (lf 133055538421954) (lf 133055538421954)) (node (lf 112434528969722038816768052) (lf 828752497295687716) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 1116982327450206224))) (node (node (node (lf 5033517067) (lf 136352529055796) (lf 5033517067) (lf 5033517067)) (node (lf 66524279119913) (lf 7896107279136445759534) (lf 66524279119913) (lf 66524279119913)) (node (lf 12987084341976450662432) (lf 1044912086343319560) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1958111) (lf 115461069619256) (lf 1958111) (lf 1958111))) (node (node (lf 1269901) (lf 119859854393428) (lf 1269901) (lf 1269901)) (node (lf 141300197728441) (lf 9150548930943806783542) (lf 141300197728441) (lf 141300197728441)) (node (lf 108807751488355205487820872) (lf 120952453791752) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3440961) (lf 990889780731117618) (lf 3440961) (lf 3440961))) (node (node (lf 8486322024707295297670) (lf 6420241649148895789096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5033730061) (lf 1117010363385823316) (lf 5033730061) (lf 5033730061)) (node (lf 7449731119) (lf 8707773006888699510796) (lf 7449731119) (lf 7449731119)) (node (lf 3375481) (lf 8707773037675025088580) (lf 3375481) (lf 3375481))) (node (node (lf 25841409253391) (lf 7379481350381815316524) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511432038939215151126) (lf 1062954526829281322) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130743) (lf 891802892078989348) (lf 16712130743) (lf 16712130743)) (lf 927833893154439208))) (node (node (node (lf 11611021453) (lf 878307492936286266) (lf 11611021453) (lf 11611021453)) (node (lf 32439015923739) (lf 102260219002932) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925315) (lf 828753594659684360) (lf 1925315) (lf 1925315)) (node (lf 17249018049) (lf 111063828348996) (lf 17249018049) (lf 17249018049))) (node (node (lf 221199) (lf 1080983770423492698) (lf 221199) (lf 221199)) (node (lf 97926681115941660810297348) (lf 1080966173472718906) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474212521) (lf 91268860657676) (lf 128108474212521) (lf 128108474212521)) (node (lf 3490125) (lf 8117450199120411656248) (lf 3490125) (lf 3490125))) (node (node (lf 101166412513444) (lf 819747494782468136) (lf 101166412513444) (lf 101166412513444)) (node (lf 12322920488879339945998) (lf 1008926171620704346) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507192107241) (lf 6936723459416915230756) (lf 132507192107241) (lf 132507192107241)) (node (lf 3359103) (lf 1044943972181147718) (lf 3359103) (lf 3359103))) (node (node (lf 30240126951443) (lf 819749695819005996) (lf 30240126951443) (lf 30240126951443)) (node (lf 53332287332425) (lf 15571083368) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905775554745) (lf 9003056033251550101540) (lf 136905775554745) (lf 136905775554745)) (lf 878307491996762156)))) (node (node (node (node (lf 1597579) (lf 900815593925050414) (lf 1597579) (lf 1597579)) (node (lf 31339772796967) (lf 9150485875051465343020) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 1044940129527726140) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 8117513239619590307878) (lf 16846250171) (lf 16846250171))) (node (node (lf 1224996691971784716) (lf 1008911880586788928) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35738222026797) (lf 119852807913524) (lf 35738222026797) (lf 35738222026797)) (node (lf 15638241445) (lf 909824986230177800) (lf 15638241445) (lf 15638241445)) (node (lf 3522833) (lf 16375513176) (lf 3522833) (lf 3522833))) (node (node (lf 1368227) (lf 900799095143563280) (lf 1368227) (lf 1368227)) (node (lf 8486466157489704943750) (lf 9150593972437638709312) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 7453313345080875483148) (lf 15906726059) (lf 15906726059)) (node (lf 3375457) (lf 882808886963765308) (lf 3375457) (lf 3375457))) (node (node (lf 1417261) (lf 7379562412976084877352) (lf 1417261) (lf 1417261)) (node (lf 123159128375440) (lf 12818939916) (lf 123159128375440) (lf 123159128375440)) (node (lf 16846315731) (lf 129753378816036) (lf 16846315731) (lf 16846315731)) (node (lf 900809545336029200) (lf 1098999263142838360) (lf 900809545336029200) (lf 900809545336029200)))) (node (node (node (lf 13356032135) (lf 109964249595956) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651925142) (lf 1116987273910353964) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778331) (lf 1098993770618060882) (lf 778331) (lf 778331)) (node (lf 974959) (lf 8707755008982864412714) (lf 974959) (lf 974959))) (node (node (lf 1515671) (lf 1080973874818842696) (lf 1515671) (lf 1515671)) (node (lf 516151) (lf 7379562420672666271798) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 1062952873400696840) (lf 15638257831) (lf 15638257831)) (node (lf 3162419) (lf 7748524321546269409330) (lf 3162419) (lf 3162419))) (node (node (lf 30239321546759) (lf 963849490866536464) (lf 30239321546759) (lf 30239321546759)) (node (lf 127556839325892) (lf 963880279742267464) (lf 127556839325892) (lf 127556839325892)) (node (lf 132507057823917) (lf 8117450174931155845132) (lf 132507057823917) (lf 132507057823917)) (node (lf 3285391) (lf 1098981670956761148) (lf 3285391) (lf 3285391))) (node (node (lf 130303739125901) (lf 1008898681950863400) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327403610195) (lf 945860936114782244) (lf 64327403610195) (lf 64327403610195)) (node (lf 16645005554) (lf 846766895805202468) (lf 16645005554) (lf 16645005554)) (lf 774711497837576227))) (node (node (node (lf 13624254603) (lf 864791194952532022) (lf 13624254603) (lf 13624254603)) (node (lf 136902151184567) (lf 1008901980485746734) (lf 136902151184567) (lf 136902151184567)) (node (lf 942183) (lf 11006148616) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 129754720993336) (lf 8658067577) (lf 8658067577))) (node (node (lf 14832328845) (lf 136352529055828) (lf 14832328845) (lf 14832328845)) (node (lf 140750441922744) (lf 864793388674187322) (lf 140750441922744) (lf 140750441922744)) (node (lf 108807751488355205353373736) (lf 1062977062656868360) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3547567) (lf 9003001997752602951730) (lf 3547567) (lf 3547567))) (node (node (lf 57727112241189) (lf 7084324435803647606824) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315628101) (lf 1117012562409111636) (lf 7315628101) (lf 7315628101)) (node (lf 16175194287) (lf 9002956940865608237068) (lf 16175194287) (lf 16175194287)) (node (lf 3506553) (lf 8707809066472044118084) (lf 3506553) (lf 3506553))) (node (node (lf 11142328850567594819598) (lf 819749693805723692) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804116066455) (lf 12819333180) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 8707773020082839044132) (lf 16577781943) (lf 16577781943)) (lf 1008898686447255592))) (node (node (node (lf 5301739535) (lf 963877535123947578) (lf 5301739535) (lf 5301739535)) (node (lf 103916399648939) (lf 105558753935412) (lf 103916399648939) (lf 103916399648939)) (node (lf 1597603) (lf 1098969576328445960) (lf 1597603) (lf 1597603)) (node (lf 1157561459784024256) (lf 127556503011396) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1269903) (lf 1117015863829921888) (lf 1269903) (lf 1269903)) (node (lf 15302435010) (lf 8043681241621995257920) (lf 15302435010) (lf 15302435010)) (node (lf 136904835670185) (lf 7305676342096147333132) (lf 136904835670185) (lf 136904835670185)) (node (lf 3457359) (lf 9002902921859335503928) (lf 3457359) (lf 3457359))) (node (node (lf 127555698237606) (lf 927833887449972776) (lf 127555698237606) (lf 127555698237606)) (node (lf 13893197967) (lf 105014366601224) (lf 13893197967) (lf 13893197967)) (node (lf 16175177961) (lf 9002758795676143108132) (lf 16175177961) (lf 16175177961)) (node (lf 3539327) (lf 8560235117180634153034) (lf 3539327) (lf 3539327))) (node (node (lf 102266796662946) (lf 7084387488397454164012) (lf 102266796662946) (lf 102266796662946)) (node (lf 1794139) (lf 860290894866645042) (lf 1794139) (lf 1794139)) (node (lf 136905641238713) (lf 101166210285606) (lf 136905641238713) (lf 136905641238713)) (lf 94568939421740)))) (node (node (node (node (lf 4630585349) (lf 95663149309998) (lf 4630585349) (lf 4630585349)) (node (lf 93696104730989123407855654) (lf 963864884029325356) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321755) (lf 1062957277017636932) (lf 6510321755) (lf 6510321755)) (node (lf 68727329366109) (lf 9003056034351061729318) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 9731948684) (lf 1116998271643877440) (lf 9731948684) (lf 9731948684)) (node (lf 68723570860077) (lf 8322187316) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443547845) (lf 1044932977064558600) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 129757942218856) (lf 3195173) (lf 3195173))) (node (node (lf 29140078370853) (lf 7084369458605781860368) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 7896134315027861192776) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250155) (lf 9002839847275296391180) (lf 16846250155) (lf 16846250155)) (node (lf 3490145) (lf 9002893916859104002108) (lf 3490145) (lf 3490145))) (node (node (lf 33538124898317) (lf 9150449844055423057960) (lf 33538124898317) (lf 33538124898317)) (node (lf 131956429357200) (lf 1004410478438940684) (lf 131956429357200) (lf 131956429357200)) (node (lf 66528306159669) (lf 7305712384087305895972) (lf 66528306159669) (lf 66528306159669)) (node (lf 107212048072720) (lf 9003074078436385194076) (lf 107212048072720) (lf 107212048072720)))) (node (node (node (lf 40134926016521) (lf 119859854393396) (lf 40134926016521) (lf 40134926016521)) (node (lf 35737953558581) (lf 95665833541678) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827035) (lf 1099005865245966440) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 107764085456946) (lf 2105583) (lf 2105583))) (node (node (lf 6107127819) (lf 113262784577614) (lf 6107127819) (lf 6107127819)) (node (lf 1564855) (lf 9150449851752004452406) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 990899676335603720) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 9002902918560800620594) (lf 3424567) (lf 3424567))) (node (node (lf 100617059377319) (lf 1116971880478834704) (lf 100617059377319) (lf 100617059377319)) (node (lf 129206509461643) (lf 1080973870054113352) (lf 129206509461643) (lf 129206509461643)) (node (lf 131957302050988) (lf 7453376395475658784780) (lf 131957302050988) (lf 131957302050988)) (node (lf 3457393) (lf 7453376426261984362564) (lf 3457393) (lf 3457393))) (node (node (lf 130304812884109) (lf 8265105207707556298792) (lf 130304812884109) (lf 130304812884109)) (node (lf 51133264076869) (lf 1062954526426628132) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023543) (lf 9002857874867945439268) (lf 2023543) (lf 2023543)) (lf 107213658423336))) (node (node (node (lf 13624369291) (lf 1008906383028650038) (lf 13624369291) (lf 13624369291)) (node (lf 12953526441) (lf 864791188308672564) (lf 12953526441) (lf 12953526441)) (node (lf 1990885) (lf 882795691481792520) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 111063291478076) (lf 8658034801) (lf 8658034801))) (node (node (lf 1810621) (lf 1008923977362178134) (lf 1810621) (lf 1810621)) (node (lf 680003) (lf 7896107285733515526202) (lf 680003) (lf 680003)) (node (lf 136904835915977) (lf 6936714439023520940044) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342661) (lf 7748479288848530505784) (lf 3342661) (lf 3342661))) (node (node (lf 31338833158153) (lf 7895981175048344272936) (lf 31338833158153) (lf 31338833158153)) (node (lf 1495254456089526340) (lf 1117024657037197396) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 16040714415) (lf 1098955282677694476) (lf 16040714415) (lf 16040714415)) (node (lf 3309947) (lf 1062957271447437380) (lf 3309947) (lf 3309947))) (node (node (lf 131403384938639) (lf 927836086473228332) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553853078) (lf 13289119814) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528306077785) (lf 990882084149723172) (lf 66528306077785) (lf 66528306077785)) (lf 92369916493864))) (node (node (node (lf 11745239183) (lf 1080966176089964602) (lf 11745239183) (lf 11745239183)) (node (lf 138001394393243) (lf 1116998268757737524) (lf 138001394393243) (lf 138001394393243)) (node (lf 7852597349) (lf 11945787400) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 120959567364166) (lf 3293443) (lf 3293443))) (node (node (lf 1564823) (lf 131952335093872) (lf 1564823) (lf 1564823)) (node (lf 98530627489893313900199942) (lf 963875879145603136) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150634525732254580904) (lf 8707628891700623392780) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3195219) (lf 8117513249515194957880) (lf 3195219) (lf 3195219))) (node (node (lf 90068884532266470469812234) (lf 1008898681950601256) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092016033906830) (lf 105015708942344) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 7305676355290286866468) (lf 1990771) (lf 1990771)) (node (lf 878294295977984016) (lf 1062960569982320714) (lf 878294295977984016) (lf 878294295977984016))) (node (node (lf 33538930286643) (lf 837764097012875308) (lf 33538930286643) (lf 33538930286643)) (node (lf 104576584825608357357961290) (lf 1044940128856637490) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153058410315284664) (lf 11140792358) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1008900885470511148))))) (node (node (node (node (node (lf 155659) (lf 94568939749420) (lf 155659) (lf 155659)) (node (lf 64324987412517) (lf 9150449846254446313516) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003542139091) (lf 990896933730746424) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 6936777503711955402790) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892706439) (lf 927848738507571264) (lf 13892706439) (lf 13892706439)) (node (lf 7010609527555859234970) (lf 1080973869248479284) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315693605) (lf 14093533192) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 127556905664586) (lf 3211529) (lf 3211529))) (node (node (lf 6509830161) (lf 756683907872915472) (lf 6509830161) (lf 6509830161)) (node (lf 127008023060679) (lf 105561438453824) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742795) (lf 111060070252556) (lf 7315742795) (lf 7315742795)) (node (lf 3424599) (lf 9003002001051137835064) (lf 3424599) (lf 3424599))) (node (node (lf 129205167038635) (lf 7379517376979811090472) (lf 129205167038635) (lf 129205167038635)) (node (lf 15101190289) (lf 115461539381256) (lf 15101190289) (lf 15101190289)) (node (lf 7718199347) (lf 101166076067876) (lf 7718199347) (lf 7718199347)) (node (lf 107212047810576) (lf 990907372917162066) (lf 107212047810576) (lf 107212047810576)))) (node (node (node (lf 2617319431) (lf 1116988376039227438) (lf 2617319431) (lf 2617319431)) (node (lf 135802102669491) (lf 8265105209906579554348) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321749) (lf 1044943978019749958) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792889672658419772) (lf 11409227818) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838921751) (lf 109962102210632) (lf 5838921751) (lf 5838921751)) (node (lf 106115557187757) (lf 1117012562409111604) (lf 106115557187757) (lf 106115557187757)) (node (lf 7047274535) (lf 1044936275599491080) (lf 7047274535) (lf 7047274535)) (node (lf 3309863) (lf 9002839868166017318962) (lf 3309863) (lf 3309863))) (node (node (lf 125905692598437) (lf 9150449830861283524624) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933166948361) (lf 1080973869248577608) (lf 48933166948361) (lf 48933166948361)) (node (lf 8389501035) (lf 846753701665669132) (lf 8389501035) (lf 8389501035)) (node (lf 3260771) (lf 8707773033276978577468) (lf 3260771) (lf 3260771))) (node (node (lf 59926403915789) (lf 8265042157312772997160) (lf 59926403915789) (lf 59926403915789)) (node (lf 133605361377491) (lf 860280998322323492) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528305913909) (lf 8560090981101837107236) (lf 66528305913909) (lf 66528305913909)) (lf 1008913528579162128))) (node (node (node (lf 9740205152083120300036) (lf 136347495333923) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 66524279136297) (lf 864786791604420654) (lf 66524279136297) (lf 66524279136297)) (node (lf 12986944728738600517664) (lf 882782497342062600) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2056383) (lf 103366441533496) (lf 2056383) (lf 2056383))) (node (node (lf 12550627467) (lf 113260637421646) (lf 12550627467) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 963870381587464246) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642281) (lf 990902974870536200) (lf 66528037642281) (lf 66528037642281)) (node (lf 3350935) (lf 8117513246216660074546) (lf 3350935) (lf 3350935))) (node (node (lf 8486322024707362447522) (lf 981863891926204432) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8634058124478159274122) (lf 963883578277150798) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 909804096448970764) (lf 7584211023) (lf 7584211023)) (node (lf 3277173) (lf 909834882774548548) (lf 3277173) (lf 3277173))) (node (node (lf 8707709974640019669132) (lf 1080956277868068904) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1761367) (lf 860285396771553322) (lf 1761367) (lf 1761367)) (node (lf 16712130803) (lf 8117450188125295378468) (lf 16712130803) (lf 16712130803)) (lf 878307491728326696))) (node (node (node (lf 3020038157) (lf 1116999922186387510) (lf 3020038157) (lf 3020038157)) (node (lf 1531963) (lf 100063880069172) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 1062939679260966920) (lf 1892547) (lf 1892547)) (node (lf 8657838145) (lf 129754989428796) (lf 8657838145) (lf 8657838145))) (node (node (lf 270351) (lf 1008926174237950042) (lf 270351) (lf 270351)) (node (lf 1613893) (lf 8855419042361449857082) (lf 1613893) (lf 1613893)) (node (lf 132506789388457) (lf 8117306059743079727116) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375437) (lf 7453367412465659838520) (lf 3375437) (lf 3375437))) (node (node (lf 128104447402149) (lf 774711503206318120) (lf 128104447402149) (lf 128104447402149)) (node (lf 61028197556295) (lf 1008923972597448790) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200723052) (lf 91270471270436) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3473789) (lf 9003074065242245660740) (lf 3473789) (lf 3473789))) (node (node (lf 8781505959233624260750) (lf 94566321913900) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332287348809) (lf 14765514844) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643749955258445950943288) (lf 8707854084876131860516) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 878301994438541356)))) (node (node (node (node (lf 1335431) (lf 837765199141748782) (lf 1335431) (lf 1335431)) (node (lf 64325524299813) (lf 7896107278036934131756) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003407855771) (lf 891817742196850748) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315739) (lf 9002857875967457067046) (lf 16846315739) (lf 16846315739))) (node (node (lf 18143082815497) (lf 963877535526600768) (lf 18143082815497) (lf 18143082815497)) (node (lf 9224227823600260169882) (lf 1117005965339246644) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906709733) (lf 15838576648) (lf 15906709733) (lf 15906709733)) (node (lf 3408145) (lf 14764703832) (lf 3408145) (lf 3408145))) (node (node (lf 352291) (lf 783705505637187600) (lf 352291) (lf 352291)) (node (lf 7896134315035445444742) (lf 9150548936441364922432) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 129751768203276) (lf 16040960235) (lf 16040960235)) (node (lf 3391835) (lf 7305793462074738245692) (lf 3391835) (lf 3391835))) (node (node (lf 8633859947400709554314) (lf 7379535391378320605224) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16174882961) (lf 129755190755336) (lf 16174882961) (lf 16174882961)) (node (lf 16443662515) (lf 11006574628) (lf 16443662515) (lf 16443662515)) (node (lf 878304191582781456) (lf 9003074072938827055186) (lf 878304191582781456) (lf 878304191582781456)))) (node (node (node (lf 13355835527) (lf 107214866432052) (lf 13355835527) (lf 13355835527)) (node (lf 135801968320663) (lf 9150566939844758159404) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305051) (lf 990907379560972370) (lf 15101305051) (lf 15101305051)) (node (lf 1056879) (lf 8117414162626811232298) (lf 1056879) (lf 1056879))) (node (node (lf 12282159239) (lf 981894683016511560) (lf 12282159239) (lf 12282159239)) (node (lf 105565801365676) (lf 1117024657037197364) (lf 105565801365676) (lf 105565801365676)) (node (lf 16040927463) (lf 103359999082504) (lf 16040927463) (lf 16040927463)) (node (lf 3457327) (lf 7305793456577180106802) (lf 3457327) (lf 3457327))) (node (node (lf 125355869642914) (lf 8043681215233716191248) (lf 125355869642914) (lf 125355869642914)) (node (lf 128106595147973) (lf 8265105225299742343240) (lf 128106595147973) (lf 128106595147973)) (node (lf 8389501029) (lf 7453367388276404027404) (lf 8389501029) (lf 8389501029)) (node (lf 3211625) (lf 990895278289256508) (lf 3211625) (lf 3211625))) (node (node (lf 130303739125925) (lf 927833887852838952) (lf 130303739125925) (lf 130303739125925)) (node (lf 1089990970954113218) (lf 882810541331480612) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434676543674628493180980) (lf 8560118002699601379364) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 1116999919636250640))) (node (node (node (lf 9597722763) (lf 10939760692) (lf 9597722763) (lf 9597722763)) (node (lf 66524816023593) (lf 927837186387722286) (lf 66524816023593) (lf 66524816023593)) (node (lf 17248821469) (lf 1062926485121237000) (lf 17248821469) (lf 17248821469)) (node (lf 1958079) (lf 12348751928) (lf 1958079) (lf 1958079))) (node (node (lf 1548443) (lf 123158389325908) (lf 1548443) (lf 1548443)) (node (lf 106115624304824) (lf 9150593966940080570422) (lf 106115624304824) (lf 106115624304824)) (node (lf 108807456308923179341512744) (lf 127550328864776) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473729) (lf 1044932977064869938) (lf 3473729) (lf 3473729))) (node (node (lf 1384489) (lf 774711498374479912) (lf 1384489) (lf 1384489)) (node (lf 7315628107) (lf 117656066375764) (lf 7315628107) (lf 7315628107)) (node (lf 16175194347) (lf 9002920912068589207564) (lf 16175194347) (lf 16175194347)) (node (lf 3424633) (lf 9002920942854914785348) (lf 3424633) (lf 3424633))) (node (node (lf 61026049810471) (lf 783720898799976492) (lf 61026049810471) (lf 61026049810471)) (node (lf 103367511432038939215052822) (lf 1098983323848310826) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880279) (lf 8560181053094384680996) (lf 16577880279) (lf 16577880279)) (lf 107213658685480))) (node (node (node (lf 94567664820362) (lf 900827140340645946) (lf 94567664820362) (lf 94567664820362)) (node (lf 94905178124558541550665770) (lf 1116994970222805044) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925283) (lf 846767993437601800) (lf 1925283) (lf 1925283)) (node (lf 17248952545) (lf 115461874925636) (lf 17248952545) (lf 17248952545))) (node (node (lf 188431) (lf 1117012567442522202) (lf 188431) (lf 188431)) (node (lf 125357748953282) (lf 7600959383852160712768) (lf 125357748953282) (lf 125357748953282)) (node (lf 136905372803273) (lf 93467883945996) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359055) (lf 8560172056890246201400) (lf 3359055) (lf 3359055))) (node (node (lf 1044936279962468516) (lf 837761893560385576) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12322920488879339913230) (lf 1117012562677792858) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194349) (lf 7748380198661611896868) (lf 16175194349) (lf 16175194349)) (node (lf 3383707) (lf 1062958370959065158) (lf 3383707) (lf 3383707))) (node (node (lf 92487031301390908245950482) (lf 8264961094718503436332) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526963769429) (lf 15839256684) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775456441) (lf 9003074047650059616292) (lf 136905775456441) (lf 136905775456441)) (lf 900814494413422636)))) (node (node (node (node (lf 106663500660870) (lf 927837191689322542) (lf 106663500660870) (lf 106663500660870)) (node (lf 65424767508519) (lf 900814491796176940) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956382669815962) (lf 1062954528037240892) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 1098969576328855590) (lf 16846119099) (lf 16846119099))) (node (node (lf 1224996691971784712) (lf 1008913531800387648) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 68723839311931) (lf 123151745450036) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443613413) (lf 945853783786012680) (lf 16443613413) (lf 16443613413)) (node (lf 3490079) (lf 127558113624156) (lf 3490079) (lf 3490079))) (node (node (lf 1400995) (lf 79170474770448) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 1008911877969543232) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 828739303156154380) (lf 16040943819) (lf 16040943819)) (node (lf 3408225) (lf 8117450201319434911804) (lf 3408225) (lf 3408225))) (node (node (lf 33538124898341) (lf 864783493069537320) (lf 33538124898341) (lf 33538124898341)) (node (lf 131955221397648) (lf 14966423564) (lf 131955221397648) (lf 131955221397648)) (node (lf 16846315699) (lf 134151425392676) (lf 16846315699) (lf 16846315699)) (node (lf 927831143100301328) (lf 1062977062656868440) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 891803995751956615) (lf 113262784528436) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 9076653869361651826838) (lf 900815587817979950) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 127556167467096) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 8707908131370195288106) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1507478) (lf 1117002669690388552) (lf 1507478) (lf 1507478)) (node (lf 516143) (lf 864791189650931766) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 909834881834975240) (lf 16040911047) (lf 16040911047)) (node (lf 3375413) (lf 891810588660383794) (lf 3375413) (lf 3375413))) (node (node (lf 56628540153895) (lf 981863889644453904) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 9150566955237920948296) (lf 1663051) (lf 1663051)) (node (lf 131957302051044) (lf 8560172032700990390284) (lf 131957302051044) (lf 131957302051044)) (node (lf 3375473) (lf 8560280145480326545468) (lf 3375473) (lf 3375473))) (node (node (lf 103915460010125) (lf 1080956277062533160) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132995625029) (lf 105014367027236) (lf 51132995625029) (lf 51132995625029)) (node (lf 136355885498596) (lf 8117414159328276348964) (lf 136355885498596) (lf 136355885498596)) (lf 774711505823563816))) (node (node (node (lf 11476787339) (lf 900819991971561526) (lf 11476787339) (lf 11476787339)) (node (lf 12416639145) (lf 1080959575597416494) (lf 12416639145) (lf 12416639145)) (node (lf 106994141370981130044981282) (lf 801730896981164040) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 134152767569976) (lf 8658067569) (lf 8658067569))) (node (node (lf 14832607387) (lf 13087244372) (lf 14832607387) (lf 14832607387)) (node (lf 1597507) (lf 7896071256936496496698) (lf 1597507) (lf 1597507)) (node (lf 136905372803303) (lf 1099005860212703240) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178821) (lf 9003056040948131495986) (lf 3178821) (lf 3178821))) (node (node (lf 31338833174537) (lf 7379472340983537303592) (lf 31338833174537) (lf 31338833174537)) (node (lf 6241689613) (lf 119855089664084) (lf 6241689613) (lf 6241689613)) (node (lf 16040943791) (lf 990868890010189836) (lf 16040943791) (lf 16040943791)) (node (lf 3539321) (lf 9002956971651933814852) (lf 3539321) (lf 3539321))) (node (node (lf 96218744414351) (lf 837764092583641132) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108007568553951430) (lf 12617244732) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577650871) (lf 945846087607533604) (lf 16577650871) (lf 16577650871)) (lf 1008913530189774888))) (node (node (node (lf 5301985295) (lf 981886984287633466) (lf 5301985295) (lf 5301985295)) (node (lf 138001394393267) (lf 963875879145439284) (lf 138001394393267) (lf 138001394393267)) (node (lf 8929278100447367282850) (lf 11408850952) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 129755526299716) (lf 3162371) (lf 3162371))) (node (node (lf 1564827) (lf 1117015865977405536) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 8855337980866691924032) (lf 1630279) (lf 1630279)) (node (lf 9150666052579048063176) (lf 7453250294686092181516) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3490127) (lf 8117477220718175928376) (lf 3490127) (lf 3490127))) (node (node (lf 127555698237604) (lf 92364614303784) (lf 127555698237604) (lf 127555698237604)) (node (lf 16040714439) (lf 105014769303560) (lf 16040714439) (lf 16040714439)) (node (lf 17248952557) (lf 93469494558756) (lf 17248952557) (lf 17248952557)) (node (lf 107215269134371) (lf 8707809069770579001418) (lf 107215269134371) (lf 107215269134371))) (node (node (lf 1089973376620322978) (lf 837764094328520748) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 67626206978123) (lf 882810542271004722) (lf 67626206978123) (lf 67626206978123)) (node (lf 141303956185273) (lf 103365233573926) (lf 141303956185273) (lf 141303956185273)) (lf 107213927120940)))) (node (node (node (node (lf 2483134469) (lf 107214061338670) (lf 2483134469) (lf 2483134469)) (node (lf 93696104730989123407855638) (lf 1008900880974118956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 1062972120760156228) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366077) (lf 101166478721066) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5570256915) (lf 1116999922857476160) (lf 5570256915) (lf 5570256915)) (node (lf 35738221977645) (lf 1008923970718318644) (lf 35738221977645) (lf 35738221977645)) (node (lf 16443547813) (lf 1098976173398310920) (lf 16443547813) (lf 16443547813)) (node (lf 3260709) (lf 134155988795496) (lf 3260709) (lf 3260709))) (node (node (lf 88255274414894044227608610) (lf 819734302656217104) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57730333745223) (lf 927851482723237960) (lf 57730333745223) (lf 57730333745223)) (node (lf 15772246187) (lf 7231970430594467725324) (lf 15772246187) (lf 15772246187)) (node (lf 3514795) (lf 7453376421863937851452) (lf 3514795) (lf 3514795))) (node (node (lf 59927477723179) (lf 864783495753891880) (lf 59927477723179) (lf 59927477723179)) (node (lf 50033618231379) (lf 909832137485139980) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329415253) (lf 7453286336677250744356) (lf 68727329415253) (lf 68727329415253)) (node (lf 963859940119330832) (lf 9003074085033454960744) (lf 963859940119330832) (lf 963859940119330832)))) (node (node (node (lf 9740061023700435124228) (lf 123156241842228) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 31339772813353) (lf 819750795330633774) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827031) (lf 1099008064269221996) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 11946098738) (lf 2105567) (lf 2105567))) (node (node (lf 6107389979) (lf 963883583041880142) (lf 6107389979) (lf 6107389979)) (node (lf 1564847) (lf 864791192335286326) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 1062957271447273480) (lf 15503777959) (lf 15503777959)) (node (lf 3522871) (lf 909824987169898546) (lf 3522871) (lf 3522871))) (node (node (lf 96218610196615) (lf 79173159387152) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053962173398212802) (lf 1117002667073142856) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 130307833233580) (lf 891789697939456012) (lf 130307833233580) (lf 130307833233580)) (node (lf 3482023) (lf 891820484265033796) (lf 3482023) (lf 3482023))) (node (node (lf 846771849111306380) (lf 9150548923247225389096) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327672078421) (lf 1098983323445657636) (lf 64327672078421) (lf 64327672078421)) (node (lf 8121147479) (lf 7305793448880598712356) (lf 8121147479) (lf 8121147479)) (lf 819747502097350696))) (node (node (node (lf 13624500363) (lf 1008913531129298998) (lf 13624500363) (lf 13624500363)) (node (lf 136902151184553) (lf 900819985864507444) (lf 136902151184553) (lf 136902151184553)) (node (lf 1876163) (lf 891802890870751240) (lf 1876163) (lf 1876163)) (node (lf 8658034785) (lf 115461338054716) (lf 8658034785) (lf 8658034785))) (node (node (lf 14832607373) (lf 1080981571400237142) (lf 14832607373) (lf 14832607373)) (node (lf 1614019) (lf 900822188377571386) (lf 1614019) (lf 1614019)) (node (lf 136904835915945) (lf 7231862344203410636812) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162439) (lf 846777890921480248) (lf 3162439) (lf 3162439))) (node (node (lf 57728185999397) (lf 8043555127638289121320) (lf 57728185999397) (lf 57728185999397)) (node (lf 1495245658788495372) (lf 131949717749844) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 8855513644349823500462) (lf 8560280119092047478796) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342715) (lf 1098986069003272260) (lf 3342715) (lf 3342715))) (node (node (lf 855780147877691534) (lf 94563637559340) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798001593970114710) (lf 14966898758) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077753) (lf 1044925280483475492) (lf 66528306077753) (lf 66528306077753)) (lf 783720904101576748))) (node (node (node (lf 13892722831) (lf 102265521143866) (lf 13892722831) (lf 13892722831)) (node (lf 102816351084699) (lf 105561438289972) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258181) (lf 12348489736) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 129755660517446) (lf 3326211) (lf 3326211))) (node (node (lf 1564815) (lf 131954482577520) (lf 1564815) (lf 1564815)) (node (lf 98531217785703672605851654) (lf 981890277923520576) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9150666052579047833768) (lf 97865930522636) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3293523) (lf 9002956965054864048184) (lf 3293523) (lf 3293523))) (node (node (lf 102816082665643) (lf 1080956277062271016) (lf 102816082665643) (lf 102816082665643)) (node (lf 15101190345) (lf 105015977410568) (lf 15101190345) (lf 15101190345)) (node (lf 7852679251) (lf 8117333094534983532580) (lf 7852679251) (lf 7852679251)) (node (lf 774708755769425936) (lf 1098989367538155594) (lf 774708755769425936) (lf 774708755769425936))) (node (node (lf 31339638579237) (lf 7379562415175108132908) (lf 31339638579237) (lf 31339638579237)) (node (lf 104575551798932480008470554) (lf 1062954527366152242) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1121531563521933496) (lf 120957419880486) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 1080958479508570156))))) (node (node (node (node (node (lf 286739) (lf 107213927448620) (lf 286739) (lf 286739)) (node (lf 33538930286629) (lf 864785694777147436) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510733439131) (lf 1044940129259290680) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615675) (lf 9002812839971183280166) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892968591) (lf 105564055699520) (lf 13892968591) (lf 13892968591)) (node (lf 9224227824150620029098) (lf 1117002666804314164) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852564549) (lf 720904) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 129755928952906) (lf 3293449) (lf 3293449))) (node (node (lf 6510092321) (lf 7895963147455695224848) (lf 6510092321) (lf 6510092321)) (node (lf 118210990497927) (lf 8043744292016778559552) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315742763) (lf 9395961868) (lf 7315742763) (lf 7315742763)) (node (lf 3473751) (lf 8707908139066776682552) (lf 3473751) (lf 3473751))) (node (node (lf 102816082649227) (lf 819747496795750440) (lf 102816082649227) (lf 102816082649227)) (node (lf 16174932113) (lf 12818513928) (lf 16174932113) (lf 16174932113)) (node (lf 16577896691) (lf 103365099356196) (lf 16577896691) (lf 16577896691)) (node (lf 819744752043212816) (lf 1062964968028831826) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 4764803079) (lf 95668451377198) (lf 4764803079) (lf 4764803079)) (node (lf 101717107859607) (lf 9150548925446248644652) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057749) (lf 1098987173548294214) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658288700) (lf 127554758180906) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237127) (lf 109964249694280) (lf 1237127) (lf 1237127)) (node (lf 12953559227) (lf 119855089664052) (lf 12953559227) (lf 12953559227)) (node (lf 7449927751) (lf 1098979471933243400) (lf 7449927751) (lf 7449927751)) (node (lf 3162411) (lf 846774592386596914) (lf 3162411) (lf 3162411))) (node (node (lf 94569275629730) (lf 7600959357463881646096) (lf 94569275629730) (lf 94569275629730)) (node (lf 57729259970569) (lf 1117002666804412488) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389533805) (lf 8117414146134136815628) (lf 8389533805) (lf 8389533805)) (node (lf 3309923) (lf 9002920938456868274236) (lf 3309923) (lf 3309923))) (node (node (lf 59927477723149) (lf 8855337967672552390696) (lf 59927477723149) (lf 59927477723149)) (node (lf 119861130453186) (lf 12819136548) (lf 119861130453186) (lf 119861130453186)) (node (lf 68727329169461) (lf 9002812838871671652388) (lf 68727329169461) (lf 68727329169461)) (lf 1080953530431176720))) (node (node (node (lf 1812045835) (lf 136350381572148) (lf 1812045835) (lf 1812045835)) (node (lf 35737953542185) (lf 7600959373956556062766) (lf 35737953542185) (lf 35737953542185)) (node (lf 106390194929471084095537184) (lf 909804095508938760) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023663) (lf 107764488110136) (lf 2023663) (lf 2023663))) (node (node (lf 14698111115) (lf 113262784905294) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705601568) (lf 1008906378532257846) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 62129453998121) (lf 1062960569982205960) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375425) (lf 8560235103986494619698) (lf 3375425) (lf 3375425))) (node (node (lf 8486285992611741450374) (lf 9150593946049359642640) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6241738821) (lf 1117005965608026190) (lf 6241738821) (lf 6241738821)) (node (lf 7584210991) (lf 8117477196528920117260) (lf 7584210991) (lf 7584210991)) (node (lf 3342709) (lf 8117477227315245695044) (lf 3342709) (lf 3342709))) (node (node (lf 1062952877763625100) (lf 1116985074887098408) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 48934106587207) (lf 860290894329774122) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130791) (lf 8707745998485074772004) (lf 16712130791) (lf 16712130791)) (lf 900812295390167080))) (node (node (node (lf 9731940491) (lf 107214598537270) (lf 9731940491) (lf 9731940491)) (node (lf 33539064487979) (lf 864793387331960884) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892515) (lf 1098968476816801800) (lf 1892515) (lf 1892515)) (node (lf 17249018097) (lf 134153036005436) (lf 17249018097) (lf 17249018097))) (node (node (lf 516129) (lf 1008926176385433690) (lf 516129) (lf 516129)) (node (lf 5704851525) (lf 9150566947541339553850) (lf 5704851525) (lf 5704851525)) (node (lf 136904835899593) (lf 8560027917512914272268) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391821) (lf 7748515317645549535288) (lf 3391821) (lf 3391821))) (node (node (lf 128105521160359) (lf 7379481348182792060968) (lf 128105521160359) (lf 128105521160359)) (node (lf 12322920488879339946054) (lf 1080981566635507798) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1657395039200723048) (lf 6567788577942053109796) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3506557) (lf 8707773038774536716358) (lf 3506557) (lf 3506557))) (node (node (lf 1466419) (lf 7084369473998944649260) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 14967079004) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950812216) (lf 9003001990056021557284) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 837764099630121004)))) (node (node (node (node (lf 1597575) (lf 864786796906020910) (lf 1597575) (lf 1597575)) (node (lf 11363716799950966136882) (lf 8265042159511796252716) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8191345281055680184474) (lf 945860937725395004) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 7748515307749944885286) (lf 16846315707) (lf 16846315707))) (node (node (lf 10035172900632860393480) (lf 981890282822516800) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1548349) (lf 113258019799092) (lf 1548349) (lf 1548349)) (node (lf 16443580645) (lf 16375513096) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 15570108504) (lf 3457297) (lf 3457297))) (node (node (lf 417827) (lf 819734300642934800) (lf 417827) (lf 417827)) (node (lf 8486430125394151096454) (lf 963875881695756352) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 134149814779916) (lf 16846266603) (lf 16846266603)) (node (lf 3490139) (lf 7453367414664683094076) (lf 3490139) (lf 3490139))) (node (node (lf 8633913990596238000266) (lf 837761895305265192) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16175079569) (lf 134153237331976) (lf 16175079569) (lf 16175079569)) (node (lf 16577880275) (lf 120957285662756) (lf 16577880275) (lf 16577880275)) (node (lf 864780748316999696) (lf 1044956066809086040) (lf 864780748316999696) (lf 864780748316999696)))) (node (node (node (lf 11208417415) (lf 105564055535668) (lf 11208417415) (lf 11208417415)) (node (lf 7010591510958326464662) (lf 9150593961442522431532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15034196186) (lf 1044950575089516626) (lf 15034196186) (lf 15034196186)) (node (lf 1007735) (lf 8707709972986590625834) (lf 1007735) (lf 1007735))) (node (node (lf 14429642887) (lf 1008916278633300040) (lf 14429642887) (lf 14429642887)) (node (lf 532543) (lf 131949717749812) (lf 532543) (lf 532543)) (node (lf 16577798375) (lf 990895278289027080) (lf 16577798375) (lf 16577798375)) (node (lf 3506479) (lf 882803389405626418) (lf 3506479) (lf 3506479))) (node (node (lf 1368103) (lf 9150485859658302554128) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 8855401035659521736776) (lf 15638012103) (lf 15638012103)) (node (lf 8389500973) (lf 7748515293456293724172) (lf 8389500973) (lf 8389500973)) (node (lf 3309929) (lf 1044938474623008828) (lf 3309929) (lf 3309929))) (node (node (lf 103915460059277) (lf 963862685006069800) (lf 103915460059277) (lf 103915460059277)) (node (lf 51133264076883) (lf 891817740586237988) (lf 51133264076883) (lf 51133264076883)) (node (lf 136355885498596) (lf 8707691955289546227748) (lf 136355885498596) (lf 136355885498596)) (lf 89619862355984))) (node (node (node (lf 10403029131) (lf 13087244340) (lf 10403029131) (lf 10403029131)) (node (lf 106115288719529) (lf 963865983540953134) (lf 106115288719529) (lf 106115288719529)) (node (lf 140752589668572) (lf 747687700647411720) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445859000902036996286) (lf 120958627840056) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1810587) (lf 131952334995540) (lf 1810587) (lf 1810587)) (node (lf 1153027620231151800) (lf 1116992771468492854) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 108807751456828358694338600) (lf 129749620555784) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506497) (lf 1098976173398622258) (lf 3506497) (lf 3506497))) (node (node (lf 31338833174565) (lf 6715389554328785485864) (lf 31338833174565) (lf 31338833174565)) (node (lf 6241738765) (lf 1008926169741606996) (lf 6241738765) (lf 6241738765)) (node (lf 16175194343) (lf 945832893468000268) (lf 16175194343) (lf 16175194343)) (node (lf 3449251) (lf 945863679793578052) (lf 3449251) (lf 3449251))) (node (node (lf 11142112669538808283150) (lf 7895990184446622285868) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 103367511432038389123694614) (lf 12819251250) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577880247) (lf 8707755005684329529380) (lf 16577880247) (lf 16577880247)) (lf 963862690173468712))) (node (node (node (lf 1171471) (lf 107214866645050) (lf 1171471) (lf 1171471)) (node (lf 94905178124558541550665754) (lf 102262903357492) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990851) (lf 1044926379994693640) (lf 1990851) (lf 1990851)) (node (lf 17248952513) (lf 13154058308) (lf 17248952513) (lf 17248952513))) (node (node (lf 86441664369572614215221262) (lf 119859854671962) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13423386818) (lf 900825484228100160) (lf 13423386818) (lf 13423386818)) (node (lf 136905372803241) (lf 6936741460621285212172) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408207) (lf 8707746009480191049784) (lf 3408207) (lf 3408207))) (node (node (lf 127554691580068) (lf 864783491727261736) (lf 127554691580068) (lf 127554691580068)) (node (lf 13893198023) (lf 1117015861212676192) (lf 13893198023) (lf 13893198023)) (node (lf 16175194345) (lf 8560036937906308562980) (lf 16175194345) (lf 16175194345)) (node (lf 3473791) (lf 1098987168514900038) (lf 3473791) (lf 3473791))) (node (node (lf 92487031319405306755432466) (lf 9150404810258172526636) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 66526426865737) (lf 15839518828) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303956283625) (lf 93469628776486) (lf 141303956283625) (lf 141303956283625)) (lf 900827139401121836)))) (node (node (node (node (lf 872488965) (lf 95663149137955) (lf 872488965) (lf 872488965)) (node (lf 65424633258007) (lf 7896134299634698403884) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810525) (lf 1098983325056270396) (lf 1810525) (lf 1810525)) (node (lf 1130536563082215610) (lf 8707854085975643488294) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 1224996691971768328) (lf 1080969474624847936) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 33539064504365) (lf 131948912214068) (lf 33539064504365) (lf 33539064504365)) (node (lf 15906676933) (lf 97862440861704) (lf 15906676933) (lf 15906676933)) (node (lf 3522847) (lf 129757136912476) (lf 3522847) (lf 3522847))) (node (node (lf 1466531) (lf 1116971880478572560) (lf 1466531) (lf 1466531)) (node (lf 48933166964805) (lf 9150666030031676768320) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943787) (lf 8117396131735627300876) (lf 16040943787) (lf 16040943787)) (node (lf 3440993) (lf 8560172059089269456956) (lf 3440993) (lf 3440993))) (node (node (lf 24741897609229) (lf 7896071247040891846696) (lf 24741897609229) (lf 24741897609229)) (node (lf 131956429406352) (lf 860288693293219852) (lf 131956429406352) (lf 131956429406352)) (node (lf 16309182643) (lf 6789203550022498926628) (lf 16309182643) (lf 16309182643)) (node (lf 927848735286345744) (lf 1099005860212703320) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 22541129293831) (lf 13086916660) (lf 22541129293831) (lf 22541129293831)) (node (lf 9076653868811560468630) (lf 95663149187118) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 134153237332056) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 101167015591986) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 1117002671837872200) (lf 1269787) (lf 1269787)) (node (lf 1581247) (lf 7896071254737473241142) (lf 1581247) (lf 1581247)) (node (lf 16040911015) (lf 945863679390810120) (lf 16040911015) (lf 16040911015)) (node (lf 3424565) (lf 8117459203021131530290) (lf 3424565) (lf 3424565))) (node (node (lf 56628540203047) (lf 1008885487811330064) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107553867) (lf 981894678251782216) (lf 6107553867) (lf 6107553867)) (node (lf 1080994218402152620) (lf 8707745985290935238668) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3408241) (lf 8707854098070271393852) (lf 3408241) (lf 3408241))) (node (node (lf 130304812884133) (lf 1116985074618368040) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327672045651) (lf 990896932388569124) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443654372) (lf 8560136017098110894116) (lf 16443654372) (lf 16443654372)) (lf 774711499381112872))) (node (node (node (lf 13624270987) (lf 900827140072210486) (lf 13624270987) (lf 13624270987)) (node (lf 136901614297257) (lf 1116988373153251374) (lf 136901614297257) (lf 136901614297257)) (node (lf 1892581) (lf 828752495148040200) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 107764756545596) (lf 8658067553) (lf 8658067553))) (node (node (lf 1548429) (lf 981902379597906006) (lf 1548429) (lf 1548429)) (node (lf 565315) (lf 864793391358541882) (lf 565315) (lf 565315)) (node (lf 132506789404873) (lf 6272631652368769122316) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195205) (lf 7231970454783723536440) (lf 3195205) (lf 3195205))) (node (node (lf 57728185999399) (lf 7600833269868454576168) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315431437) (lf 1117015860944044116) (lf 7315431437) (lf 7315431437)) (node (lf 16040911055) (lf 1044912086343942156) (lf 16040911055) (lf 16040911055)) (node (lf 3187075) (lf 990899676335767620) (lf 3187075) (lf 3187075))) (node (node (lf 131403384971431) (lf 864785690750517292) (lf 131403384971431) (lf 131403384971431)) (node (lf 999917328870719638) (lf 13154902084) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9150697582724241866934) (lf 8117513238520078680100) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1080956280485314600))) (node (node (node (lf 9731956875) (lf 1008908582051905594) (lf 9731956875) (lf 9731956875)) (node (lf 103916399583387) (lf 981890277923356724) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876069) (lf 846770192460890120) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 134153572876356) (lf 3187075) (lf 3187075))) (node (node (lf 1826971) (lf 123156242071648) (lf 1826971) (lf 1826971)) (node (lf 47834058006599) (lf 9150485886046581620800) (lf 47834058006599) (lf 47834058006599)) (node (lf 9150666052579048063144) (lf 8117333081340843999244) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3539279) (lf 8707773031077955321912) (lf 3539279) (lf 3539279))) (node (node (lf 1400875) (lf 963862685005807656) (lf 1400875) (lf 1400875)) (node (lf 13893165199) (lf 1564680) (lf 13893165199) (lf 13893165199)) (node (lf 17248952553) (lf 6936741473815424745508) (lf 17248952553) (lf 17248952553)) (node (lf 109964249595939) (lf 9002956974950468698186) (lf 109964249595939) (lf 109964249595939))) (node (node (lf 133053122240674) (lf 7896044227642150830124) (lf 133053122240674) (lf 133053122240674)) (node (lf 51133398212635) (lf 891817741525762098) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058410315284712) (lf 107763280150566) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 963864889196724268)))) (node (node (node (node (lf 4630618117) (lf 981880387217866798) (lf 4630618117) (lf 4630618117)) (node (lf 93696104730989123407757334) (lf 1116987273641623596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241869909) (lf 1098986074036666436) (lf 6241869909) (lf 6241869909)) (node (lf 68727329235005) (lf 103365502009386) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5570453523) (lf 105564056027200) (lf 5570453523) (lf 5570453523)) (node (lf 68723839311925) (lf 1080981565829988404) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369543845) (lf 846777889042399240) (lf 15369543845) (lf 15369543845)) (node (lf 3309861) (lf 134156257230956) (lf 3309861) (lf 3309861))) (node (node (lf 88255274378863047984037892) (lf 9150404794865009737744) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964745) (lf 963880277192114248) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444023324234301610) (lf 7305757406889440149516) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539297) (lf 7748542341442337062972) (lf 3539297) (lf 3539297))) (node (node (lf 59926403964941) (lf 7600959370658021179432) (lf 59926403964941) (lf 59926403964941)) (node (lf 63228026200147) (lf 1062954524816015372) (lf 63228026200147) (lf 63228026200147)) (node (lf 68727597867093) (lf 7748434241857140441124) (lf 68727597867093) (lf 68727597867093)) (lf 963877532305375248))) (node (node (node (lf 79791760605864921497911300) (lf 123158389325876) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 66524279136309) (lf 837765193840148526) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827023) (lf 738667307118723080) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 120958225186866) (lf 2105535) (lf 2105535))) (node (node (lf 1269899) (lf 1008919577168183374) (lf 1269899) (lf 1269899)) (node (lf 1581121) (lf 900819986669961270) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 108857557303304) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359035) (lf 8560199075189475590194) (lf 3359035) (lf 3359035))) (node (node (lf 100617059360903) (lf 8265105194513416765456) (lf 100617059360903) (lf 100617059360903)) (node (lf 981897982089117834) (lf 981897974504915022) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131957302001836) (lf 8560181039900245147660) (lf 131957302001836) (lf 131957302001836)) (node (lf 3506545) (lf 8707755023276515573828) (lf 3506545) (lf 3506545))) (node (node (lf 1062952877763674276) (lf 9150593959243499175976) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327403610181) (lf 12819152934) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121147447) (lf 7453367401470543560740) (lf 8121147447) (lf 8121147447)) (lf 878301994170105896))) (node (node (node (lf 7453250302387237781643) (lf 1080963977066709046) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16711688377) (lf 100061195714612) (lf 16711688377) (lf 16711688377)) (node (lf 1876131) (lf 945846087204503560) (lf 1876131) (lf 1876131)) (node (lf 8658034753) (lf 12617187388) (lf 8658034753) (lf 8658034753))) (node (node (lf 120958896783500) (lf 1117010366271782998) (lf 120958896783500) (lf 120958896783500)) (node (lf 1630403) (lf 1008908577555513402) (lf 1630403) (lf 1630403)) (node (lf 128108608430249) (lf 7305649320498383061004) (lf 128108608430249) (lf 128108608430249)) (node (lf 3211591) (lf 8117414170323392626744) (lf 3211591) (lf 3211591))) (node (node (lf 57727112224777) (lf 8264916056523206393896) (lf 57727112224777) (lf 57727112224777)) (node (lf 1495254456089526284) (lf 136347764326484) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 1974385) (lf 8707854071681992327180) (lf 1974385) (lf 1974385)) (node (lf 3375485) (lf 8560280149878373056580) (lf 3375485) (lf 3375485))) (node (node (lf 1071961176664260774) (lf 981879282806980652) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53332287348821) (lf 13557555274) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528305946681) (lf 1062939679261392932) (lf 66528305946681) (lf 66528305946681)) (lf 94568939159596))) (node (node (node (lf 11745222795) (lf 900825489529700416) (lf 11745222795) (lf 11745222795)) (node (lf 138001260109995) (lf 109956800512052) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258149) (lf 12616957960) (lf 7047258149) (lf 7047258149)) (node (lf 3482023) (lf 134153707094086) (lf 3482023) (lf 3482023))) (node (node (lf 1826959) (lf 136352529088632) (lf 1826959) (lf 1826959)) (node (lf 98531217821732469624815622) (lf 1008911876090396736) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052578913616040) (lf 101164465455116) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3391829) (lf 1062950674377670712) (lf 3391829) (lf 3391829))) (node (node (lf 96218878664843) (lf 1116985074618105896) (lf 96218878664843) (lf 96218878664843)) (node (lf 16174932169) (lf 107764957872136) (lf 16174932169) (lf 16174932169)) (node (lf 7852679219) (lf 8560054952304818077732) (lf 7852679219) (lf 7852679219)) (node (lf 878296495001272336) (lf 8560280153176907939914) (lf 878296495001272336) (lf 878296495001272336))) (node (node (lf 64325255864371) (lf 864785692092792876) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357961242) (lf 1098983324385181746) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315186360) (lf 127554489745446) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 1080971124496269356))))))
set_option maxRecDepth 524288 in
private def p26813 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x51608981448297044c0a5418f822a063a0f9c11703e507de08b81f6875b0b8c1d643a785c60e9a0a1c11302850c4616f831087bb10f41ee43db887a0f6a1ecc43d07b108be15d822e84670aec11945b980fe16e2340c2b90d0107d608b81f483f3045c0fc4191822a0642189c2df06250c3e16f830e86170b7c185430d85be0c321a0c2e106810d0e170834287570b8c1d543d5887a0f521ebc43d07ad0b3e15b82ce889f10e4227441588761052208c43b0821103e21d840e882710ec2094faf85c23eba83cc2df2101419612c9078a0c71264832504d822a4132239c47320c5424624e8fcaa06f044481b4fdd887a3f727f7c1171fdd3f7e15d8fde9fb3044c7ec508f891e16c2846c0a1015202ac5318aa10b82087a384c71d0e111aee3a786baa117154c2bc412b828a115c0955089805641fc0a35087897612cc2fc5085892e0bca841c0330665076e32781db0201420601984bd062541fe041807f00290bae16b82eaa0fb1174094507b88ca003c0a350798576172c0548232a0ef10c4332844687530b8c1d45075857a01ec7ed5069815641a2063c0c700ee04021ffc0bd0c120e741ff444b8862112a839c3ed07c626ea838c4b309f515362a7854d08e941be15d80a9045d178e218865d205a178c836c7170e9b1d3c3a64d4d86920d5c6a6506b893e04a21d4c597075141a621e85d1060a0f6a833c33306de0c4a832c1b90251418e232800f02910a2615c82889b8337041da83af1b8537066ea83bb1b81418625d84b70c9d07b608781ec945b289c1ce8a2ca0bf069c66c505d85c60ea282dc4a3004e133c82cc04120af1cbc343c7110d0d41560548234a0a7044c25981448dbb01c415985470cc240042b386a98dba1aa2828c07103a50a2e15c828aa09f030406f504d8a3a01740c7504b8ca6168431341e3857a078a166c2b7059904b6088849d025941266768d01033a3432823c47d099d3dae0ef85598ab2155423a4f3d86660dd41894d5f9abe3d641908f3c9abf0c9c18d8f6a9a8f19c41694d33955a2a948128ab09a5b34b46a38d330692357a6a3cd2d1a8e0d1c69b5045864e11f41754d47869a34b66a58d4706a634b2821c6410c6e17fa6fbcdf702b239ca820c0ab07b140fe15c85890b1a0a327b0c34f06963d8281ec2b90b121634143404b821a012c0bd503b822206d409646d98e221b6281cc0f1016940de24f812aa06b045c053814908c607da819c4950b6140c623084630c2d40be22c845b0c2d262e25e898aa05b0fb4223502b856e19c416750298ce20b42813c547056a01c40e850258caa181429384230c5215943b087630e6d408e2a385290ac9408632c82c4a03f10c43308448a03b01a47d2802b0029406e2f685f50c9d1ace3ab86b29b93372424484851ec937266e384811b911b5e6c481511bed0876159821c8c03180436b5019892604a27fbc2af1fed405e16f802d010e0c4a80ac053067d404e36390118eda1aa2807c0ab0169403636e86ec8253044409441478226051a805c0530681262e089898aa0130adc335825305a5401e15b82d2a00b123c2f984f6a0070fec1ff835101d6024a800c5470262074a7ffc05306853ff621881071fee11247fdc6cf0e371c7438d4ff9856609047fbc10705913fd6054825101693fce30480bd04dd3fc615c86130a9a193a7f7c59703ed3fb603d809a9fd7161c23a85c70b693fa623f81208eb300fc342c69b0c031d6434245fd8c0218e42fe4fe782be3a927f2c6770da93f8e06581009fc309dc0804fdf8baa02c4119411f803e04340cb848b023d3f762ea80b107b13f6e2a981e29fab0b847ea4fd98966059c113802f02913f5e05981009fab147402e83409fa7184c14341e1857a07827e8c43f0ab60dea7d2c069022600540658fa49f67045c7d94fcf9f7a04027e6c6350ace1dac36ec76d0e6919de33b86dc9f97044409546e98e7a1ba27e1c2dd1f851a9e3ab86a69f9302ac080472d89460bf233cc6790e59114e26784530b513f1e742834d1d291b7e33c86de9f8b127c7e042f189220b7419882f09f87126c17941dd857a0772351c7570d453f06088812c9f7f1c64347c73d0d1d14fe05780148a7714fc22c853a815b02b400a4fbd814e0052168c2b705a13eee0388094957714bc032835e931700cc0a44681854e0b42163c2af058d19fe2a38661086601c408284490e261c64340867f0e161a3c39d840101260d442b245b98c7e18ec0bf81e08b6716e422d85b29307260c124823b048e262a4c1c983157608f44cd4983847e092c4c14fb999da06947144fb799b2364c0cf8d74926f0a5c5694933927624dc1f389329f6b3ed41d783bb1dcd3ed677483b51df13ece2c681f69deb03c406f4ee59dca3bac1a58ef49dcb0d3c1aa8ee49f6302a405a4faf817e030c1a14ef79f5e3bdc1ab8ee49f5f0d441a58eee9f5b0d5c7874eab81e6037a65fc319064e0c8c65f4ea58212047a6ccc11308c607c40a54d979b2e3a946cc8dbb03fa3aaa6cbcd97041207ec1038da69f533ea410482071b293eae31f863701820a226ccc1ff04163662793cd87040a38e2770c2e105ba3c6c79383471e713a967708d979d4a080c1068d969d4b36c41008ea49f5336141068e549dc336a475082051dc13e9e0158fa5805e04027d1c1a7033a33b27d0c19d034635d27cfc1070589) (q (ReplayFast.packedGroup 6 0x29ec888c1072129443e29384290cc20a3c15582a713c629b430390e1213e18a407089170ebe1afc13881791472035c7f6509f8cc2427c840455583ba078c2aa818ea21b1a8436d510b9f7e112a884d0110d15441e3048337080144160568234a20701bc04d510180ea0db287fc66f21b543f630a8414a1f714cc23a50f987ca43de17b85c1014a0f3287ac0a90465430e2a290c2a1e701cc1b683210acd43c603890ef858e433404942d3856e096c16950ed82fa0782875d0bd0ac9436e12d90068ecb436c554876514f6041c55890e9851e10a484a50e7817a10023b2d0db15522ac41478765122e041415582a721cb278c53690e38c0e438632b84290a5e431e84f84488ecb436c55486570eca0a3c21482ab054e278c536852f0c0e18a43b3875f0e361afc22480e104e205dc0bc90c6a1bf12cc0a350dd892e0bb286dc76521b319b406d844ea1af126409450d38186104a868c0eb219f15141b55099897a0c427fcc60508011d963b29099155a2aa431d8651051e2ac433985270852433c224908101c2245c15582a713c629b43038ffd0c5228e43af807b03c21afc7fc50cf851e434284cc7650ca22ab44bf828f0ce22ac453d85272132245c08182c70d9a1cec2b18565098e1514543837d151942664bf8aad0eca19443388a7b1562149c147838b150e131c2b187410da20b0c11c9098a1731b143b350978a8a2a327fec6070ec6151c0bc873520221afc85c81d08ad3032430a84128ac715a431685628ecb25fc5568765150e131c1478ab10caa149c2b4873f0e6e1c6c3998ffd155210a42248629020e181c53d82a714d93ff63b28a8712fe2ab42638ab10a4e19542b487370e660a3c7fe853b212e18a431890d31a653ff632a828f055229b430390970c511d96556897f1ffa2aa45588661051e149c21490d10892420407280e101ce041c48b8a7b05560a9c7fa89e314da298c30386290ebe1d9480886bf0e76433c80082710aca28e40bb854103c1434638a87190e661cec86850d58cc60b1a7fec28f1ff9434e2168e96a1a318a43188564a19f01bc03d8a390a8e05e40e850cd8d221b3a865c07b03c1432633282c6a18f28e4862c07b215942563329094a18701cc1b550c18e76159a85fc54505ee0db285ec6d10e8142ee7f68a38a17303ac13850b783c2156c54650b58a8a159a859c44921631c6c39f50af8dda1a2a856c55303c142ae2ad81e0a153152c0e950a7836a049a852c49105d9428e04a90a1a08a159a84fc629213b1ccc38a509b82b236426a3c2b71a8d42661208fb114c5425e20b844ea12b0b1c7ddcfbb0d9d424e2498fcaa113394c723835719fd419e3938712a0bf030c552505b8cf61a5282ac48d09ed3ff6227837d071210b47fe505181261594822c6930e8140d618083daa05b36242438d94a047310c646819f18e940866858e9b033e389a801c55303bd3ff65468aad0a8a34ca7fcc17704e13fa62cb81f89f771c6c2244f9f8c4e120431444338866400a0edc2bd03b53dae17090669ec3125429a445388f6114a33fc41b0cfd178e1f685e28ee70aec82a4771857a3daa3b7c32120b51db608990888ed7197481647638caa408a3b0c2af1ff9031e21d80c687ff10cc1ff475d86a23d823adc01b20891d5e0d1905e8e9f0ad4828473d815240d2396c2af20410b4e33682d28e3b0b64396471182123fa2387c6651ff10b2615782c883a30ad40e8417b821a05ea369c1031f751126218844885ff0b6417f421f8566087a09cc10b0271074e15a81d2839f0ad40e7421b8566086a136c2b104d904860848120823b042408e41238212048a0f7c10f03dd0e8e1578f9e858b0abc16242c3855e0b0a160c2af05810b6e16d83a285f70b6417d42fd85b20bf21d0c2db07410ff621983fc880310cc200436b886e0daa1fdc43307f519f6369867c8da31b4c36846bd8da61af2358c6d30d611a4e369869281df1c7407746eb8e3a1baa37ac71d0de91b1638e870e8d231c7434840098d8a0022350c6c50d411a2636286888cf71c4433d46fd8e221bf239dc73d0e751bce39e86f28d5b1cf435646b78e9e1ada382c74f0e091cce3b187608e1b1d8c38646ff8ec61bfa373c7630dcd1b063b186c08e4f1db4393470b8eda1c2a380c76d0e011bb63b686ec8d7f1db435f46b98eda1ae22e1c7330b851d1639987448e431d5c39046758eae19d237cc7570df118d63b786348e931dcc31a47298ee218d2393c76b0c69182e3ae860a8e4b1d6c30545c38e92170a22ac72508a91c8e39184548e431c8422a46978e52115234ac72708a903be34a80ee8cfb1a5c07740098cfa002233dc67b001119d633a800884df0ac41374271856209c21e5c43507950f3e21a83ce879b10d41e64369886e0da21b3c43706cd0db621b836c888f10c422344438862110a222c4310889421616e9084a0ef041c83b5041887a4102840c105203d3fde3328ff68097142c025501585c240527ffc2e11ffd3fce1588ff2a0170b848054fdb857a3f6a7e9c2b91fa5077e15e81de83cb0af40f241278222049a1bdc43f06f5062608a8188831b04540c6418b822a062a177c2dd05dd0bce16e82f285db0b74176434585c20d1219fc2e1067d0cf6170833c84630aec1184235857608d211bc2bb046d0a3615c828c850f0ae4143428585720a120a4c1130291) (ReplayFast.packedGroup 6 0x29ec33180b901ce0e1454680bb00ea1bbc03584a9209e3f3a377caad01761152354c0e7017640a2345c06b0135039e554868b020e29ec15b80e701ca2ab433080b901760b34168825104b62ac431d863d14c625fc29386a9147201ec0f1911513c614ec732829b14da03047d5873d02011aa62a390010d521592345caad15521a2c53d80bb0dde115622a89e28ddf02e45568aa90d1629ec03591230dde42ea3b1c0bf00291bbe05c806b2206151c33084490ec21c4c38c90110e76159c260823903a604bc892468b8172198405d82cd156210a429384490e321cec2b285630a8a2a341c09133150d160605583da845708ac0fb45258e1a1bba254c547085a2a9455891410a4e1bb439a856481a7130419940b9922e1d8c06980b913c612a43368383151a019403980930d1a1b9c292844e8a5b196415082d28a4b105c2168aa515620cdc55d44a98172278c05d80d3205229ec5568455956214ec29582a11cc910ce32c829521dd02e6069868b07062a341c48a870cda245c05c844e842b342468183471a0902e605d902914f61d8c42588471092211420b842d154a2a645588659042a28e47d28a6d052a02e210ac6590a9601cc21b82af1092211420b842d154a2a643029141066e0b9c37786f70de61b9c38686930d621b4431a835b08661d3c164821509521604292852d073a1152345c0d3122e02ec8148a7b155a1d8c345905f1562198c3b180bb211a149c84b912914da0a548778e6500e606cc85b509780de021c84b9050a11b02ec42588471a023e94893505f922e1d8c3458aad0176034c8148a7b1096211c0308fa51f9f29b455886630176149c30382950dd6105c211905e9f4b41fc89440d381762aa4846911f14f6034c4f18fa5156210a41508e609f4b245c4f180bb223e29ec3b18417212a073e1508ab081a744d455480bb211a447c53d8665122e1d8c42581cf00d2034c8918be517ce112438c868f0126446c0378a391f4a3f6a069ca7b0cca212c423841701a6112438c868f0126446c037807314722a3415e843f1f9d073e89a8aa9017642346809139039e451451c5135922e44d403080bb211a447c53d8aa9122e1d8c8a18a390aa6452475590ed14da2ac421482951cc1452655480bb223e29ec20b9095228b45145585147869639d28a2c0bb223e29ec14a8a6d018205f41458615085d450e55880bb00c2073c554908d223e29ec2148e61052a413c53641cf839e2ac20e8c5cd0c9d073e48b876300e22aa405d908d223e29ec332841708921c6434780950e2640443b08239212a0a5453680c103a215cc2178615051605dc0d681cf02ea05544bf5141866e44fe2a5836a83a30ae411c80bb1096211c0e181c702ee061489b81cf03a22a3409781550a8210fc4bf812502e615dc26c84750c1e0a2489dc5910c9d44de2a581d0a11b245c3b1868b226e42341cb855b010e078489d913d80a201b289dcaad13c614ac29d8d0ca273448c6845137922e423489ac06513c544ce263825b12fd423648b87630d162ab455483970ab6021c0f090ed030229b48468ab0a263133c84fc6790d35423615880870ab6078c15e80bb0852149c3039081213e1c5c14a86bb14f60b3412d8239025e10fc128908d131604047d7837aa25f1b3c38d844aa25303047e447638176040c0828a7b20522aa2345c917147201c455680bb0ec640a453d86632252278c8978093224243c4345819d2022409a897c065122d44a655680bb14721d8c8148a7b0cc6245c89491210a4e2ac2894ca3900c244a4558512da25a0d541a78e6aa25b39c41a58e82a257146c0c85129955a02ec3b1902914f6198c2a3891700e2149c2b2873f0e6a1d0434890110da20254813874f058e0b240aa8177052a25fc0e181bd14da049406085350c260a2a893c29514d91d8e55689170ec62aa2892c15702e625fa891c42515311d8e3308ab10ec6018429391208ec72ac433080bb224a420438c91230e761d8c4f151258176105c20e905fa0be037a891c5470e261c64808873b204e15940bb852103854486038854720a1447e33782d0a23b1854145511b80e2024a874c17d0c6e18ec14580f321d93f260be90ed0c860a2a699c513031502ee05d8ab08ecb10f47e440bb817634cc1c78aa90eca29ec872c10721d1170e06e809a88ab170c22a47659a6643fc3b24f9f8cb21baa05dc91701764392375c2c7073f18a417cc7330d9102ee699866d0176113a169c10300ca43ba05dcd3307062a341c48a8705a629ec081828f1092211420b842d15622a9454c865901730b1c17383370c0a01cc36786c90d8a1bd4375873308020fec1b5836906ba3e7c05d80b9073e152425382f900c6416a169c76505a634ca872c91715524394558511982f209c2872d0e514f6041487450e5820a0a3c15582a721ca2ac288ac06b1fd9443e38283cc9a672ab46998a7b0cc6445448b910f051e2ac429391190aca1cfc3a086f50da2435416180e50472403c55090bf87160e1454390bf151944665569115122e443c2a28385151934ce88a8917221e2ab41478671070a2a342a28d33222f10b42275115955a0a3c55886550a4e445453d810321aa1b2436687330e761594318862908562a6288acaad1562149c88786710556278c29d80651a1a037422751138ce2436a887cab115522ab41478429221e))) (q (q (ReplayFast.packedGroup 6 0x47c0a6815f028605145d68baf1776008c005846108c6128416b832703222e94283834917620d041b1871d0dbe2e44391411f823e30dc5ed411f823e2eb45dd83491762128c16c810f0dfa2e9428387110d2a15ec5c8c58517660d4c5db840388060eaa388c01b0642140601391a2823f0c840138019023e306c34287111d4a080460581a501ae2e6208ec0190642009c08e411f80320c840138501023e0d5c5cf87111d4a08040cc8bc701ae2e425cfc321173b009c342411f80320c840138bcb0d0a1c4408f8201173e035c60a4505804e465a280c4a305b2043c15c82bd0a0a1bf4615834b173e4624028819303223a9428084690d3219dc39082ff0b0a0f1482e8c308dfb0ae415e850b8a3a01740c8450586ae0d24282805100ba2e72282c2b9057a064428e8bde823b1b6c344804082132efc61b82b905760af4179845708ee116422d849f0922126c24b814502960534011800b032207d408e82ef062a04246138c3b17fe2ef461e8bcd05b2128c08780190a0e066475286990cee1c8417f8585078a41746194109862a0ae415d81f5057a06442828bf717522fec5e28bfd05b2128c08480190a0e066475286990cee1c8417f857d17f1141618a82b9057607d407d8649021e15fc28283db20ba1bf4285917907663082285c5db05720af40c884a3233e133c5d2850b0e551bf62bf8c25177230bc00c8205078e0ecc04f81210dfa0b6a282cc23186a0b642bf810f062a0ae415e81910946469c33b87210a161c745e583630a0a0d045e451a78d322ed400c82050e21142e25182d90cee1c8438e850b0a0e0d8c1a08c2a823b2e3c5c68b8117162dcc5ba8b790a0e0b642518109033215fc10287210d3204728d2c6851d49468e3438040a343141c390519f80321dba8bccc25175e2fdc61380190afe08142ed85ab22f21c428cdc0fb05760af48cd9052a33b058c7e5519b82ce02d2898c47f22621c4233fc0bd0c1219fa8ccc489040a0482342c68500811bf637e869ea32f1a0c0204bf9878a41745fc4c3785760af4604c4bd0066052a601cc03181230dc2ee8c34981317842ef8c3a9807300c60385db1811465627685f6a32711848c8c00b0295463e2888ffea31b0dbc7ea518b8a2214d23a4c6b10e91462615c82bd230134ce15c82bd1a65461e2c681f4a30b12640dc8fc0a307162c2db518180a206228bfc3210946009c17f517d8c7e19242ff50478632128c823517b89620c428bcc7450d3945de8b98262a2eb03ec05a51738c7e19242fb51718a8e15928b7c29f0e590ac615886070e4d29a68b78a71052a29a28b7c299053e2b428b6c295014a17040f4823b043a1cb435c86c6a2d7198c877c10321dd44368868ea4a2d3045408981dea2cf199c2778578a277165489d421b8b7e07a411f821aa2cb181c31449e3802a41fc4f151638156113c31c83daa27f01d489f51618c72191c2bc47078e361b1422480e108011c0603987070e021bcc389836d0c5a452a8afc01902b61224105915d8082456e3428120a2b3032430a8410954b195c55251578cd217ea8aac07700f200528a9c669089d433686682c8a2a3174c11b514f8cae1074224514d85560b42073c10501cd452e082844aa2931704052821ea2670974899514583c6155431d8680a2871aec361513982b6364289ac48b05d544ce3359006a25331f4728815f1b09449e02881150029449668581a51b21448e67f81a51b093e768918f070bbe3e72891c5db0bc23c2a2f1c59f0bc542d626290b4a23b363474881a51a0d443e05883dca207181454c50e98b7a179a7a3cd2d0eba3d1c1ab8f80a1933dec6ac834b1eb5431e69685270eba3e02572c6070c0a2b92375c6590c0a108c37550bf857203040804d9981820a2a115cd99045542ee0cb8ba6a16f361c68081971c3d29b60528a6ca15f07cc6cb427182f20a4c30480bd219209c436086c8a157014484bc5130319409e08390c8923f08ec48f44ff8206409c33190110d8e0b2227ec4fd08ae13fa846cfbf0125417e06b8d08a003020c09f81e294f7156c53d4ff38ce2113a7e7c51b031d3e9624f82f295cf18143144abb840a323a558c6f30e312ab60f48ff2955302c41ed4aa5888e2a8684e86268d7b1af43a44a998cae431a546d07f03c5103e17182e1081d2a1e0f48e3894f7021c0f14a6d8b820872531d10f0de128e68578094922f181c3028ae6849f093c80386390c76245a4f1c17f03c125fe0559034922f04ec0f180f9046902ee15280ba9097021c85548498c260614145484789720c42422c0c3085a037a39ecfbd01691bbe24c8fc08d533efc88d44a98e1a1c5222ac6c50801073e128902a81cf01cc04940bba1d20b4205cc0b901ce0e3c55480bb223e29ec08380e70176447c53d845513c6073c05c80e7071e2aa4891909488ab02e4073838f155202ec88f8a7b0cca01ac8918449212a1c4c80886ed217602e40738387151a02ec03a9141226e2a940bb80c315620a5488e8a6c81cf2ab43548a7b0cc602e40738385151a151422a80e50dde1bb439a85650a56278c03584a901351bbe0728aad0172039c1c28a8d0a8a42fc1b6836b15420bd419a833701562a941ed80c3085a190420944a981763aac03d84a91471115655686a914f602ec22a80b90dde28e403d86a914f62ab405d806b22523f3a377caad0d52) (ReplayFast.packedGroup 6 0xcdc7c051ad8c76191c2fb51ab87e246a660c844aa34f16fc2f451a38a4e25928d0c07b03b927ee39d856093e727cc14f829113f527ce4f98299140d467e69083491a39466e8cd8dbf06a233728cdc357069233828c3c34b1a5140762d385a514653e0e079809a9ac73d947c1834b1ac527164b0852f1389278e089901c88ab196422a476ba2d2278a222c41908891a7e329876a823b1a7c08e5103883a440a115c02f045544968928e9a9ffb0a6c7fe50f1820643c28a0c3bf230d443e256910e9877041461d4bc5894a2f12883c075228102f605e9106a237040c88d5095820a4252612c66f200d1d6e00c8c2485af0b5c3ad43a38cca0e8a855c1b32155465e08b811523270ab48c7c0c10519461e243832505d5460e2aa818895531754554476b87da1daa8bcc5bf04394576028804d03c144e62248ab106d944de0618410a25b00c4186510f8a1a123423a510b8c9a191c21e80af07b643ce0168100a183058489c436980e60da284cc079020142368488fcb09261c7282dc0f701ea411e89d81f89fcf3f9c1a983491e453f9e78a834d1e1d083e0f4820e987b151403986cf0d9a1a4437a873b21e6025261dc071211a42023b0c6650ec130e629486550ac930de039854506d930d6028818e986719ac5e644558846181457386eb0ece038422a4bc18a8a301a222c3df07fe12a4222463d82c62fe207fcfc317820bd426080ff0666130431e4bdd935e0f9c4d94bc1887a10fc5ee907917811a1600c8684982f11a422d853c97cf01440c640ff81fe2e5660b8be681ff03fc5ca8c330876463c5f04c339f860d1c5ec4c318d121b8a615c22103e918f6325863d087210fc2bc8390821b043423c91a0984f07dc1464bef97c20d345f740ff984e2fd407f45238a46132a07fc0610c7a192c2bc80ff087210fc6154c2f8b4a2d72615c09b072d309e6138bef210a2f641a58be0984f0d445f04c2588fe3f9a611c47f1d493086289818e983f041c33282c91ff641da60dd10b0129306683685e88db3115c36c4c17887210ec217434580ba14741a24c158b1a07e2609c43b087e0cf4608c45905e518b63168448981f01d489b4c0d871a4372605c6630a8a040c600cc010591301e3309081180b42c42b34c038cc60b0a600d0c10d992ffe17c862697fb115c1764bfb89323f2a5fcc1b721ad2fde0db86ee97eb10ec21f8bf38a220cf25edc61501920a2a10ad12d04292f3612f900682db044c088816c979700cc84c476b8862109c2cf876b179341b42f34bc78cce17fa5e2c32308fa17840ab84ce977f065c63c4bbd8ae614d4230850f0a1a406c0954bbb89620c3a091c20d0342048a5dcc513036214f25dbc51106812ed62d4852709952ece28e8342976310bc5d7c0c308292eb62518321004e0bf25d4c22102912e962518321099d2e8e11081f6973f02ac1eb4b998baa443a5cbc45908ae0dbc187813580160d02099c183018a0a12085c10b026604d482d41ef892a16da002c00503dd2e4614a89d6971f12548c14b8d8da21d52219c10308652e2e0d591889713002c0364b8782a204825c2c2b9056e01ac156412b891a04aa5c1c10902a22dda5c0c03f16ff415c2664b7989461332084cbbf233604225bac1c7037a144c0c8412b8ae613d2084cbbf021204ac0b191748e5f1404397412b82260aec15e812a8db3118429e410f85720aec15e818b23260622084c109021e1a7e34f847f08fa2eb234fcc1909162ee2087c109021e2efa343c4610a6916162348534823f0904564410f821e047431f8649023e1a1c34f85850bfd1a7e08e80b9177216145d585e117691a1e5dc8bbd22e602e42ed8bb4823f043c08e8c370c7e19245bc811f184a309c2fb8c370172176c611411f85760af415b8b750d0e30ec8b9811f029a050c13180231716301c18d915e823f0084090869f0db2047c17583bf18691a1e31f864916fe17dc18c802105760adc05c8263029a048434f86870d2e2e3c2ed8b8696ff18fc32485f9180602e25bcc10f092a2e0424a82bb057a16dc0ba846302892dd660c8b7f02be00641908711804e457237ec4690b610476322811d175a2fd437e81fd183e1614600411d823a2e9a2c2c4951701047615c82b70e22161410081fd16ea2de424a811d055a06ec06d8b81180a0d545cb4b8185760af42db85b308c609840a2411d804230dc6098c0d063230445be811d05d60ec42db858b181d2de660b80db01ae30e41aa8ba296eb0aec15e814d028a115c23185b71876057c5c745858c8a30dc5ff858517f62dd40af8b7896eb2e040108b751d492e0615c82b7032634cc5e28195055a2fca5bac69b0cf2411c2ec85b28e3b0aec15b91768e2319141028bce8dfb2eb41028bf4821f043c34a4697804e010234acbcf0c8b0ae415d81f28b0b0ae415d8bf7230e309a087c10f17d115ee02881908a3f03740df411f862e30d2087c11f0d2a2dfc5c6834917061bf4087850716e9043e1a48b83021e15ec2c28b8506a6100c5c4410f8692008416b8645021e0ae439186970dbe1a84388814d1d4a064c0cc851f209a2dd2388cc3705760af40a181450046002c2308b8117060d0418c83630e39191661b84a31701147e32282b90c9a0aec15e81930e22118428f814b00160622388c2b9057a064c0cc818b17851a565b9811f821e30dc15c82bb057a)) (q (ReplayFast.packedGroup 6 0x66c66e4c579ae205646f44c4f82b631a20aec16102ba318c627815718ad0576635815d029e31ba635cc6b194905866b4816102aa056c6b74d699c1235a40ac8dac9c13057c0a88e0898d7054c635509b894a054c898502da05a12242458e769c1715fc2d64dff9c4a06647484cb19b6e322c6588c529b6f36dc84d8d649b6f057c0a88dfe9ad7322c0ae8c529963057c0a98c6898db35ac6588c5902a631b26b5ce0b1b6e05646b54e0b82a2057c7054c75991a314c0cc8c74a4b7321c6fd925982a2363292bce791cde0c6c643525587d20fbc46452539cf2321c1908e8ea4a3321c74781591bf52cb61f18b2ca49f389c73181951b2148866438d8d02be3a3a7c6c9a9134a0f9c4d14c41a4420fa41f889ba987f31040cc8c3e9c6b065c71a4bbf989a2efc6324f659f1a3d6c7b283b31ea53e3692783b1077e3e32927cf9907723e1a2cbc597075538a62418dc89b7338a46dc4cbf999a32fc8e0cc8b064a39ca7d0cfa11b2132fe1948cbf19013e8671381991d35388e6c581991c4538a67d08e29032a364a7d1ce1f033e3992717c19b1f4638a26dcce1f1cca06646c34d299a5238bc0cb8db8980b47042618c04a49b130c2b3524b8cc60b22924cd071cde0d2c74052478cc61592897d12f1fed49167268e8f0bba3a4a921d01103a53fee083866508963fec813524185be0b7419950b9884642e28d4c45b03f11ade35b820ea2f310a42244f4783ee11bc7de4d2d863634c21b8c0f101f2017c7de426f8a2a0dc419e40e9a2f203a41374aa58b3e0fb42138aa48ebb34b47a3875d06b20d547a550b98cb20a5405e90b922c943a608a8111037900a601481389e2f10b48694b158cbe2c52656cf1719592e365c690e89f77143429a4abd94fa08fc55e4925820e112a48fc1070cca3eea047c08f0891244632e85bd07ce46a2487c90f12222492487c91f0492090c487491f923e02e28dcc5bf048646e289cc657227148fe2d085a5127948f608291aaa373197c8dc523b860600d258ac653162935261a383551a9148e60c1805ea46f197c1624f219a4a3c841a58f12a46b149c7cd46bd896a0c4a21ac4350d793cbe03c80349e2f3c5c191832919513c5e78b8325196132b67978f13064e32b2914c457245148ce1548190a463045408881c0a43f0924561521da43a487c1f483e315dd3cf679e84b5066548be0e1922d85120642915cb1307ca2c32914c4590ab9489e8aa846f03ed48962d38d62a2b714541a0404f809e013408041d78c9a192c0eb81d922b53f86326864b242a47ac7f043cd805a0c3a076c5bd05ee03b41e6522383d229b2910c9bf07ca26f2858c0590201357e8588d5ea43f2bdc1f08b02a43b2c3457883ef15f52f261f68bc8a43707e411b5219822a045c44791cd10d1485e0508236a42b145c0c545558016020c2aa47ef871e257a3f6c7ef0fda11d2909d1070dea1b3a558c2f71562112a256c4ad09f12ac65589100a4230034187520f822605ba906c0a904aa02d22ccc113022205aa1d2c3a50b31482e23184690ab9482605380b48ea3196c2d085270ea21792903c113022e08c2902c51717cd480e7f48fdc85cb0b9419952018a1a14e28c3cf25230e3c628fbd1f7141a284c1f18a0aa3ff0b8c16f83d4900720044018474a34f090c8d351fd8152096405a51fb849225328fcd1f9145e0f9451351f987e20fa451251f7a3ee0fa41f08a1ea3ef286c1f78a26a3eb045408991a0a3e709540a551ef8cae47ba8f8c0890201179e2d0865d0bcd2f2632e85a5084a2f227ddc429053e3eec39651ef8852110a38bc5a50b4226e22f3c4430e2e1c543a687330bce18bc82551ed87560f528f5c055031947a659e8b290b4a2a22292c0bd0a4a441a1b6d10713bd029603a80a506d9478e8f18a5723cf169c05c51e58b42167c4ba51e38b42167c51b426d8c0e09b2315c42b0b4e18aa8f0c3370c0a1c1e57387070ecd0db617b85c106d9477e2d08970a3bb2f9c0c6805501352f265e484428d7b181c35e51db8cba112a8ecc0b1046d0f2e05283caa36f46dc2aa46bd8566170435e914894c7318c1028c9a86db298c1b651d78cca3eec1d151c18cc2112a6afc6610885087e35d821e81db03b41b64ccd9abe33328add1c1020100f68ad803c807f009c01f8b789f7f10a45104ef79dee346468883491a251d6600c875b0642009c3ac4235816208d2047cfbf011d333e06081f7051133067b68ccf19820c5c65e4f6d9eda3cfc18f8f5a9edb0c6c1928f6ca3ab41e480b81dc92370c3c04181dc9223246c11f8910a3a700bc0a451d180a601b28e7cfe9046d374e6e38ce90696374a8d5c65d23554736064828c967714bc59d51cb8066051a6e1c02f1b8546de03f91b6985f16846174ccd999a32fc65c51c181e647040ee51c98c76191c2ff51c78ca616842f351c59fb204028ddd1bb13de08ec5024dc3844e05226dec5271429316e6e18dbd18b60c5c62e4dbd863e0c946de51c386a20daa8d9c107236546f636586bb2291370e6308dc30636372a3a5c957237a2552071c74b0eaa1ae4368821f01c60b128e0c27700b215528dfc277031d46f617b895aa37708fc12489e6a373041c8d551b780a207724fdc10707e246ca3a8c9fb0ea146d607c809aa367199489783a2807f415c01f51b18bba3e628d7c9dd1442168450f4f818846) (ReplayFast.packedGroup 6 0x33c67ee898a846b2aa45de8234974b0af433685530c9d1c362e582328d4733c47188dc7032e34da140c0a90576193c11b828120b502962a580a483db09040988df2827312941098157099e1cac35186b30272000c0f646c3878e45fa35fc49723151ad61c9807f0729083e23f815f0eb6427c5d240e9847e07a430385a101d21ad410746b98cde15e2074c6b90d7e03a235bc6b70d851c0e3868702a57f11a42db52378c4e0be491b52bd8cd216ca95dc6392081162e2c4858b226d4ae6064861505114ace12f82cea06b172481a527d85c21254959432d865a0bb21cfc39f058943f693e84748c23032487e460d8c1a184423a52b780b60d0a95ac4af0b9a11d2959c51108e9433633390cca56319dc8bf52af8b924102203c40707560e9c2e68580a55b1a6495646e38dc619dc35092ad8e561d6c2958b78a51b124c7e051d7820e475a2c2c4950b0a40ca936c2bb0b96193a87dc53121f52ece02e8bb2a3bf0e1c03d8fdb177300cc5dc50db89c2135423a4fa7802201b231ecfa7029501fe33790db0aa619bc03f908b0706351c8148389251a18f40d881df03c2020c5dc825f21ba32fc8f44bb9897a0c3a31ecd4704a219bc03f908b0aa61b641c18d47205218f41c4928d08720adc95192ad1fb6077c1e68bb9092e32c495791df24da3332957c25f1a8d4ab60a48dc3010604040f0827718414aae2e883da9f9f09e47e751df9352477c4d5526da4da1c5c1f78974a53b154c7ed929d03bd4a46230845909f501fe9558ff320524a9c2a98d47071210e433782b701aa10b48e2807f2522077c956818ea523059c0ea9290a55b19bc15b846108b2146c80d90db09f54aae1539028a5530c5c64152a78cde4532948c4b3056e07849488083205e0524114864ea3d347a48f38a7f0b422c9a952d2a511aa23fc2d2884ea54b479c46985a1106d47168e28fdaa547002c03f81491fb5479e2cf91e6a543164c2c7864ea53f2edc7ea807f03c118f62a9863d09322ee40ef529d80fe063a94bc16920314a562598148a523077c0f0802b02ce12cc949825302914a36948928d1fe54a461c490291a8e154c21c866f056e0e0c94a81df03c200ac07980f900fe2edc94b9291253a161c2d89133253605222c3c5890b0e193a94ec43904a608a42d8858903b54a6e23185b6a5234a5c74482ed25214a661a58d0ea52b0e0c8148fd5252a4a5e24a84971d124a4673b834706964a4474c5295977240a2949c16720e14a368148d470cde422c1c4928f251a4a4606e8d0ea51f17cc2d9528da14a3a7c1ab8e76971b040c32f8b8d0591127624e85b69543195c21385a70c0e2a8422150a980ea42a2945c54b02621d3a944c48d09e944be083912ea50f171c2e28474a50b15142b240958206025277ccef91e020ee47744fb78baa3eda941c2590ee543362e485f6843b13b45e34095a19a02520f5c1eb04394a0619c837aa4ff18cc2b3527d80220d0a022cbe517a60eec49b40438b920f6a000c0450002010a93dc469075549e68e08c871d1e0c9c73752779d263a641dd8e76a3834704194832319013e362a28f8ca2b7456c4d052758972193a939c67122991c5e38b926ca4cb29a49325271893e0bb2931c3e924c549be15e907f0ec60402936c0b9136e169c4e3526b82260792934c1031ad1499e14c829f15a50b1e08182c6a4cb2be41488adca49b196c926442188420e747c54749886e0ad42a5874903a5498e2a2865b0986159c39c873f0e0a1bd40764937926e498c4ee829113e9498e14e829314d524de4ff893714e548462339210a4c3497492fc9d913fa0a7c50a525da4ba29c41508a88a4bb0a741518af8a40711a40fb51dd87c2234a8e7c4630799472e22b84610a6d3d1e08b80a91e8d2e464ea8b9113c9456e4db84c31369450628c833ca203143c29b50eb8c8618dc2bc4fb9a4063f7a602c65b18093ede0588aa91fba2ef48e74f978c6e19042fb4beb815208da07fc0ff17d53e3633190eb05853dbe24684610a1e406c27b4561866e151432a8527084618142b0873f0d8a1bd420080eb81d60daa79ecf9706423dba71ac4970a69131e26385629c5339cc685834b1d0909c608382709bd314847144b158cba2c526d6c54b220135e600d9140846b175411a4bbd897a472a59cc48d17792cc69208f3c965b394472383191c912c8e5918b2d16720f7c5984ac39b5a2b0c122824d156531066208f8c95872b0c1208af699b7156c1708cdb22b535867ab8d5506963de22f0d2450bbe178474e4d2998e234a2669cfb719a63ee40cb8d0c965b2c8c1f68b2c96472c8c59383e7163d33c667881a5033e35e2678ccf10332337266bc8dd11d60e744684c7199ae31c2677cde91c6a358266dc0110ab1335e0d3819d0346335a638cc7119b606646774c71834a31c2898cd8d1d1e054c6fd50bd891a14e2631cc63032a068467850b38486261a70cc241049a2b32584cb0907d22c4a25bc4b70289382633090b30ac936b64c989a904862612634cc69249535de63e8e5102b237ca6b8c9fd0ec2283a6b7c09b00f64772669cfb703323ee2638c19f034e35da61fcc3f033e06946284c5798ae38646f4815119a5315e62b8c6502a631c262bc15f18ad15768da80b486eb12d41ba855c9ad331a486a4c6f9ca2391c1938c7c98d713242638b5a98d342f49234c639af2)))) (q (q (q (ReplayFast.packedGroup 6 0x22442b0877505ba0b841718baf11422224301865708921c4c38a86ed0e660da41b584a70a920ba41ab8e6a85d3157c16a82e105c60d6c31182e705d20ee42cf859d0e423dd4395857309963dca372ce8308820fce1f9842e8c5b1b9437486ed0e3218b41b54e839da22214170840f1122106c19b8e828f8b103c448456585c60fc41f2889d255e22322b0ced1072a3bc42b087c51da2221444c85450f223e547e8873f0aca149c4504fd180e61bd4867833711223eae216840e9f2b196c44e8f8589e64902602c3f11809158676888850f22158444c88a10caa0b74170905b0a4e32f4663928506961cfc34880908ac322644508791029a3b4444282dd05be00ec4408ef10666130496185610cd2445c4484ef19da20e5a773c5bb0b7a16044464ed18ab63b42770c86b0c0a1844448470185ee43e41f287009da30b7c170808706f53b2e75880b70cff21bc33f8ec305ba0b8c7604ec388de11742db4ec19f0a3d5c1dc8f929d7f0b7c1718b9e90df0b8c1f583ef07c223d495788da8cff103c212841f11cd103e061840e816f0b7417080b7042912a682d827185ba0b843ae40b79d7e030c46580c110de03cc05b845d002611ac16e82e11d862334760888909521e6c03587f5031e106c14982711fce3cdc40e90ad0a7112a633281070c1219fc25488ba8cff0b7c170837b0ab6154440e867f11a13b0688f8ec09d93039c8848c0e9d83234475f80f31d921e6c76188cd018221bc06188cb05be0b841cb867f1d813b2676188cd1d7e030c465845d08d6447c03588d10fea14e4295841b1d2d3b0e75f80c110de11742358ec3071e01ac46887f50a723b2429582931cc93b0e75f8061018221bc079879b205222248a988d30cbe3b0c14a88d49d8743bc16f82e100e201cc7614ec9a0522222763c0871fa13b167d582d09d7f3afc41b4ec391763b067e8881c9d7f037c237845d0b6e235420788cb1d7e0a7c444911f0846416c468927f0a4e4a947cd4ebf88de11742db8ebf119a454c9528ee09d7f11bc22e85b711aa103c46582dd05c2107479c92a51d7e3f9c79b4ebf8cae10743028521230a18a46da876904161b441d1927f111136861068da09c13149c7044ebd92a63aee8fd89629ba7466c6e94eb78cde09448034eb3a5420eaa758c66d089d3aa61f88249236538be128906e9c5718e43b94da7818a48e26cfc98d216226aa6cec29522c930a61aa834b1851366e21484251371353e286850f0c9d33c602791f08d0f115c3434c31891630c2103c20b040e3cca64dc639200d32662ac84750a26078237ec4590df90b2e7e782cb0c9d3256061861699270aac1664c31804244341754bb59bba17746f04a6da3623e524dec3ed07be26f23abcee707663bc2391cd590762354237dcd531a9e0ee46ad46f98a360a22371c12d0bf91b8631c82368dbf06c484b44f588d213d20bdc07d00ee0d02002c267000a05ea361c24514b51a6608291da83ff02a48e941398afe07fc09c4697851e38bc82446778eae364c0d08d0c8b5317548ec45238c260a3227ac1810ee1127e14c81e9155a450c536445399e241e21d0c25518110bfe1b78bb885f7138494342db80ae0dcc19f42d998621a5a086c46308b613d204bc14920a600ac0f0400786ae38ec177845306a20cc40038ebf19263af41798fc3093e3b046ce85db034a083a003c331062a114c17a835106b23f0c0038ed319323b44765848100063b147d282f308b64b52003cfc306620c5422982f308ee116422d849f0806001c7638da519363b3476a801d004e0f1c1d9857d021a1a6404b80db1d51043633b86f905f60e841b183f30679001e198831508a60b641a884a30df6001c7678da1192e4afc2be815f00ba4ab40868e2a800f000c6d38c9d02be1b8c3614003878e128c16c85db076615f416d800700060bfc37086770dbe1d1439587230a4616a237dcd9f192a06941078ec90bb63b0a229c35106b20bbc18a86fb08f20cac6488eb71d623ad41798fc308b6127c75d8d9b0bb606940af875b0d3a1a6c3a2867909a6149c22983b308063aca37dc33106563ae216dc57d094612041e385db05b61bec37c86790e862ed2763c2f11d8d4b5e1b7830ea57f4afc76652d5a5aa0c8475b84031d614b5623c905d078a4b5420192d71b454b5623c8d9d25aa3ac296bceb725ab057c371917e973b1d6c0af8b9c975b19dc5d652bf88f20c541958eb51b423af40af83410dc60d8c5d6413b8276078a941c5cb25054ace12d82cca4ff19ac9594ea188b24afa3acc15f0eb11bfe15c82b7036e0ab22f4c48d0ae614d221ec46308b613ea0e8c1e91d4103fe07f8586824710f40e840e588b614d204bc4890245024604880e5012d111e32d86cb0d9a1d3439d927f0bd10f0e22383c30dfe1c528e5c07322d512a620d8337095128e60818073147230da254c4490952100282ad1cb20a94a6e22b929aa1630a6407441898312015485852d3829e054463e4c4f989e37ca968d1e5130113a6288834289bb1374274847499f711b422f853c99d333a40ca8cfaa59f49ac91852cda3fe455408052cb81b6071a6a9c3b1077e354a962c48d258a14d222ac33708a94b268b292c785f20b0a962c46108b213da961c46508ba13da960c46708be13da935c46d08be14d282dc46b08ba14d2718c46108b213d26e3c11524d5) (ReplayFast.packedGroup 6 0x93e09d806b0a5e1faa09dc0bb112a10a409d88990cae03a40478811049e103c44882e90e261c543768733220e18a4442828f06fe3b2c440424f81760fcc12742e981762254214865723de11242b2810511020e343c8424f8176225421480e905c20b8c448861110d6093c1ae8a98849f02ec44a84290276226432b80e9020a1e441c688810aca110c38a87330c520b8c17081db8c220d74435413b8abe416c09d846f08ba0b741708831111216dc912413b81b2157c05d8895081e224420e905b1d2d02ee7d58891111204ec1c18885066e0e2405d413b9132416c293888908de117416e82e30b6e3d92074c2e105c6181c77040bb910a0b7416f82e105c60ba4440408f811e4454768808f0176221403d845d002611ac17082e30fd603a445081db0aa6431409d838f031e14f483e88950c2214bc12784290cae224414791e083b7023c05d87eb114222642948ed1110a1174235853705c20b8c1ad861103b50d6e3f588a1113219542a2886b053630e4812873711221ccc20784170a9103a604780bb0fd63b44442845d002611ac16e82df05c20b8c07490c5031e18444488337114214f4297838d1ece3d2c440831b198d076e44883371d0d03a6768808f0176221444c80e90fd6117423582e105c6228429b85291cca3a1c14d81db10d5093e3f5801308d60b841718db91d0e063c0edc611066e2242074c28f011e02ec3f58ed1110a004c23582e105c603a40c786111122228430281db071e22542978423066e195c38341db811e02ec45087eb1da2221403d845d08d6226429b85290b860b847c040e9811e11bc865864301d2046e0608c2681d3023c15680bb88de004c23580bb222a03a40fb862d031e4314865863b06b60b42074d1150176004c235824f01d20a9c0c790c506b503a603d8013222a4514007846b08ca0b44166863b1752432c316818e8177117405d824f1f9603a403592a7099503a605d824f00f6003c009846b08ca451407490cb031e0a9c3168ba9059903a6323863b0c96190c80382d1044e03540ed40bb88de004c23581f7222a18b40c790cb0c760b4406e8fec811f3b4404783b9082e03a408d84730ac220d4421854501761eec1b2873f0dca49cc8a6883f0cd6301c26280b88dcb210c41a85450fc230e4427436580e6105c38d86f52102433c41f842d06c902ee07485611086105c237845d08d644cc42785b1017216fc05d87e10a6e14a49528e9e8177195476888350a8a10dc05d9273105a20fc1588713210118b61538ec48ac33bc40748ed108de1174009842d24e616dc82d806d0c5a1b9446a88d10a5201942b046e58c5a416c16e82e10dca23f42d3852f1ac51b9629582dd05c63d92316d05b05ba0b8c40387ff0fea18262938f6489970aac82d81c688e70844337845d08d64a9c3408c25253a132c23945e38cb6178a08dc08f02360ee22f1c0730a8a1314851411b81d2105c22e801308d618b408d80dd054e0aac0c78fc10c121b9208dc45d0bc63f04372825108de11744338829054649fc12d85b110ca1efc2d0811b1b75178e23780bb05a207e42f1866b24e64a9c39086e904a22182390c25110b91ba684087150e660944433885110ca181c14c904a8bc7178c41446e584a21f92316c45d08d63094649853708ba3f04237801308d60b3406e82a7031e07e466985e30fc9182629e8cd28bc709440548c9b0465167617082e310da1844456456185ba34dc1708d4b05c61c8c4658337117503a607487a50ce21174009846b205215843bf868101ba14f40c78fc119a5158607492730f491526294916481d33b443cb8437082e11bc2b08789056616743d6865d0b7e03a43d485450a921c4c39386030bc61e341538cce8a93197422183e70a91178e17082e30c0618245d787a081d319bc34082d101d21ec22cec4170ac211ac335913308e61674953868125391676899845d1f9619ac22e801308d6453434082d10efe14dc0c780dd19a515862b090090f5915863c282df05c62e643cf85bd07ce1974127877b04963adc3d484c51832110a074c28f0f121e3407487848a933afc3cf43b98772023a1adc45d08d60b7417082ab06b5132e29e84ca894f3a1c74b83471ce90d6e06b835a87730ee425344cba116059c94e44a788ba004c235806d0a7a09c21dcc2ab20524a9c778436b8c6e0b421b4ce3f1d3208146c74365866e20ea1adc5370eb9023e04788951da222142b082dd05be0b841718fab071222444448881066e0ba61738f3b05ee2e7c446408f8f223b44442846f08ba0b7416f82e105c6041474184170dca2244308886b011e228432b860708921c5439982e906ca0d6c44e88890b5e167c31183491e810d6e76884410ac20d6c276839286b7158474184170f220414450865708921c5439982e305c21b94448861106d221aa174ce83082e1e447688885020a228432b84490e2a1ccc38982e305c21b94448861110d61584039843722720ac4174889d06b6223417b888109da0da633383690a42422a1b4c6070c520d7614c883086b716ec8ff42e985be3b9a047c08f0cae2282047c7911da22214741841700e6041431682e906be14841ae86e511221584224808f0e261bb41b4836b063618cc44088a105c60b8420b8baf111218dc84584c109da178c44e42e99da222143c88073020a3a0c20b862d0dca)) (q (ReplayFast.packedGroup 6 0x1c8a9800f04ca3e1446d840f11ae232420c91fd10b21f4441c823d011e097c3b08012811f001c16e82e31df60ec4775400f800e454c207846f08ba11ac00788cd016e034c1f280d720ca09642e588a704e207e410e82a90a6d003e003845d05ba0b8c1ef83e111ce20fc458839d1f0a1f547e5800f04b24a0c83d808f048e3ed477d400f8faa001c007846505c605241708dd71c26054466442e185ba0b8c1dd8dc11c1e054465b40d3800e454c0078465119a0f944538f850292001c8a988cd07ca229c1b38007081e232c8a988cd07f610741f288a71f0a1f3405b845d05ba0b84468905b01a6431c2938e1704be40ec6f2814f1e050b7e16f83fc884315146b442df85be132c003840f08de117417185b509520f8c47688ff254a1082254c8cd016e0e2406b84a88acb09842b0c4ef02e1152673483251905132e26588b707c6229a265c3e923b9001e06c800687e71d5c1df83b11df90b7e1ef83e711a50996464886f1155079e1928caa800f001c1f9826505be23341f188f503ce419442e82e105c610bc308887903d220fa16fc3f307be0f9445383f309961174235853505ba0b7c19983f30ae6132a297c1c703820a940c845058cc6159a265c2dd05be0b8c29784cb0a0a0d442b08d2e8a5f0b7c171852f0a920d2c6a883c71a8115861e38d2a8a0b0b7416f82e105c61412265c3570692132a297c2dd05be0b8c7a983c71e7d09961f983c501b60992265c2df05c20b8c69d83c71a850fce75f82dd05c20b8c46483f311b63eac46b84cb07060e2445e88ab066e0b9c7a183b31d863d32265c8e305ba0b8c46e905b0b390fce46483ed11c2001c0f3906510b20b8417183f30c2221cc0f4883887e71104217400781b63afc1f9800707fa238c93f8013053e20e21fec8c911c611bc22e82dd05c623842d7925507da22ac46d838911ba416c30440079192238c237845d05ba0b8c00388e10b5e167c79583b11e35001e93f801311920ff44718417000e3eac46b8605066e22f41c283830f3e237408185271f3d0ff616e82e105c60ff2003c8c911c6105c237845d05c20b8c46d842f020e18445d78603153216dc0fc800709950ff678f83b11e1d0fee47c83df11a90fce06d8ebf04ca0b8417183fd07f60f7c1f1842f11ea23e4308927f07e621e21fdc0db1d7e09941fe83fb11aa19ac46943fb87ce23321f9c29500250d9e16e82df09da0cca069c0130cca041c1f288a711a2407c38987190dda1c2c347873b07e6034c45d90d106cd034e46882dd05be3b441c0881d0f36151c0698c0687e70cdc45d8ed1070220743cd917106a2446a132c2dd05c20b8c13288d51f560f8447788b9073a0e2482d837d118e0cdc7a18d4306ae1522132c26507c60fa44538fab0712232c82d856106fa1592132c46f08ba099446985af099614bc8f383f284cb105c1fe82dd05c20b8c7d585c30c621814325838f070619ac1f0839d04ca350c1fd8f4324fe1c2c1ab83bf00261d7c32c86228cd749fc009829f106d192e7d585c30c620b7416f905b0ac2159476883850c961e6c46888a7103a49fc32a85271eda45c400990450da5192e82d82dd05c60f842ce88b28c63232c1f088ac8b873eac16e82e307120df482d85610aca232c475859d8a4e3b0c7b2456585ba0b8c19b88bb11860e742938d5106963d4a2b0c2dd05c20b8c2a4852719ae350c1ab8f428a930b7c17082e31eea0f1c7b343f385ba0b8417183f31eed14be16e82df07620ecc1e38f4089970b7417184019aa634bc1d98d3887fb0ff426584008a0b3d0c1e38f3a89970d2c16e82df05c63c44255c3c71e19100616f82e31a3e0f1c69143fd85be0b841718f1d078e3c7a1b3c40107fa18c41e3836688e7181432c862687e70d2c7aa436586ca36321dccdff1b190d9671281971a0d03de07b864e86bb06946d9435b8df634c2175c1a51a2908c62e5823085ab0304142409fa192027c7a283511a61093e6b0824f1e8a0d3c698409f8692027a132c8a307260cdc7d588ac849f0d1c1aa8d44813f0d5c6a2404b849e11bc22e82d505ba0b7c17082e3190e39bc74592571cf23a04013801b0eee0bac0a682651b1a0d6c42b8fc1106607dc71e809f03d214140c986a70cea012c0248e250356341a1adc24f05ba0b7c92b8c87241a0baa132c24f190e0b7416f925705d60534737801b1cf20b8c08c848b06b639340b5835d173222ac1718e8b08de20cc0fe8e3d03f209942ce839d114d0d76007846510ae052c047823b0e210d6e1278c8705ba0b7c92b82eb08de11742db883308de3a4c1028e3d04aa07da175c00f08ba11943e482eb1b1a49640af815b1bf63a3c7269071175217cc71e8e93040a20ca175c45d1f95093e16f82dd049e0cca174c48b1d49093e235824f0bd23a42127c2dd05c239bc1a48e8083b73f94175413b8c8218dc2fd40e99abe159a014c4ab005102ee20d85248027228405d80131112169c41840bb8176225420b841d0f89004e09d85210176225432b808f10222224009840f04e22244030824f0f22041461d844911321c4c376867f1102441c1bf8884802702ec44a865701d20b8417180130f22041422487150e66189c0ed842e802704ec00985271131004e127813b0a4202ec44a865701d2023c009846b05c20b8c217852f0c221fac17481910e2a070c399828f0c4d) (ReplayFast.packedGroup 6 0x1fcc1f58aa10fbd110e1c7846d00d60e1c00892310682072c15582a90a421c1c10a8417051e110c47b883d10ee224c12386592591110e20b81cb051e4444434889f0c0e195c3148767071a1c6c443887f07d6110a383c45f071a0bb2312c38f0ff5087e10f86ca8b7733b40ca8cd88953019429590508867198425442178222483a077c6af0d5a03bc10b8634850f09543c441cb8396064c088811519f636e210cc6030c0a181c90c41cd852207320e8c6c720221b3c15a807102061d3c10c80ee839b08ec0e841cb850e045c08a81cd100a072c16a87768397072c0e6843304c211c422f87df0b6216ec73344338b32072a0e6c1cd03960444089816b08662134391887d052216ec3728e6688670a1c3918433053e1dd2219d0e900d61c8c32c8239022204540df852100c210cc2dd87070c0e4b1c3124707a1d201ac3918061016e43c43c545bb822e04447934433816e20ac2198782839b072c14387e9039a16ec13087068b77045408881bf0b761c1a118c1170226095c1184707850e20bc44f847108be226c2d8879a8b77117c236816d09de14d2167d0b1105d073614387e9050e227c39185bb10d1072e14382cf0396227c43481cd0b770a6441741cd82220a1c3c687c28397072c39080b70b760b3c1438471022e044422f846d0226119c08a88050fce1ddc32c8df517aa361c70f8131039a053c3f182c30b521b1c3fb82b10b7a4a0c40141cb8b760b3c1438707100a1f9c3be87770cb2040c1638bd503951c1e0888115037e1c1c08881130ae632c23c6c1130a3f37d428f8d868b770b3c05b82b5022e044c08a87db0f6a1f043c686590e421de46fa8bd51c3e38e403881030e56073413586cf0d8e03bc15880a1042e16ec11b87bc8eef1ddc3f4443380e210ca0e5c6cf0d8e02dc15a8117022604546fa8e1f1c7204c40e681cb04d61f8c15880ef0b76485a3c6c7db052a1f02383c111022a1c1a385c6cf0dea44fa167c117022a0b52143c117022a1c2c959879f0f6a1e341438637059d1e36385879f016e1e7495987b50262045c08987e70f1a1f7c0f48e048f3b117c236911f0e1614dc3cb879c84a7045c08982528f3f117c236911f0e1614dc3cf47a18fbe200485887e68f3f044408a8db88f3b044408a8db90fc51e6e2d08e6684a7094c1184797822e044c71742cf816e11c408b811108be044c402927f059e20042d887df04a216843f181311c0e38341008d728a3f054463f43a380c20e8a05bc0b7022604548d0851e8f2310a447d478d8f1a1f7c415829b10991e363c6829905461f9a3c6c805052e21f23c4c117022641ba3c2c0ab00851e06088811319611c0e33085452142039a1e4c3c90f390b4e16987b48a3f02dc381851f072e044c08a90028eff01cc04a477b822e04548c74777852a1f9a264c1030cc61322370c6e104c51dd6417884d052a20aa3b4c46d00220d0422f82f301b61d723afcf17085a18dc22747378c0e108c19b90e68843040c210472b852a0b1a381c0870ab6371a1ffc70307fd147e08a8113016e45a48018a7b23ea11c422f8cdb0c76117c179844f0c863c5c088811524d6147c66992cf0fe21fe419b859c8a3f044408a851f1f4d02de05b80d70e551c56236845f0a72044408a8fa719a502de38a80b70fba1cb6088811519a51cae05b87dd022204546dc8715816e33ea1d1c521246102de39683a3104202dc20b8eb0874702dc2148826816f1c8c406872d016e203c38a828f104e202432c875f0e561e0403592310a4236743b486d107460e3c410472b8c0e02dc407865902061cac36487330e6e189a38ac723101a1cb405b880f02220454390878102061dd4410866508921c5439981bf0a4236744134775800e02dc407847108be11b42338eb1085a20641798827103e43f414a87750712204a3bac2e71e1e0e0c19b88148e5b1cb4404875f816e203c089824904762094941880a8e5b209c41188090e5a1d5e06b92ce8e5b02dc4078111022a1d5c396916e8eaf149c391880d0c0e02dc40782950cc61b2439986250e6f169c40c472d82061e0403581bc8e5702dc407829f022e044c3968239047641bc4054723822e045415482d48e4301ac87440b7822e044c05b8e2f101502de61980b68e234b040ae40b7904a02dc40688092162209a385c111022a447c383d26b037d02de08b8115016d1ba667d8cd28b3f03242cf46e588be11c42db46a984be16ca33fc56d0aea161a33ad07317b9133e252847f02a6133a335c48b08fa3642325ca7115e22acc5798af9093e2b42318c65917fe0b0a304c1591ad9170e7938e668b6b001c307861321b516be1df83b31ea10ebe1de83bb075e3d522cfc117022a1854146459d9a0a39ac1ab8e868ac3198c60044cb891a14d2264cc3d249512a6082912084bb09742b0446f8cce2f32235c4250ec11196333919488bb199489741af835e3f3a075c5c101d510662798172881f01cc60d43fda5a6313a1fdcc3f177d0f762d2824917190f2e7728d1686cf3d7c69a834f1e910b8e6ce909d20ed0b866b18d4d1e9a0d4469c42df9a3a0d1c69042dd9fce3c9478c83471e6d09c632383dc84cb041434c80650d5103ae1ce83ca81a71324122923c816f0a9c16a408f9c3a36140cc8e5280970a7c12483a28027152c558400f8dea1b1419b80eb1ff1001e0258ebf05be))) (q (q (ReplayFast.packedGroup 6 0x184038923105a508c63ab81ca83a3149c63440ef98a62aec63d40119be235941028e02801b02dc006801103a203bc08280710cc21bdc37686930e261cd4049844906b245c2077c1d1001a03bc46290c3002202dc33082310e7e45c41a68351187508c605b88c5020a01c434880930cc21c6c2248219869e430a077c00d0022072c1478231043203bc888421984321e3a118c00d002202dc2a381050969004605b800d0a8e072c14781d100e208c4008889311ee49a48b585210a52018491887fa802308c400681d1002202dc038854703960a3c462889f0cc649a48b582c706a21c2a008c46d001a00441a081cb0e5a08c405b81d10a8e0a3c07090250ebe223a129c0b70a8e072c147884d105e149c9344231801a157c0e5845f08da0aac29b8fa70ed1074600687af03a208660e580b705560a9c407877c83a31e3c32a80b70a8e1e0c0e886cd0e76149c92341d183960a3c08b8113058608e411d906f0f0d038605b80710a8e072c14780e082f34b043c040e1a4d20e8c8b540298f2e1f8a006c72b039602dc01482ab054e00343d7880510fa231447b817900ca3b22006c1cb00520a9c15586270e56004405b81c9001a022414780e103a222fc3fd8877107a05e460786ab0d8209b40f4879710b507460e582a705560adc0e887e7046221c410c860510ea030c3b2423183960a9c15581d10fce11c4008846d078a0864301860510ea0d0482e8bae843304140e5828f21c1074608281cb051e181c0e890e10fe107463038657086202dc15a81170222044c2a581d10d5e1ca4607817904321fdc2d487e30e6e4a2c12e87b4843311c422f846d08ce16f42e0880304a61f8a0e8c657020a1c6c8bc40e183960a3c05b82b5022e044c3ca87a30efa1e2c3c184370a96195c3038179181e1abc35586ad0e361bd436086351b5a09b488c81e901c21e1c22585a9079100a6313872b03960a3c01487a30f1e44443d780ef884e1e62014c029113e23dc46280b703960a3c33290f1204e1b3c37a9111069e44fa014c0b700e2045c08980ef005210c4082865703a2220c10c88530a9608c42d487c31116004c43f82cf0896103c38982b124850b3e08981170b52222c3c483e704b2226a158c111022636dc0aa815909da244444d41d1a1ca072a014c1cb051e02dc08b81110226224c45f885b0cb216a487882c711b2018436786c70d221bd480886d3227e36b48548017066a0bdc45780291b6e054419885731ba500a6089811710b616a446c82f70052140435240ef83960a3c05b82b501de224c45f8659086e152c87882c70d9e1b1c36486f520221ccc89f8c0f25161f4c158887705521dec2cf87fb0c0623940cf872715ce0fdc0e842b18222044c15885bf0aca23ca077c1cb051e03bc135c429222103be08281cb051e02dc44180ef10d20aa42cf87e9111e453c88187130e3240443478c0f033e039a077c0b70a96086432b8105086201c415a811702260454167889b042e1f0c098928b1bde37c413580ee842f13bc10b4231816e0ad408b81130b5208c4445889b07ce16f483386988e6f20143d087e28c4f1cac05b88c111e2072c14788fb0cae1cdc44b82ab054e1ff443d88410c0e05e460786ab0e66189c467473791e2072c147879122211cae0e590d908da00440e5872d05560d0415487a7118221ec47d88970e561b3c362875f0e6e23a2396c46d00220d047d3845f19f61b9439688050fbe0bcc17085a70fe5203e7fe878a8e2b02dc38a87fd0fd2151c2b0480d891e16da405ca8115060f7c53f480983de17dc3e490bc900f00c4879480189ce136c23a47ff80ba14740c647f983f2365a35bc6b715591fd604280148fdb041455247eba3823fea3f2c0670ecd1cc60b48fca8d13119c22f84fa801f108c2a2800e89a7191c31d85f889a30f7c7fd44b58852382216cc01b05b245fa228c0010d121cc4269845109a106a60d48fc487ff12d493a40eb87fe03aa003c00719311f860038a8c85f7001c17d44f5800e13d226ec00709b91836003860c8fbb001c95a4763800e1d8a3eac007250d1f46003926e8f9b001c88247c9800e436a3e2c00721f51cf6003873c86e3001c1b847c1800e443a3b5c0070ed51efe00391548f77001c8934559800e15623b6c0070ed91536003854c8ee3001c3b847b1800e278a3d6c0071fd502b600380ac8ecf001c7de453f800e14fa00ac007002911d600384748c47108c2a285270caa181400787670c45189608881130c4a32c23d4c3e71ff51e963d288b5115e0f9c45447a58f4a0fc41f288de8f4b23cc1f488d88c4f169c213862681ef03d407b42e38cb20b8a3cfc10305911cae32c872a8b5f0ef42d745058a8e1412069c5bf01a503fe08480fe83d70e348ef40a3814607aa0ebc1d70e9d1e768cb81ca85d30084174479b8cca24923c6cb83174d1dde081924a865b1244196443988722e920d7c051035d1dd600381c9016e41fa076c3e901d9178611c85e08e9f145c7f04723822e489a009c3e500251c86042923a8e0f197c8d346e990964752221c1cb01ae110a314c3fd1aca36140aa8c528c4b11c422f85f30b61110e22181930222045437444438886189440281cb085218a403080dd20bd18a62218cfb100a072c147847108be004423684670e0e0e1c3f883410b3a0cdc1c6838f0ff21fb43fd859f0fce) (ReplayFast.packedGroup 6 0x4023d0c84b072d1e66190803e805f12d401787ba8f2f125c29e479586f60e5a397c02108fe1cba3c9c58708e91e4606085ac8447088c0fb478f9b861402397c72f16f11e2e01284a517011e26027806c8f0f2f1c2fe84950fa91e0e3b181008c43186c3108e668f0308fc55c477da376274c4eb824301711dee2c087288ef3017c00a47699c4639f23afd1231ca50bde17b80b88eb7141c0fb47578ee64a0c25784fa8e5b1cb43ab8d41032e38ca3abc199034a33ca206c40d01ed0a0e141818e8eab18342094731857216d421d42f78e620bda3a1c1a30e6f06846ac473187e20fa454e472d99be373c0cf8d7a8e5738645844729a3f2284c50683e7141d1c9e2fd85c503ed0f4e1e988468e3712348c547158bb2479c1f684271f251c4603d83f701351c2e15d80a902011b4e33384ef21151b3603d81008d8f09cc7f446c1840a2e1a359c02f00560402356c553056e309403d90750d5a04043008dc30d5f1b6435c46ada18a309488f85530cde0adc13b8059059630840c7908b0bda4a42355c05902011a9e3538dbd14211a9e2958b3a8d4b365474e815f191d1a661a0833f0a321042342cd0b1a060c9c621467f930625ac05c824312dd03be077880687ff03bc1ff465581de19fa327c0ef19e118f60778d4e8c4f03bc75942cb81de0b2a0c4c0ef0311184607792cc850303bc140460781de411a301c0ef0fa1180607791c4809f03bc02745bd81de4a822c3c0ef0b0d16b6077863c8b3f03bc7b7457f81de49b22b2c0ef213114e60778b388a0f03bc89d450181de42fa25ac0ef1fc512a60779060890303bc3d8447181de406a225c0ef1fe110fe0778fd6887703bc327410181de0402207d0c11ad5097612e89b687ef03bc033876700d60af403d8101217e1d8c09e91b68793331465a8355188d0e8e0778807061d000e18e847b00050bde54183e715010b4e1f28b4a81df03bc5ca42cf87da0f8c54e42c1952a0f9c54842b588b613da158c1ab024d0a1e00c91350c020992136c3b1064a30c2132c019004a0544020425d937a26fa129c489040a382a08fc24d023d085e1f48b4884230f9c5af416d88d2116c29c40ef81de2f841a38bd9210a2fbc077cbf5087610fc80a8c1301de30741ac8b9a81df0d4c1aa8ba081c313bc5e385fd042e05d409680c98b8e171432387c522cd0256214876080e310a48eb402989261cc2002c57f0902187428385ad0e861a9c35980048023032430a8bdb05121ffc7f78610801b00444268011001a3e9c67d8111022a334c3ef400d801a00a403883830022072c147883d04d60aac41740718022210400880b700e202543ef8ffd105502560e582a704a501c600881cb0556094a014c783002300340e580b70222044c014855100e2004407080ef0d1215e4658838321ba1de43e387d90fa602541f8826505561ed2077c02906fe0032070c01100e200a43728117022618e43378beb05690046006802906fe00a403886e5001a045c0708c330706419400880ef02da08443e187d30cca15cc12e4211816e04c401d885482db02dc3bc81310f0d038603880290cce00342a88111022632c42bc87c7070643743e98c33012b01c408881131962072c14787eb0f8501c60148111022615940148111022601c4278816e80e300a487f80e103960a3c05b811108be044c0b6889b0f5622d4081807104220b0447986cf0cca1a4488d8095222246cc192816f05da15cc118c3591ce905b601490ff03960a3c0b6878f0f26084475487a2842300341c1802882db0a1c0b6802901c200342df90ff0222044c0b784c1042221fc32f879f0d961d342f285a51149084626085bf247a08441c188f68423168432985e50eaa1b443cf8383112505b6014800d21fe218c088811310a605bc0e5828f09e221541c18ea910b503860148117022608e40b684ef21fe41bc10880e10492214a108c211047e03820bcc6550a4e45c2070c8630476226a046c6850eb500a6014808d01c205e43bc40e18222044c0b780290f4e038411c81cb051e096c3c78c030d9a1cec15880b681c300a404685990222044c3888778811b00a437280b7022e41943c38011046204c413682610ef100a608b811301c20234014886320de09540bc87d8805300a4070800d03960a3c05b811702260b3c2d4906f0472095496087810f861f5c16981030582151c1be86cd0f8e1cec92642d383960a3c3e187cf0f521f4a167c0290dca023407081cb051e02dc088811310a6217c15a810304920b04366873b02de0ac626085048053023407080b700e20ac4014879710be151c32d82cf10b6041425442cf8f2e04440899113258232c43de42b18556072a118c011022e0444158408d811a084407086e504620b3c03281cb05560a9c39b423183960aac7d3408d8dca038410882b50222044c077816f02d608e426086e504620b3c04692cf0e290b3e08b8111058f336467e82051a1d08c61188fa6856b098c4c1826c81c3038413085988563084c721820b1b0503863728c330022045c83280b700e2072c14782b50262214c42f81030562151c07084ff18d245ac0cf87e2856b02dc03881cb051e1f0c3eb81030562151c07084ff18d245ac0cf87b48023045c088811300210ac6123823b0f7903be08b811101dd09b608b81111caa36141028e3684bb02dc0e5828f21e2)) (q (ReplayFast.packedGroup 6 0x1a5c7d1904882830e3c1c68387007e0c9c2b287b1028243140b0866f200e094423d8db882c3050463a90c51b7215941938099007e0584068870a82c336e40c982630456023c0b0867e828315943d89161064e02641c6803f0326157c04581eb05961a2438580c100a2045401f81932302460c0a0813f0f450b2e01f81930d5a19bc88f82cb200d1a261318689081e19fa344cd851ca631f47248e51225212143cc4565807e0e3419387bd0aca36e434487cb80ce034440f47bd807e0e349488099032646245f3802f20e919de5618993135601c44d2447b8132019c068881d0eca209c3b38cb1016e1f2c3d287c70f7a02943e741eb822a02641c6838703d611ea2ddcd871cc631fc0af87d08acb2f0c5f68199174d0fde25785d6864f0e3401f8193105a3e0c8da81d719a60c9c230851725221ae48b0809b0aca0ab403d814704e608dc65882630cfe1d7a193ccd3032635ba12bd2a3031506be5eb8b77064e2fa201fc257071a49c401f81af223e0fdc93c925c88f701448c0847b0a010c6618c8af905362b4218cc2a105262b7201fc257035e022c2af814d071a0e1c9388e5707ee398c23e803f1cb22ee46fa84a518fe006c1938025170100fe045814d063200fc63f43f787ee095e0d7814d0cee13bc0ba816f0b76095c3f3855f01161f4488f838d21ba32fc92e47e783d6302233bc38d0cee16ec86e816f070e2ee465f8843035e1f9a421c67702de06bc045855f029a1f441c6872f870e2ee22ddc16f0b7606bc0e5808b0abe05340c9838d070e36e45dc80510fa21cbc176845917ce208609e80148e5f32fc3978d9118a6362c01f8d888e5f32fc0d18e75191a3a6c3978e7c8fa3361c7318c7f1cb211fc3ccc0190f3119de2b981930cee059c83a81af1b7216ec5f3851b08d248148c080512312136412a81cb0fa119de0ba85730ced1c8e74881a31b1919de0ba82f102d613c41c38bb9035e36e47ea86770e461f9e88f925c8e4733040d18c5a8cef399472d83491cad16ee0c991b51f0620b40d784a103ae144c04d86cd23d5128e6c281951c39128685b85bb0342066c6ba427b832634cc3f342239c8a33fc0d08d8483af19dc6c38d01034a39920d7c27b03261bbc13d8193035e12840b1907504ae44cc27787b121d6459c15680c103ae4814111881c83af064c15691b50136075c391918e8943128c25047af8a1e14f2251c4ef1051128627783b9825a1eba13dc1af09de09840ba41af894206bc13d918501a204443d887e5103909ee42e81afa1fe12840d78193077205d40b78255025e04248628099045615d413d84a2845743ac15685010456463a251c12f0212034441043b989e2136409584f121fe12840d78193071e02645c282ad00ce03443b285010ece1e941dc44a1835e43140c984a1013601e42b98bf702de05d412a84a28fcf2f0c85d8b9289471b640a544a1835e022c2af814d071a334c1c392710942408404d80790aba058c13b9023094600041938e211a06067c73a400196fe0002251c47d08f239d2250c1af19a60fde0c984e51f8109de25084a509460c3c6fc41af822a06bc13b83f7215509de0d78193013646d403d87e6835f045438890ff032604544329189240a2f9c8c0846108b211a413b81af04aa3f042d6816f013215dc3b28850835f46041398be708c246240d7916102e643d43c841af908606ba432c115045b1efc04d41af89b213940b58577021e0454902918104ee174440e822d035d08ce3f8823290c71fc487a486181f23f640f1485f80b246fa42ec1932519216e1e8843a90a7214c0b5485980b2063a400c82d08e21572309c6130c1e2002165c2b700a248141654857a0e24542245c18919a5121e243848b1bd237b22d8c48f0b0e16c242ac05306f5214e25985ac90a3175c2e882ac909f31246968d3c909b032c40e4847868e3dea421c49320752106323863b0bf520fe307861309b920f625892aa8ba30ae421d844b0ba120ee32480fb07b50a36307828c8fbf1f7c0c447e7a12e1f9c6998077020120e63ea85f68a6f18f429b482f8a3620ba30ac615239920de31e861688cb1f542324835892a19542db4833892a1bf429b4223855a40ec8c7845b044520c6841814a84f71b64287853d093205bc2d6827b018640ba417c279031520b607e809a90573ee483c45dd9aae17746ad48298dde05d233ac0ef0621097633a825c904f1acc0a141af835e09dc410482588ae3f02411c64104ea08da410c4a90b59207e3b3881d8132040240cc7f1087520560158148902729ec1cb4811871a1ab20e4c553039202dc15e86670faa10ea407c4a902911fb628785d18c1e11d2091c1230ba211d23c0c78116251a7e7ae8ee91d5e3d6409c8e108c5f04143f6862f0d3d201e49e8915127624748588920900b0ccc1bf9078900703e405a47fd857a0ffc80b47f79f3a29b21d2c60d07491fce2de905c8fe3174c2e784748f4f072405b82bd030e09dc3d345198a3210ea2f5c5eb0be210ea3f5cfef173d1fa628984748fcf09dc3f1c05918411f7e13b81008faf2acc11f8af68fa315dc04c843b0bae14fc28043d380620f4a3dacc9f1dae0c9476e408980aa02223d8c63f0c9a15e223dc53f225900fe00d847d007d04e62ee847b02711ebe26991668f5741e419947a982ca40623d3c76702011e8e0a48763015a) (ReplayFast.packedGroup 6 0x27e415c80990ff613042f287530e121bd40768dad220e289417a8a2b01563cbc0638014813300041c79075070e0e34174801113c228c451789ed216227e44e88a190b4216fc507816f1f8a10d405291c7144a1d4c05586f50a0244fc3778099066a16cc17040118c0200444f38a0513ae281c2df83f123de41b48e340118c0200444f88a3313ca16fc5e48a2080231b7c1f889fb0f360a3c14f814f0e2627244ed80110dda0db236fc91f0171180650a89fd24be01c2174c38f007e0004174433f847200fc000838f04c20ba64af894d12ca247c4a9428393e62e420a7c9f313ca0a544ea40d1899a427c174403f829a034401f9019029e0cfc259828301963e0a141c1ff0d661b340a3403f81a200fc0a6833f025e042436f8229071a10f494885770ade10ec39490c500f618046b7805105051ca609781090966437c03c86b30f1e325236fc0d1007e053494a905300f243141c6876920e10cfe0a6812700020e3401f838f086a496a068c14d0cfe207c097810902260344054833f00f604fc3c1433f903e03441148eb7047200fc0a68001177a0e341c7877b24a60ff2068c239007e0534068881104c5034640f814d131604bc084838700020514413838f08ae3e0c1c682ed01a2447c19f43fd941e11744fe403f829a00fc1fe84d503fe02d40a6803f07fa04bc0848259252a01e435980cb01350ff60a683fd0cff049c20743fd807e053412c83fd0887154c25b43fd84b2199c2bc83fd029a1b643a443fd829a00fc12c838d131608e4619838f070e000433f833f997e1b7a01fc667029a00fc326878d105a40643e4403f829a207c01f9019000213b483a928318660cfc26a838707fa02d4178803118b500fe40f856f103e11c43948001070e0e3c6199075250613b411c86df029a406492d85ed09aa1384333844303961cc4306803e8e53135427683870f0a0f34394809a807f00fc1f28a23142e27dc05d89ce903f05340938cb08dbf1b7c4fe47e784960934502433f93d2272c0f689fc80b7016c19f47cb8d66051a3e4c14d0af2418c65847a389c611d2033c06700291e2e0a08a1c88870ab422185b48b77030c2dd46af896e1abc0a241318262274a3b4c45708b24a8c8e98501031d1d26862807b20ea4a8c8e985011841112e22587c88e5f1c2c3f88280886b10d43978a0f07de28ba397c3eb07da284a126c247049a02e236fca0f139627a45048ff702621b7a2ddc0f501ee030441b447f88fe16ec51783e3144916ee2dd83df144d11fe50f847f14391ca627684d501960e8a36fd013215105568078728829f042436f8155029e2dca36fc10916f605445d546779a360d647824615a2b20ea430a44a9821212a22ddc3ed08ff0f9c50d44359416287c1f88a1c863328b450f403f93a228642a5803e828310947df403f9462280c4e8895f144a27b44fc8659026210d2000c1410002064c01f90d6800305042b9800083d705446fa40018cee000488f81cb028200fc0c9838d21ba11fc69990ab00a201ec83a85bb03d61b6465f83190d661e8a2ddd0750002157c045872f0b7511fe0a0838d21ba000488f803f0abe022c8629279249e49746568d8718fe16ec23f8019177a1da46fa46778282064c00084a10a2635ba2eacdb5195e057c79a419b99ca066c6be42778342065467b41979c5a349c0cb8db480eb01d43a4400184ee11bc000427781ae0504606838f0326050436c878b051e00fc1c3838d013601e403d83cd028e32fc3f3427583ee464a000c141032609d41c3866f200e094415b86d90f1600fc2af838d1022051460b90330db233ec86e87cb0116026c03b8079079a2edc658902d197e26a44d589711c52168413b8001191d0d9641182ac84eb064c0a08cfb0f1600fc1c3838d071e15d42b6867705761f2c15d81930db2026c03c807b079a051c1b285d50b522e6421d82751fd10d9604d807b03261b6403c8147196201dc36f8c4106c919de06b838f02820e341c381930db21e2c147803f105a026c7c183a300f6209c6588677103b437465f440f881e44a2395c72b07e20f94565824116191f463b1805e8f33362473b82051c751b5e36b8c808acb260c2b2478b8ae60502361c6c318c900f600c803c806300c405583128d871b0c63c41998332069467c41a3834631440ce8c58834706640d18c768633030418c476982b21e2a3a1cd2919d2066c0d08d808e6f338c3a18d248d87065465944519e621cdc6ef4141828247f4228454f93263fec4d244518282199c2ec838d070e00fc0c9855f01161b0c09387990f62422c2bc854f240a12dc63a8fa11b7232c43e88769064211423ccc7990d8600fc0c981271003035c6dc47998ade1b0c0c98141022a46243cc84710a3616d461a47e79962264c4d2826b13551f4606883a28f3348243dd46c3807e064c09386c28d2f1a5c8cf46c38d86334a3a7c971132608ec4c246c38d860504333819303ae46d4845874f0af11b0e0a0803f032613540eb87990d85067e673819f1afd1f3e4d189a107be26923dec00b02851e667e792a3105d1b0e2b7880102811ab65c98bed034a2e9a34bc3511f591a262d48bb9155119fe5fe81448acb19fc05c824d0d850bae77f82eb1b5511ee7318c7f02b237d2193d27915850b2e70e8e53033a39120a0c03f0282064c093422b99fe394c0d38e4482c3))))) (q (q (q (ReplayFast.packedGroup 6 0x2e22eecbb5034a17720f2c55b03c920a6188800b105120de1a48f78905f31841908dca83cb021c0f24829800201b204bc4b3012d208e21d83ff0bad11f623e84831e0d207e2fe812d081d20767858daf040a07dc751480d8d66437a2f7c5ef0b0e203240cc0cd0d6520462618e8e89773f744c583d507ae12ec8e94563864a0c5c65145298a52158a407c23502862ef40a280af2555082625884f8840f081c6d982091bc11fee1058d868fdf36ac76e820d1e011f6e7d48e448a5714ac4e247d38be2161c3ed47379356264c14a898c88a31f4c188435d94d2499454441a788a21cdc0d3835c8fc327fc3b08a1c8e8731c43a147db8c2e17aa3eccf1b077e0ecc78847d79372265413589b28fa740c41ff47cd8ab61af206ac0d502011f264c28d9f13511d662e585f687973b941e58759068e344a3e1c9551426131450847a588d20cf2206c40d0c4d1e6e34485db1c51145628a834284631e6c68182311ce11e6e3cd835306aa34323cdce9706ae3422398cfd50b3b1cc42ce478f9b0e30c472b4519a416161a28ac5150a311c4e0c987128ef73a847b047718afe203a3b4c51b0a2e17aa31ec2bb0b9618f23accee51a211ca639484ca8ea720ec063474985762062398c731228e3432398c34906a2340a395c84b209a3b1a394c46108b213e21a2c3450a151c8e5d992b90a150d1695c83448e271ffc66942b588c60ad21dac3b51f1107b60f689a08e233b1c1cb4707a4ee1c1c73783c11d191c260de851309951c1e1df83bd1ce11b7e24684f908c242f21c3c387217917862f092451ca2176c72a46cda0021daa072c46901c91b065de84bd0dd11abe6c68d070342397a344ce7725323a222e9c5d30d1237141a78cdc8d130d1c1a58ce48ba733846df83551ba1043e2e785d30f8a4582017c10f005d189600c86c088df02a490d4005840600121eec3e307b9001e23780068c2303ec3ad459fa2d21f8227ac45909e914362378770895306ac89e446fa3ea00321c7c12f09510e3632d90b4870f14342cf43358e46397a08fc11f156a091458142339d2239bc1ab8d0683db292457781ed157d01c63958ac280030e3c0004013841a080c6d1400180e21844832800100d6004a03dcb150cae2c62009c61100e20e1c1c6807b0d121e94009407b813601dc03c807b029f072c00a407b80e2000403d8531236a1844299822f1d6e1894237828f036e08cc0a78236846708e411487f119620cd2117c233022608ba312c61108de01c415d80011f0646d41c685732522189424981c1038e026c36680772465189642b84fa84e7070413981908c2300040358117045918068d48fca84e7070413981c68bf3194c91b45e7a0ba10522a5d2070f9911be906807088831f5c11d921e87fb0c7c77143c98b7a0f621dcc9b721662652038c00100d601c21cfcbed06ae2e4a05dc98f136226b44b480bb1365085e10b8b56866b0cd48d987c286db072c3df40c5818a309a19fc6670bf10a96298878680e346d403880b482f726244e0897b137e42c44c8413f869e0f22091c659073d01c6000806b00e204fc0004071854a0004035807100f7048c000407182f601c4000857300f6004a174c6530b421792038c001254e098c1c78071067e46b41748012867f000495382630cce0e1c1c6838f00e215e400988af2422207219ac11319621f4a174c6250fa501c603882a485a73e3c6ed8f690eb2332a152c1cb002501c6038806b000101c60008071027f15cc091d231002501c61c68387236a3e0c4168123000201c49189161013601e417786110b660c34071813e80e301c40bdc001036e05bc0a7c1130025048e130807180e2048c000806b029e01c41c692910002026c7f6857300ee424c0bd421d843a311c1a48c4c843b0d5c1a58cc682f707040c882a504c5016602c819082ab32246fe81511b1d053e03882390026044c08881cb19620a3c3ed87d9071a10a43e383f10bce1ee209fcccd23d23a4a091d11f04c503b615b826281c71104591809987d60fc416940718002004c038857300f701ac918407183960a3c0888113186608e465887db00e21f0a01fc17b0eb9004e00087bf0d150006009920d000100464fe8a1304922762000c00101323094008877d0132004c277817510520ee2009c03f00021fbc01f8001013230944a980110cca038c75d80010132309401f8953020e4a0c2e5821d12aa0e1c4ab8bb90f0a256c009894b218a01ec09f87bb0135038e01f8001013230944a98011129e038611d894c80230e3c07180010022038490689ec81c3038c1c3838f0002004450c8099184a280c0708a2f01da048c278815509821c1c3a9870921ee403c512401181c6483407183870132166409184f101c2309400080108247038404c800101c605cc0ba8387071a0e3c938815517723334076c00101320e3c070838d02aa30941fe40e181320384071c099184a0ba2052c29f12c9026600082390132044c0978387071a0e3c052826104b6095407180118e220042071c9e1145e280c4f68a31162a16fc14f80e3086a471a063c1230875029604c80a504a2204482986ae814b08e41744099807e000404c846f21fe447c128894d12ca258c4a790b1054e254204cd0750472000419f8387071a0e3c1748255002227444f68a3113c228bc5078a19216216fc32985a10a96) (q (ReplayFast.packedGroup 6 0x2607080dd034e002493c8047103e2552023c8032072023c3858d4701ba49e43e18ac31ca100260d380e101ba023c199838b06fa0bd46a3900f2072200c8ba80b50e1641e423580ef0142057435e87b30f6e254c4b0890112ae253c4ad81e3055e198c08184370a8a01cc51c8c370b82252c37886f70dda1bcc38286b10da21a4c33e87350c6a0f3c0e990d50126011c134917102f2140c2c183f9013a009403180090c15069e07080dd011e0e248b09279178e2554509840f025a1782070c1a70922038417641a781c203740d3900f2072200c8ba80b50e1612b480c80a7252a18a44b0895523463302143cc7d1c8e0c9472641a7811e038406e8383201e40e44019175016a1c2c2569019014e4a54314874b12aa152473c40e9a3462582070c331098203740478d4701d20e2c27684db016a47f41be901903fe18a44a9894f12c224044ab80e1181503a60478d47062a03748079039100602d43859019014e4a54314896312a6253c4ad82431be6393463e8e471b0a0f8c14340dd8596023c0d380dd1a8e03a2165c0dd059615cc36f42cb834e0374276853a81bb069c04780dd0bfa454c09680d901b6075a06ec0dd214a200c81c808f0e1602d4053929522ea037480784ad2032069c8a980d919a6026c165848f03c61c4c1bd839485970e0c39840dd811e069c33480dd0bfa17fc2e380b506fa00c47e1833281bb069c047915306fa0cc480c854d01ba088e3988cd2834f023c0d3822301b6113c336853a845f240c4c9899f0842269a115c17b011d088e0478d472072200c093870b10ae035c0d34219871e1f2a0d3c08f205640e4401870b045e08642b281a68433086411788032072023c3859175020240ac2a6822b20d6088c193422f900640e4047870b20560fac10c822f0596418c86e92791586128c72242cb843208bc1f588032072023c385902b0a9a0b2c8358326845f40e48ba808f100604041c482230a761532111c37d08d5086680c854d0ae641520d3d0d7044505ee1c4853a81d3410c3ce8206811f05ec006808f01d2069c103c5fd03de3a843c3816c834f069c8ba88030cfe40e410c417b800205ea0d3cc2502f714ec047d175100619fc81c8fb10eca05ec0d3828f01ae081c047895f12a6256c2688958840f200c0d380d70135023e093808f223a159c2c683df120e265c2129094834f05ec09390391f6203a433f81a70bfa410c7d982890a9a254c4a7894d039a25420d3c17b024e200c8ba90390eca3ec433f825d0aca069c4af845d12a505ee093880322ea40e43b28fb101d219fc10380d701b60a9c61985b304ba05ec117871512c508be175822f136e109c4e34207824e200c8ba90390eca19fc93f85b304ba069c4a682070fdd069e6dc83eb034d16364c48999047625ea2b3c987132a08ec4ba454d9b720fac0eb408f8ebe21bc04742eb85d617743fb450580620cca235d06b02520ccc22b803087d7200c43743d387a60dea117cf911bb606946aa42199f621d9427140e981d2153429d40e98a9a08bc80c84c1100619fc81c83eb186603a442582190136334c4af89611202254c4a581050a8e14146038741082e1b4486a828f01bd08661178c3307d6406433f8fb101ae36e44af8953129e25644a6823b08d503a61f5854d20321304401867f01d2026c669895f12c224044ab858d0cc215145e085670e7e1bd410c40e987d6153480c84c122ea200c33f90390eca035c6dc80e88b1b2584480870312ad03a64af895b12c2255c4ac86610a8a10941ef80e889cf035c0e587e487d715341179175100640e408a900f10de1cf402e83eb09ce123c256837a89cf139c179859c87d721442a6839687cb0f944dd83e113650f961f283eb135d15362b9822f0896403c8ba867f207221942a6444b8002003433390650b9617ec60a858d0895153661984e109da40642a6886d19a6257c4ad895507ca1c0617682328a9b000400688410aa21534380903f055a36e2436c2f12032035c06c85ef1b721c1c4ac48658cfe08bc401886f201e15bc27084ed20320bb4432895f12b625541f2823290cb000400686ad10ca14742ce486b80020e4a380c95f129e256c48089550e02255a117c22f20aa15cc11744e384ba1594726422f9f6221b411790190cfe403c271895f12c6254c4a7895b04860f9c72644e38aca023a117c22f10a241542714851822a200c04d80b500a21d9a271c22f100621bc7d8886d09fa406433f886b20d213dc248885712c6254c4a78243211108be2b98fb1045e200c437886d2032130433f885712be258c4a989552372253a117c11509ae138c43882bb0152214428985710ad611d4283822e90a3200c437885090e30004401886f201e15cc435c86d2032130433f885712be258c4a9894f12b62404081886a90df045402891890ece12d2428c33110a121b680c867f1fea403c05a9007014e19bc94a82b509fa0c5412e908f1bf636347498e4d190e00948af4795865e1e52435c243122121a64b1894f047e253238ac9650e2a2562433c3070069219633382fb0bde17ea256c4b10ce9123e420848f0959210e1268af7049629c233fc8430cfd1f9e12687e713ad21766f08ddb076e375242bc5650ebd210e42184b389661fee0ff80b48fb73ea43ed87fb1ccd21461bf873090874064314483b849608f44f742c18582) (ReplayFast.packedGroup 6 0x2ef40a184b700560dea2b1c0810fe915365f582628a970fbc1f08b628a9331b410083fc8a8f28d4542891308ea29c2117c6fb07620efc1a58f768413123410441e583ca08ba28ec0cf0201140e2d48415882a3f7227dc29f0c6105e64da8969137226b46d6900d02f110161d5840510b61fca270c9a713263e344cf44d58bb6426a268c30306ee0dbc3bc44cd922a29cc51b8a9708eb040c23a447d81ca0e5c81a905c877b0ef423e44b383e607dc2ca8d98846f12cc2d08b0316b624ec2108b40815b02b411b44b3960a2d745a184211279123e05c898112fa25cc4bc91e50c450806100820d193a057c76a42198432123a252d153258908be636822e876b106c549434f869e0d5478743afa4ce2c141488ae284330ebc1da83c104310ed61d783b51eb90ef625283bb077a3c6a252cf3307823c4a251d2af1fba098a225c0ab07b218e4225448f9d8216bc7b183b11f1511f67968f39077e3c5223ac54718d111ae7af8d5d06963dfa038c9b31b3601c2225c6410c8e031a220c425083e2a8a21cc76301bd105620a8596842f085c591443794be2a5451b8975152e1b7448a441597b63fa21fecc671bd605646b9434598ce080c62a40138026379c1008ed285f70bec1a282031b410d1676782011bc10bee7998ea7040a36ca152c6410c8e192406342878a224ada10bc099042d08661db8f4e84232d341088b5882bb2b1c5a48adf093e2d3a087c7e71d79034622b846108c607e443140a595063fec538401b8036043c0528001001a0a94068410f814a043c00dc0a50cce000400684d5050e006c2b585310f8a0bec2fd91750b0d043e00486e302e1038e306841481a3086400dc01b014b038c0688173184a043c06880e302e6064c2af83450a663f2c0ae80a487d71c5c96880b8847f08fc1f5824904762b221fcc17100110ee655e8b18847f0fac55a823f1605047e08f83b8821f1594000800d021e1dca068c0e301a10d16071821884d304043f980570d31038e14385730ade15dc000800d10063ec405a8fdb0c221d9c03480e30706113c06d81c3068a1672071d175201e3ec42b98269207212b461283f905ee0c9c071925687f30fe47264327864e02e453c824314c10fe60c08b2287d702e4539824314bd0a1e2b9928d050d0f9663f8e57063639621e7cacb04762c321d1c0ef02020e8c0408014879303bc080805500290c9e3c0823b04922b32185c56517a10bde22082f6860b015435542f7817229741218a70848b21a441d80b9048a274a175d1eb0fbd0b3e08186ea826b0c2c1868461026903460b98008814b31bc0684097812e2534052895285974ae421741a383461b0a160ce671cca186c730401b89de006a157c04d10a903467238df31ca2361433584a501a10a1e0b5801a84d313c400d421982e6006a0f6c6410a95074e02b8100826f0c143f680c6812f025c4ce829d1301027604e813706aa0d5c78141379a320d4c68b40dd9b322f6c8a0409785460a844b74071932a307c4d9401b984a200c81c8071012e45845e38137003639340f68bcb199a0382038c09721d6458400d812f021240e410c8c25100640e40e9809722c22f1c09b801b001203742a990ed03da3104207860121ea01c20e9c09721d6458400d812f021240e40e982198cda10e410c41d3900640e404b81d322c22f1c09b801b164607b609781090ec904de00d809700120ccc1bf8bbd1316154c40190ed1055006e04b9161178e30943b9856503da200c7ed809722c21dcc6378d770abe259c4c28e4718fa37cc728813708fa006c0129059099907b604b91610ee630945e385651c9a025c6bb838922c22f1c12e8097100640e43d8876483a7074c77683291941074e1918325194902767778eeb06b2344204bc287013a135400481d3025e04242b785ef012d074e04e81d322a6074c6a381ed013a13842768001001a0024807903922ea1d5c256856f0bde455c17d80d9212618a413481c10e9e159c1f0851d18b625dc10582e083db07b4143c09d09da42920f6ce471ca6422406c83531c9d02760e9809d0712429204ec1ed03a6351c04e41ed83a60e241c1828708ae39340f688030ff63f6a0f6c43d1a8e403c81c880322ea0c2c82e870b101a07b2143c1d3071210f4948856f1a8e19b4000800d09f641c425882af1c9a200c3ab905d1fb607b614381811352268c1f181ec850f18a472390910ac60a1c0f642af896212bc8f683d50ea61014227428787e63be211ac83d08ea1f741e441d38966074a047c933011e24fc1f18946840f154c36641d383a613b427082ed03a6403c2258c2522ea40e410390930c5208d427684ad04d313b492b874e846b13b4807822b87ca1f3a103ce4d212618a40e9900f09da0a1c3e741d383a6309404e8e4c83a7424c314880322ea40e43b2825c812f199c000800d027617ec2bf82fb012e05120c0c56307fa328204bc181012d069e2a9859e81c3210c4c98971049226a206ec565046a0bdc620824b048e48ac421409d9f621592047c3ed07be2502031c0b9059e0b02023c9170c610026004853b00120004006804700c6081a023c08f008e002406e80631a8e403c81c8803016a1c2c1c1912d210a435c207895312c6253c4aa82431659018e2b98008808f08ac004c00901c2011c7e185fc808f0384004906b081e03744b18fc30bc1))) (q (q (ReplayFast.packedGroup 6 0x2082270c70902e91336199837d0625132e28280b4896f0dc405a44159c8a39541018e36868b10547ef4221868a31b20f8c22103e2143223ac98b1d8e12da21cce3500e103ae5338a7714b603ac53a440586562aa2107c20f1d290f568428070878b0e9c06185c0876f323c64483b719090eb608e8eab00690e1679e8cd086eb04f43b5420f9912363c1078e7a86371dac0a543039cc6176c73342f58bba098a16cc2bb22ed0a2e2c983d484fb0ae40f94209964a1314593407180e207ac13e8071062a12c4104928884fb49e4038420980e20c541308208846f3abc18d8eb482fb05f460441eba4ae07ac19292a883d7320418f8e6883cb1cbc131417d909616bc5dc8457123501c60f2807102fa01ac145417d80e209f4038848d0326132c7dd850f03d606dc3bd823702fa11c211bc1e524e600340f581bb036e01c42658193258a059c27a92c5029a1dec14784cb0a1e12348c58f1701ca148411c80db089e0df4197863923da0eb410c8597099a08dc37141eb80e2132c287848d1f76064c0f585f308e200a40be41eb80e2132c28785131b3207940068521258a059c27a86fd02d206f40b39273032608e40f586cd01b21c1a145c82d071614e213ec4cb0e520984718417d97ae05f45f1422f9b2a380c0a88c8e83cb08bc035839b045e06ec0348481039607941cb40ad83e202b2117c22f00e200a413e417d82fa0efc5f8427d8e1201c20f5cd8718fe07ac35e422f80e212348c580db0429079600a87670e4105f65eb878d18622e9a038c07124e601c4155817d00d601c40be92b301ca2fec12881f703c9080678a834b1e4507967f682d10c6e06f404d8f830a260154916417d873601c416886370c720ccc1cb836f060625fc07281cb20ba2ebc2178661023b072c21c40f58ec610bc06f40839faa06f2038c77b010606ec0db828f00e2148411c811d07163fb41c280f5078a32c427040f584aa03d40b7411d810606dc290823902fa0804117811d1962079208ec2390a42151c343811d028d08be0be820101061a1c0db8521047209540b785470296047608e8818840305f404181b10de505f6038808301ca1a1c0db833306fa00c40be8623177a0aa406d915303f21b84227417d86661a1c1be8031001a06c437483070c0505e695d844e8107020c035808302c70db404d408380e2148411c808302c605f40dc816f196205e40f2c9031326269c23a896682f30ccc17a837d02de32c406c870702f105f60b18083047207940be8bfb037a32c40bb869882fb01c4199808303ca058c11c8bfb0e3a06f465881770a2646341ba92490d261c1c22681dd02f907960b1816f035a1264130825500e2039429a918b03ee3f4c42283ab03c749243cd817d0dba0ebc05c41dd8b7a10120bec22f0d120ecc73641638902020c290823902c62ef4199854702fa12648ce417d825e042411c81bd02ee1a641008635044209f44134163810604bc084819304aa058c60483330c161a1c3c8835c8107148433e86ed02fa06e40d98cb103ba077c0798643051607940ee808303be46b4598850304c505f60be849905b105f6376867d00e206f40be86df0666078c34380e503f216a20f1c669235a17dc7cb81e30b921ff22d4c2630a9a16a4323901703c51bb6240867d00e21bb437881ad0de7212c1ca46f1837a05f4072835d185631fc7318d870b86057c4b846ed8396420c199837d097a1bae01886028cfb072c33e816f09ea126429a467d890204f40b1867d03790b660d682d88dc739dc1aa8e9883cb1cdc0f246df94f60e5236ecd011cae0d2c72d43c5813601e41e240f5825e042407a46cd875e1332361c66910711af672b8e670f1e0efc72f40f59f0603d2358c0df209e0162355cf21045e1f621d0c84b17663b1a038c071036206cc1d0809b00aa026c03c814e8403170c1008d830406365234cc993134e240c27f89668cff47a473343a1873601c41d0918d066519ae6c48e7302be32021d0c071035a06cc1d0867f06662ef4289866a8d2725a44ca89b509fe2412335c33301ca3d841cb83010cd63e5c10a905d176119fe409807102fe420c038811500290e8603881ad02de0ccc84183a1036219f60bf814e8cd705bc658825d2491198603480148c6b08840f9407180e201ac03481bb039606e411c863502de32c433089ab132602544d2466186660e5c18180148c6b01c4240c12f02121202305cd8718fe00643054623874205ba305cd871cc631fc5ce8e588bbb1fc42a645c1a0ba0e9c23187548b5f212c5dc850d239e077216cd19d05b1165e66c8c311a0502b609980ac8acf04bc0844421967e24d457e842116a10f16343814680e349ac116807081eb1a1c2d64071a4d601c424c81b717f6095413085b30ce6039429a81f71fa603d48f4835d1ccd0b663ba81dc80e301c40a6825504c205bc2d9856718120ccc8f48e931cee323c74e8e7f16460f1416c4071837a01c412c85670b1a32c4147877b01b6165638387d68b1b04bc0a18109103101c60de82390b66098c38e85670b661a1c2c68cb10552036c7db870704ba01c22c6c819028d03d619980e51f7614d41cb850f0602134407a88228b074104324844a8aff015c5db45679fda1e822a4d03d2065054e0a9820d19aa054470d4153841a057c0a98c72868b15241008203068a359c0ac8da4896f) (ReplayFast.packedGroup 6 0x4de06d813684fb0d9c2cc827d0fca09aa1b3c0b304fb2134135c27d04d50d168f586f903110cfe2db85fc828305043c54321893617c43b48792863b075c3f184a08623458c2038b9e85a70ffc188410d821a423a10ec47f05a5077e10e81de841311ac6a48366826f026c09b8230823f13f4104811f1ca1016602c81c48637119c22f84f88413456c6358208820f254c4ac895f12b625444ae810708890c4e429817485eb479c80e89e485c72bbc55f8243164d0b862438dc8847b091c11e89e681ff03fc4a642d983d60b5e8bd9278854b2f2c65f428b86a6211a140d0931f96115c265405b8812016a13ec111045908360fa82e1041a374a0ccc6a303320fec396853505ad09ae0b78113045907d634b918683e307c41358281063e09f20f8c38503e207d46ee41f183e2081464b83211d690a065318cd484fb37347b882051d7109ae18e832903e232441028cc283eb0814766419f8986111a0ccccef0332067a0f8c82f06520c7462e4199833233ba0f2c1591d39078e4ae895f083a25920efccbd196a0d4462241dd95521faa07ac0f501c5072613e875a833b276c4e489df0a4a275207ac0f509e20dfc12a833301ea06740b7803300621b6400686eb1061067601886ee82db3a4c71e82051b1905060a0842b146103de94f851123220d0207ac0f701ea17d42f685f309da123401890bd02da14dc31e82b902122f5c5f18bf116ee35e436d86a103ea2f3c0ce86ef174d03d60188c1703de00c429d803101e906ee4eb8c1f13c106de856881503bd06b66ec860918bd051e4f58a1f1442277485889f481ef00c429d8031182e40cc018857301eb15b42ba837f071203d409380b30666051c16c878901ee025c2ca414781661b6416c81dd09460c4c016851c81eb00c429d837f01ea0adc05980d701b6033408081378afe085207fc95112ca253c858896281ef00c436c8cb12106051c94f821481eb447c071c0310a75031e621815919d5020e4a5895112ae14944ae4031810600c40db80c707aa05ac09781092072200c0ba848d09be483407280070b59031e01884f1010606dc0b7812f021214c4299800d0aea15b407190690896109406340e38062020c0db908501c503b6152828b0ea500c601880830ae603b406d84a481db00c42b9848d01da10da018c0ed010606ec0d8800d01ea17f481c8fc3066602d4268929b006103d6076808301ea06ec0d8800d01ee02d41be868701fe132a07bc0ed01ea020c0db840f01ee0a3c2c285e1138e266c13589be81ff1afc1b840f78556020a07ac5310a6603b40069085026d03b61ea857307aa020c0dd80ed01b63f0c1bf883503de2f5c5c9858b17e630a2076c00d0a6614c404182ab067e098c3f882bb055215d42b6843b0c0e06b48428583100a0bd2041c0830ef603d2041c0831f8603d2041c08301ea003400d812f021202ec32a87c48177135c25e83328107020c13080ba81c713c4402816e817716cc07a40838a6203d424a800d171e3f0c5fd80ed0b6607bc94d87ad0cce16240e4856d071220d41bf80ff0ba203dc5f18bd7010604bc071842f196202ec2ed83b1185903b624a85f3211e15c42b585890b621d240764083a016020a09dc805003503d6842846501ea14cc7e5813b08ca03d400685330a6204dc88f82630fe20aec05985750ada15cc1bf8749066606b4229854d03ca0a04303802d04fe07c432781bc835b1fcc2c990690f8904de8ba801b0aea15b42b9837f066620144c58137105503d6842846509e203d40dc815d890205ba07ac00d08ca15b41bf831b016613c41998255047215d487f83890a6214cc09d8345035a12cc0ae9069054a0c1c3e283a501e9057616a852108fa1fcc0f1821901be201c7d780c305c649241d7821102ba106c082910323ae2bf2171c06305c511f65f18bd700c62f4c5f883bf075d078e16a87f30a3a15fc0f1434582de06f427a8622863713c40ba9085035a13c400d83330b2e420c25e83450635119609d84b6886f03948c588030ab104ee006813b067f14cc298846485c70cfc171413b87aa04ea212c5930f890cfe19f8a9508562aaa19fc42508522a6a09dc5fd0662136c24684c1027613cc5fd860b001a0cfc072918b0b82454c6cc85e70ab211f40fc87db01f2086438684368c17003419f860a85c70b8c54a460d83aa022219fc5330a6213b43ea833e8c1713cc2fe848d01ca1a1c2e0909301b206f223ec0e50ab203e423e45e7865e1c422eec96d13020a544b744f389e617f220dc41b08522d522edc425083e10ac5b542e3953629ac1718a7281bb3f5406e419d89121892002c19d00090a5e14b89f28a2f0a9c827427b84f61ab20ecc51703b1170608a87e8811b056404645bd80161f422d7c60d0bcd16a611c87f68b2f1eac0b941a1834236221e2c3c508b6417213bc4b31b2d066e0fb8d96832f09dc0cd81968343395c0d08d02852f0a7414b82a315ad156600687c10f2906560d08c63032a0d1c67a454787424ae439544b7896e14ea220cd951cce068468741d983b247aa0e9c28703a613a21dac441076a2a5229cc1f903ee02a4280427784ee065a270c55903c112de1ea800d09c212640dc81ad231612da270c7db0172138496285e089c305ac24084e08a6b2eb436a450f82fe1cf2152c639054914361ef83ce8a0b0cbc1bd44f582fe)) (q (ReplayFast.packedGroup 6 0x60c3858009041e47242fe8171253616b2107c009251a214a102c03d001a1cf2088cfb1022104ce06084b30509044606d80c1057200f4006820f0ac614043b28767040a0b2c14482d502660df43219043095a0442102c0db09660174102420f801a030406d822901ba083c10284b28453199c11482891f661c9a114c5b52085083e060800d0512410c3098394840b3fbc7d981f704fe16448ab8bb083c7078c1074169a536421a09fc20509a9046e8a985b323ce3e4a049c6410c720e3c09f406f866e430c806838c800f03dc29e8511182e15cc86e8169000e40cc0378a1301b21e6a037cc1701ee1b642e080d901b63f04250400798660e0433680f70a7a18f40b48511182e00043d783830ada105c0038aed070a290c0378ad10a4a3c5c579406f8cda03dc29e863d182e1b642e087af0235001e29e8511182e1b643d78093124e2c7403282a10a5a1964878806f000e291a049c521012624c415084551e2e24b2049c417020601cc296806501261a34373835f04520d821c0c6d90cda03dc29e863d02d2305c1c1856d141230cc1c889fd142a1964000890b0ae60e0411c82610efe435c0a28db712a90e062b98380872319b431e83858ae606dc130838183de17f20b4d0dd0ae647020adc4f124e205a20a8c48502a1048624480190416056c0904369892a440490085eb10650d9e3118174836f118428981b686cb20dc7c8435b807a0e5a0eac031038d05460128151034505a60b481d486ab03e41e9434788020d6a163c3db07ae18e432084130c4d089682e82188343159c0b740f781ee14ea0afc70701b2036c0d08441077e1aba07bc48d09320d1c000849701ea15d42b68499092a123422d845701ee057c1b392790c8a07dc658897112aa26ac15187591d6e02a41128355135210ec1b2830282bf057c93c895512e226ac151871d01660b1a0afd2210f1a19ac6588dc324f21a940af83bf14fe080c163c789058d0d9e22d8ba286ab488474989ab0b4226a207bc001092e03d424c8495091a115c130836701ed0b1e2e182c70f320d5406d836886cf05bc87f825506ce49e41b6d2610cfd0d9e055812f02120ab406085010eea16b207bc26106ce1264246816f0002125c07a84951796095465f91e91d26000424b80f50ada125422b809923d20e0c07b868886cf035c2ba81370002116c24c848d02de2e8c5c4849701ea115c1c983671052151c8f943678002125c07a8393093212340b7845f0ac604bc08480cb0ec90d1e0ba800886873b6476f83471dad05c609685ef02e10cfe66081df063e0c9479d83511a550cb6227866d07290c6e4358390833f067c3bb430b866e430a173c12d02e907462a281d085c331a436786910dea470c049427d89e60022135c32f177504c64e48131129908b6258832f25ad08a6216822905ce2c7419b8b3684532d0c19b8b5483e313bc27880990cda113c06d81f0842f02e41f083ce83e313bc27880990ae619b410b8169026e07c210bc4ef09e202643368573214a113c0ea80d903e3071c0eb91f68133085c59180990a9507560b2801a805f075401741a3803246920b1c1150ece063c0c687750a01057e7208c7b02be360a0a7c3a10f7a0d0a09fc229028904de06c844e822f3364621815f1a1504461bd85470e45043609f8cba81d314ac07440fd8556071a07dc51b0319022e77a904f031101e631991aa80d70d347a240598c3e188474f40459d2e187474c40039cba397c7328e591cc6000c733403f87a212e42c785d6807b00f401f82b9056e2f8c02c806b01b2035c7e1804517ad00f601f882d007a01e4849803f056e01ac06b878d012e2f4a03cc03d007e019e15d82b70e3a45cc185403d807e45d401f80fb021204bc03c81cb00b2019c797808b007a0004130832f0219022e01e808b025a00fc084812f02e209842d9408b807e03f4345403d80f2072c0a6803f021204bc07d82b905760adc000808b02220164035918900ce4a340118f2f0a760cb41708ba7022e42bc01e8b7d03460a0a08bc00100b201ac03c803f0c7e036429d80fb021204bc0e580671e5e0444946918904c22f8c2278db9065e10d2088c03f021204bc0b7811100b201ac7e08fc5000201e401f80d90a7603ec084812f0396019c79782b7035e2e5c93082dc822301640358fc108b611647e2800100f200fc06c853b01f6042409781cb00ce3cbc39083072016417415c82b7043224dc16e4079807e035c4164059905a00fe13e800100b200fc03c831b0459026e066843e80fb2a5c2938a9a80f3058c02c8331070204da03bc327047e018c1f6850c807f0164000809b236a01dc03c82f1029e0054236859900fa42f401f407d80e248c202cc27d00b2026c37287be80b30164088809b045a01f423383cc822309ac02c822d0226044408b8cb10f7207c43e3421d9c9a333417b414f81b60db428e4059843a0e040a780b3109a01620a7c5fd1f86132c083c45708c60cfa02cc21d0716097c13080b3029e3e9419582f3210a1e1422c845f0f7e1404080851d019a030c02c88590e86041c14181410ba9087610e827d89ce213210ec55d01662134059838b04fa022c0a78fa5065642141798fc308b2116c22f87bf0a02040428e8539019a030c1d683ab0976016442c874308fe087417d83b480b3445402c414f8702026c03b8079029e) (ReplayFast.packedGroup 6 0x3a141a48351032a34d40c682ef062a0cac6258d3f004e312c2428119022e068a0cac0d91f8d06360c68e85069a0d247af8fa51bc506360c68e85069239ca0c6ce8506a203647d28ce682f715cc3c3415f804212d20aac0210f110526323835481030204940414380561832089c14908c6044c22b84e10285051e08c8194815b072c0564131822a0f22068c46701a104a60bd838b0061034e30285f88127154418d4087860a063203fc2610bf901d606b81c0807f3adc87f8093007e1ae4221866f211630cc88f914d0d02485406b812719a632c407f403fa54e447c06b856f184a447c94b8093186643fc03a843d007e4a443378eb7056e334c42f812904f210ec1fb80ab0eca0bac043807f063501d6198803f184a447c94b809306fe035c111403f986600fc05c911f051e309411c800113ca242403a838913c218bc4ee4075986600fc05c8eb713a616fc4f286530002242487f894d012610f44ec908f01a6278403f9053026227247018e010c320e0c03a89da8253062c0c78861060900fe87f803f09264a9c094403f85e200fc6128eb70cde024c88f80d7016630cc15b914d0d02026c0a387750915035619e859c807f309475b80b3186643fc88f81550406115c0af80b3056e19bc2b785b1007e0f3404d403f86ee040406a8219007e10320afc1b702aa0adc6128eb70cde15bc3ad80b3186616c488f820f0706057c3f983ab0b02190404d80db06e6434a107c31b01b63fca0afc3d702bd080e94882b70cde15bc2d88001001a08d4101415f813205b20aac2b7184a3adc337856f186616c487f911f09ae4534340809b01b6057c07f88150dae496c1dd815484071fcc10141b7856e3094337856f016630cc04990ff223e0004006846908b610f411a837f036d080e06d8218836f0adc06d80cd01ae09a43ae40938ae6024c87f8c330cde3adc6128203036e00040f741b78d0206da101c3150ae6437493c41b78f9225c2049d11f21fe2fe43378eb721fe32c42218c25056e06dc0a288270126118c2dd41b78cde1a0475b90ff1962262c22181b7223e080c3cb8c25000203d403f872b0635080e00080310362212c35a41fd87b20f5c25c830e83db437403841b9996205bc4aa41ab965e149c599412d88e20022036c1fd1c85019e022896480b30054077853f22160b1a022c2c100b20112014c4a9005204b406b80d901963f0422d928d024e3f14010878900da03e402980b30a721c2c05585fd05aa08949598937047e0d0a014c067009e06ac0148125004202cc25a80c505e602140168333072906d618a82d8835701a410241a194d629cc14a8a9a809f0684059800d0042013c0338029206e005401084b5010a00b406c8333065a0e6a002ce411d36389c0028e9c834306ac0da81a10c023f2c22d81f700d2366424081ec8343424c84885fd035606d4848903724f2178416680b9082a260c0708fdf20de1b0419940678342019c81b84810035068603381a1090205ca0d0c15b2125019e014800d004202cc02780d90196005408080ef1f4a158c199832d0725008631f813701b206843228bd70372080c0338ba700422fc45e78be50782466434e874504a6035c30f8bd280cf01840d0864517ae019c0dc8b8b01ae00f415c82bd17e22f3c5f28bc317a60f0430f8267000a2ba44918aeb08662902101c14d0c8a06e4084863f057619243c69063211a2f8c2fd8bf1179e2f945f68bd10426186c2ef8ace8343068410190370f19080e0dc82b703422fc415c82bb01ae2f4c0f985dd04062f3a0d0c2f1021204bc7d2816e80cf0424097864d0c7e06842bc8067230a05ba033c1a10372019a0d0c57317da0bc40d041b982d604b40dc8bed1f8606865eb835301b22f920b5c10902d6083c1148ba717d22f445bb81a117c6176419484cf20ae0992114c20f02d60aec15b823922fa1592107c20f0be645d2107c16b22ea068615d8fb3021204bc32482b70a9905ae084812f02d64a3c0d041efa10a03d20f1c5692256434a0eec0b914ca090c53e418583ba0ea20b8c03d0729031601e800d0cc1029614b80a50189044602182ac818b29f44f2829314dd0296141829b0542299a02ac80b0149010e06082b9007a00342ec80c504c2096405985010eea209c08880550792010c0b8818523d6049c3ff80fb212e118422c8469196216bc0fb828901ae036c8a981e3223a08ac1798332830b05c406280b3057200f400680c102220f2413082590a021dd441385630552061410782890c82190c3078f97097e12740f78321038e0ccc01e80d922a60e4a107c259007a00340fb8fb30b22116c36185f70cce0e5a0b8c0c50166140408880550eea030415c803d001a00a410782a9030a05c406c82290ae616d4139922e84530f540e341718572031405985010eea044410782a9007a0034060856322a605c412c82b9051211c411481f6841f01540ec80fb08e1078e65881e28223031412c813301b6454c05985010eea00f412f82a9057203040068563022217d4107828d0a0e08a62b7920a841f003413a81718b6a184c1cc4111801a0e5c333811103ee09d42918641101243aa088c46908b640fc41c40c582e20ae40608205022200f400688031f62403c09986150552035c00485bd045220fc107884b0f4a0312114c5fd208640fc0624171857203041028055030e)))) (q (q (q (ReplayFast.packedGroup 6 0x17244bf8307028a09ac0024037807a2434081866304720b2436586bb007602dc9119149147e04bc00284c10bda17d430985610a8206ba007c04914aa00ec6198a450cc6003c4b48419241a28dc0978c09147a08ec3c28036801f012452a803b18662914331814d001e00140978bbd101e021401bca4f007a243401d8c33148a040c1648e491c9a1b2c1e386bb1c9645241d48078801f00f4486803b186629140818049001e00c452a831509820cbc19880851816158463e8e531c92391c2a1803700720bf424181da810b091c51b4079a0ca28f2007c9cd0092295401d807914a619a41be8a4d0a8a296461c873f222e003c528407994b200f44868105007627340218a3f0536438a024c03b007a2434276838914a6041452c865706fe293421484490e321a3c02489cd00ca039a024c03d121a041432b842908921c7c368803b0cce02dc01f8a45009217fc06485cb12d21c3c51e40498472025201dc03b010a291201dc049007601e41c48a52810b00fc024c049148a0214529807980f21d842148a58810b00f44868049148a040c52a8a5714b2021452682c703a102161be803a80f30b1c52b404994aa295c01d804906fa29346a385450472094412d8a3d146e25a42df84c50ea22962024ca550076295c40b881b007a2434529810500f225a42628091047209444888a3d146e293c0248a4d12fe191c04240498b7e0acc26281050862196c2a28703071a178c5e08fcd002e1ce439f80370d761d3437a80a30bca0ba486185a30b3601241fa8509021619ec10d8724810b094483481450156045c0428866822f0c045cf85cd016e0eac04080148123295c52a807912d2131401e890d020a28dc1258911012101e652b825b201e293c1f38a590b66478c749403b9492295c01d8a530582295c5248a5307e200f4486810500f100ee08b803b007e05c20cfc29f0bf1045e52b803b1492045c336844f14920bbc06781eb24f203bc5dd4117949a00f452a82bb24c608e4048d00f149d00ee52b8a49033e0fa452783f114a600f4486803b148a040c1c18a550986403c11c87770ac228dc36586330e9a0ba452c403b94ae29240cf83f114a60e0c1f48a4f05de0b2c01d825b201d00ee52b8a4914aa130c01e890d12d213f401d8117098e1cfc348809100c238a2165c0ab06de0dcc1888100833f292452b803d121a067c5298105059601e652a82d305b225a403c824b146d0b6652b8a4914a6096c16c8c9313990b66261803d121a19748a587190e7614a452c42d3948a0b1c22e42cb833e294c5248a57058300fc52282c1148a3aa451b419f833e0e0c52a419f9492067c52291130abe13f44088a56833f00f44868a4914ae067c163c249146d0a76163829d05422a6a163ca21053e2772160ca37053e296215eca97185e2d6a15dca4514aa2934264890c8397245454b8a7323962a2a00ec01d0395016600e80588573007418242b7803a0da2158c01d058d022e00e808a852f00741694293803a0d12148c01d070d026e00e809a851b00741894285803a1f2a0e9c01d03a50a0e00e851c82630074098427f803a0e8a13dc01d05d509e600e845084e70074256426d803a1452134c01d0a31099e00e877084cb007441a4253803a19d2121c01d104d08d600e86b281df00740774229803a193a113c01d0c4d062600e818884270074303420f803a161a100c01d0b59079e00e876483cb007421f41af803a10ea080c01d0201065e00e87f2832b3b5c76e8da9193e09b476d418d803a0c140c841219b72254c4a8894d129e0a445434111a0ca010c60a82590bfa4a0c3d4811124fe010c05290651fd209642ec87db1c8a397c7338d871cba12241d9857d0b561d1c350812118fd0446619811080e7040c2a2807305c21dda096c01d025901e660284c300f105ae28980f781ee14f20acc01d0f0504d61ba859e8227000429985310cce15cc0068838800f001c29d40c786de04d2027c70b0225007e18d801f06f50016658814d031a40dc6fb816b009e031c6859185214e0ac47e58e9b08f6424422c845b000a06547ff8bdb03f1031e027814d1962031c5fd8e9a818f06340a68cb1206e0d5c6fb404f831a053465890371bee05645fd8e01018e32c40a6804e82d732c40a6909102d60efc928418d829a32c4645903719022fec646804f018f0d5c063404f809e049a0b5cc8f03ca380a0abc115002a060c7e04147803a1f4c2d9413f827e0c7c18b8ca8827f079c7864087803a021a09cc5d3032e051c10082de82131f04269409385e23bda046cb050a4e2c02010c93d0a4e24e200fc0930735007600f8fa502d62fc45d38021011a2fa45c9801d0c8a2f3c00f810917c6063409f408d85e2007e109822702120234260812f003e06bc0b9813921222fc209cc08d17a2089c08481390d29007e5eb801f00c2089c084808d17a2055c5d3827b18461a6c33c820e811b08a40848227098206bc5bb8025046a2e9c046802104f508d65eb80210dde0e7a114c03d0326042411384c105720adc010822901ea06bc5bb835d004a2f4c04686ff174d08a61cf8bd6844f2fa40108bd7073e2e4c1a58bdf0a2217a2109c0211725083e5e28be2809f00f40274203881649ec7d74201869e08020e5c227104d06de01e839a831b0c54177411980ae158c1a041178a42063408c8195224a) (ReplayFast.packedGroup 6 0x184179849102e9018601e8007071203c405480b3001240ac1468085001a1d9c05380e3010212cc16a8d97014a212c048806101b20ef403c4091816640ac0548007007a0e240718085014e00343b3827d00120534078828d010212cc16a80a5015621143a183a70efa0652040c7bb00ba061c0404085807a001c1c480e31f8616cc95e8ea122a6010c1be911701b2036c19e927f010302940fa407d88ae133203cca9b14e6072c15089dc806b0014090402d94e62a6c549891500fa0b3a003c2ef007a001c196802d06de00d403c804901021a14127820906460ca4086408180f2001c016804922a600f4196836f1d6212c4944875c80f3001c758853b006a00f4196802d06de1d745c482d7007a020201ac07900690206055815480f3001c01e832d005a0dbc024875d000e454c01680491fe600f4758832d06de01e490682f707aa0f2a03cc0e1079601c43ae4049818a032c0774035807a001c196802d06de3ac429d86a7094d00b60039163007a0cb41b1844f0c7618dc8a98eb11fe6003417785b30ac60dec016913704322ecc02480b502b204040af81d3013600d47d784591c6246740e2819903d6282a024c2ef22a600f400680f1015202cc3b3823f055e037c04e868717ee4a240ba811e805b00f4006856306f60e9c101808100171d9c0804007885a00b421683a70122024c00382ef0086002c15f803d001a036c2d980491f621cf404281330f6a0fcc0c1829c8093024c1778048800f024c1778007009302540f54007800e0bbc06d80d90126024400582bf085a00f40068803016a3ec439e80a7089a09e40c08085009201e41ca4085847e0fbc10b4079908217f403c808506f5001e17780cf01b60364049809100160afc216803d001a4af42d9929b23fa094c09f80a50146200c05a873d014e01241ca80070ef6021419f4007a53616cc95e80db01b210b42ff91c90b8a001c24e81c517660522051cea10b660bbc06d80d900160afc216803d016609840a3828304de0de43ba80b70729024e051804300160afc05e835d04c2024c21683a7007a003406c80db05de02cc14187750ac60b6c0b880b70d5502f605e80a323fa010c3348093012210b41d3800b057e00f40068803016a036406d82ef014e01241ae8279072a01e406483b1095503267948f1106ae348a05ec0a323fa010c005842d082e2b045958adb017a08ec54040bd96660a54302803d1256040c32c82c502461b3c0d586c5070602f458d40a38126024400582bf085a105c01e800d23d2032490680a901c20a0c05187750ac60f8c32f8a4b163624ac59592130f3d032615f91e905ee028c1f18b3312562a045958103053e034a051c0b9166a24bc59e829f0206196416282f908e5024e00582bf085a105c01e8b29163e24a459081030c0a024c59380a305c647a40cf8a7e81472ca415f920d01c247a427d8a7e8127002c01e892902062ca402191fd15b22afc8b68a7e8123024400582bf085a00f400680d901b60bbc04980a301660a0c2b180c923d216cc7ae8d5b1e660d2c1ae80dd1ef90326021835d05b63c82051c00b057e00f40068803016a3ec405380e50cd2010c024835d072a3c4c692807906ae3cc2049c0cf0122002c15f803d001a025412982731f62115c230929b0d8647a417b8f008123036406782ef01222f2c04a825300361a1c063809e81230bbc0f5400b885a002c04980d9019e0bbc051900f019202d40538fb1089a024402480e51c9a333411f857301cd039617b8e4c81231134216800b0126036406782ef0146403c0648fb11006036c01e800d072a0244072807902560872072c42d0016024c06c80cf05de028c80780c9074e3ec405a80e51c9a330404680e79982036c1f280d9109e11342168417013e0d5c1378bb319721844099823703f603aa072caef15e22be45798af5073a149c7c3409188c6155c1bd8bb3026602442e384af199a0bdc32540c9816a029c01e800d0e7a200c5e5825304e6115c22680c704f20dc46d3815707f1028e059828305de0364005842d05b64922005c0930015025601e800d0166033c141856301de0c32049c67101b60b42048c093035d00b60518094801710b40168095001608e4216921d008647f4325809101920f845878b07156e2b542d382990d6d03265828afb15fa2b4c24f8ab4816f3a848488265031a07d40e280a4805b10b405b921d0cd2010c13c80a7005a0a0a05bc42d014702ac01e800d0506033c016856304fe07f423183aa812b02ac1eb83db0b9a0eaa003c03d001a49f4003837b0f8a05c2049c26d0676185a005d00f243a47f40218669085a00f400680d901b60bbc0f98205001609e405a80f900920e5403c80930bfa4724107837b093a01743a181c513fe28041f089fc8127002c13c82ef243a021404981f503be0d7418f8091064a07ec756409194ea0f84539408584de017419d8085041e17142fd40858c2e13740969093038901e63bd80e5021217f438d837a809303e401e800d003605a40a581ff215a1b4c289817a807700f4006803b243a0cb405591630ac60c240ac403b8b663ac4094900f00722c0c582808d14e616847858fb1047d00e601b83e3161e29d458585a1085648d201bc0b916322c5c21585a72469003e0248a55007630cc522800f04c209644b48a3d146e00dc52790690f0a)) (q (ReplayFast.packedGroup 6 0x13949498573007e00bc0e08cd300224222017c03f09e2014c010816509de1394949857300e644743af81d703e200bc17b407380f200fc27784e509e24a4c029801100e6393203cc03f09e24294029802109de1394949857321120bdc2b9802102ca071c27890a509de1394949802f03e208ca029c02109e215cc852807300a6027a039c4ef09ca13c494988032072079c0f8405385fe07aa017cfdd0d8e3f7a010c4f109b20084240802e8043036475884ef09ca13c494985730002003404c873d01b2014c1768020805f032c000800d00e600bc058827e805f05f40178c0880e7032c11a8001001a2aa40398553040101ce554814b22ba0052004c0b3001101be4008cd280d70cd406b911c808f0ae40b1403b8e42056201bc10f006e044411e89530476253a01cc0cb01820c7201bc9d7129a043c120811113a5008e059815e8043008c010401d803a08d4114402d84ca199c00081130ada15cc5c49085005a43342fe8f970eb20a5c0e48cbf230a09843338267000a06e44b889ab0546035c2e1402da10a00042b980f50bf900ae2b181e680470a2c0358f5a80430d947ab400fa5621a0a003c3af0341000e0038003001e0aac15480230042445c21680c30c7218dc334837d1e2e10447f4802b00ae0d0423082050eda1532015c021018610b488b86370822001c3348023071204040f380a720ba118c22d82b505e61332010c00f004202ac01580cd020100ae01580f3004202ac2e683db08b6008c001800f007a001c1c480e301ae3f2c09881c08057008400780db075605e2010c00f01b6000c00782ab051e001c1c4803d22a60df4010802b005a00e401b842316a2149c2104039960a2d7c49e8249008d00de01e8003001e0a3c0038389055600b41be9153055200dc5818ae116a601f45ad40378006003c8a985b3055616847c98f05049200ea015c021000e0df4227865122a6008c001800f05520aac147803d0712038c015842b007100ae2d98037005601bc247402b8056092c124899c806f02e401b89c7049a00aa01cc003001e454c2d98023055600f4003838901c6479c08d80391f363c1401d8527048e09244e14021800e0df4227865122a6008c001800f05520aac147803d0712038c11c8021005602e4247806f085600e2037caa7155e2a3c0378918807302e42d991e702363e6c1f18527153d00ae2d9802b007216cc08d8f930b4a00dc5a3894900e62dc2015c41f08562c444a28b6107ba2db2010c239000e0df48a98003001e0aa4155828f007a0e2407185b3005a00ac03c8f9b011a0084023852715ca18c203cc2bd00f22c0c5708b5316be01f65a08527217100ae01e8003001e0a3c0038389055600b48a985b304720df4071802b00f22d4c2118b5e80f3168491f8047160900ae06b8d0f06b23a7a011c0070006003c154803d0712038c06b802300560bcc198845902ea026c0598775031a0702023cb5d00e62d0a01cc03905861b3c36486f50e66011c1f1807912862d9c5a2830b16c101e6215862b2096149c572404780f2479c023407992922dc45b6830b168d011e21580468057008c001800f01b6035c00382a9007a0e24071802b01361dd40e080618a161d72015c00f01b6008c001844f241a033410285b90519008e00780db01ae001c01e838901c63e94118400f800600f4003838901c6003c0118029108a070c09282f3007a00a41c480e317661672011c00f000e00f48149037004618e4334837d089a0a0413180291f96424c08e904f08b6420c2374023801e3e94003837d050202cc0078fa5089e000c01e80070712038c01480cf21260ccc09881c2801f000c01e80070712038c0df80070712000c03080d9007a12040348205001a1d9c0af87751fe6454c0248015004604dc31c92bd0056458c11c856301c605dc7ea816f078a0bc410c8045001d00ae11c8193007a038c18a81bf0a9a05dc02281850056003c10c83b705e60cc400284770e2e068c6ca400f807a003c5ae8b0509fe24f2030c003007a001c1c480e3038d002e01e800d0eea05fc005402b94fa2abc51d84ff1231000e01e80070712038c03081550056000c7f9904f014a340473283591cc1000e03082830eea001c1c4803d005601f40e7920d001a158c03c8155108a0214071808101ba167417982f1080a0cac22b83a700061db400280968103075c0e791fd082e3edc0528081074e397472f82f106060c6203ec06105061dd401e800d0ac6033c20b807902aa00ac4228085000e0e24071807d09660b543a1808105e60bc422b845b245240bc10083ab089a0cac0ce81af173e08842eb807f0105020616d820d033901f61499203010d01e601e806102aa00ac42280070712038c7e08fa508b20df406a402b80c2036c066844f1fe6040431b87750056049c7e0920d08b2116c13d82748057036c0038389007a018406681010eea0554071831500f2008c015823105e60cc423b845902de001413d80e919a6364c0d18c8c80f3018400380b501b63fcc1c4803d019a04043ba837d089e18dc8a98155010a038c044919319a608c4179833108b607dc5d1920d000a25340748959203a3a7a030c007007a003407880f90152029c05580b30ece002403c806101b6035c2278ff30c6e0a34156837d0f4e16f413a86150f4901e67e0928d1f4a01f2030c0b30012) (ReplayFast.packedGroup 6 0xf400e82ad0086009e04481411d31007600685630eea049c0338eab008a00ac00e91d11462288402c925b07be28a200cc0cd00720062011c707007a003400080090202158c11c800f024e000c01181550445008e3c587e0801f003c07b4017819a035c06d80010b1a0134142400f82d6003c06d851101ae421410a400f801e005c011927f04a204cc1288001024e00fc14882b701121a9407f4023802e08e40078003007a003400c81e50ac6008c20b908501ea35c41cc857324f1008e0008009007a05547554019819e030405281411cc1005e166800f000200dc72280a5008615240448e54801f00040048127007a014a000c003007a003c11c826104aa096c00c8017082e03640118027096600042d990850dde03d4250843505f606ea013c023001e02cc00b82830eea0ae407d80328003008c00780b3002e0a0c3ba80cf04aa00040138fc502de080422b82f2804f003c13085b3004602cc00b82830eea033c06c801904b609540008027066604c40998161014a02247334027807a0034013827f104a0d9a013c5b3197e0db2011c017019e003c059801901b200f40018001050600342b18021038604c401381c6804300c418d40178032003c12d80b304c2000c01e800d0042005c842803107aa16cc2ba856d0636158c0f280230a0202fc0618287044e02340578099000e3c8200bc0210032000401e80170052057200bc0df0386030c5d98017038d008600c800f016600f40aa904f023a010401085548083006401e800f0166055406f80c3017e413c12d82610006022c025908509d21bbc09c80408097006401e800f01660554045904f04b6098400181610083029401dc5b30112050479c40338032003c0598255008e06242348cce8033006401e800d001e026c2b18775019a035c06d828f04b602cc12a82610002000c0b783670b66028c0a18463255607dc019908501ea32fc04c816d00a900ce2d981c119a611fc0a080891f25006601e800d001e026c2b180cd0002000c00c8057002a03bc013cfa506660c6a00cc0db01ae2fdc00bcfa50eb9003e000800f1926005c3ba92b3200e036c06b82a70c7607840ba904d03521bbc3ae4017802e00040ba4017801e005c2d98c93000200f40148fc11f8a115c22c845b0032036c06682a7241208140fc818b241a200c807805f044a3dac02d8253197d0066166800e802f30cc007c00f0002005c03f91c9026a0b9a00bc00f0086000403f8107182a41940b990390401003e00780330b660004001920d201e03241999085016202e47d282f308b607dc40e819b20ba01b411f807701b62172007c0c5025e00cc01d85b300020534001803d00ca01ec90680b5201e39340508063011e003c00c8105002e2d2c57d8ac5009616fc10f401787ce2c0c00b8ac880332bfc5638b490206005e8de916e801f00f48f38ef3194e3c2423c800f0032005c6d880291a35003e013876f00820f8c007407b80f60194001807d16b2403c5b283e31c9901f603d800300fa0fb4807821080fb0194726407b80ca000c5af8b6f201e2da41ef8e4c80cb3ec4019803b0002000c01e82f7121e08fc193900f020a01ec03b806523ce109c17283c280cb07741dc823b04922b3a02ed06f01021dca019d00f0b66000c01e807d018a00cc02e80a91c9a018c032802901ae1eec13b406580ba393400180a9097a00f400680330ec608043e6813500ca33fa02ec03d001a00cc02e9078818b00040b9407d8192000c9068077047e0cac0648001027603240009209166200f4006873d016a483401d85b3000619cc0cb86110432036403e83471eca034c062907881a70d5c34f40c98076000c04c920d01c902de5e580ab016d00ee18a800102ea05cc938803a818f158c18d40b7807a00340198bb900bb158c0ac403b862a403c1524021807a00340104001816e4834001803d001a00042b1803b20720814063884b0ab6017428240c789d60bcc146928d005200c4062c59d018a08c201dc0b70166059c01d40018002000c1ad403b807a00342b1803a818b0ce421740bd801a158c1cc40b78002000c0db40b19f3a16a4726407b8cca01ea057d0dd043102b62e780ac81474834100409f83a62ecc0e24095807a0752049c62d007e3fd405981f70572140423487750126058a028c03d012a014431682512406058a04ad2a700a240a408a80cb0c5a3d1c0808563072d024e21c852e8123135c3d1408d8a7e00542b1830904e20dea044c2f5235d021e79b8db5034a349a042c971132626140e6898c81070eac10c402f805e26ac4d2803d120608e44d4862f1341019623f8065011d020631c86410c8e3664109406d841601b203ec03d01c501e604d81c680e7053c23a405382aa1282026c51701a100be4b889ab053e264a015c04d0045004612b818e80031394278857309b20004006801105da08c42ce856f00a615dc015802f08062e7a015c1f100e50046278807309de07c4055856f02b615cc000801101b205540c9802a80e71394278857300e60bb47378e9106a60364746407389ca13c42b9870080b747a455f8a7f15b207a47214053818e08b41b780af00b609fa008c4f109ca0bb4008402b9d62000406580d7001a026421a80b3009200ac0df8fd505610046008801a805f11a40764021827a180a008c4f1214a014c010816509de))) (q (q (ReplayFast.packedGroup 5 0x3c01e802900022fec7e584590166004481b800d0eba3ebc08c81e48023036c14181c30eea0632007c0090002000c06080430552004400780b30026098c00b90931f96424422b8285003200141f5825d1d25005e01e800d0182003c0f2856300120aa400180170042071a00bc0c1001e02cc01180010086004c131800905520074056801920ba00f400681e50ac621240c9800303660c6c18a8017072d008e01e800d0182003c0f2856300120aa400181bf03de0c6a00ec03d001a030400781e50ac600241548481028606f200bc5b3007a003400e8091002e018c12e8c6d18ae054c1fe861d04220ecc0d640178b6644c41f58016803b16cc8f48099002d006655481310a05004e060800f00120aa4000825102660dac00940179bc233447cc81511c29004e128828903ee116c7e580510125004600482a901821dd47e4400f801200040088bfb001e002415481bd0266120402e401180120aa401e8011038600a40df40118012003e0c18204801300040048011001e200c280400f801e00040048127002604043ba818900de004400c80d701b6003c00b801d0b66022433b8f0a803b006461982ac802f00640008009002604043ba8011055a005c61990071c56091200cc0010012004c0808775031200440078127059a0294722806f006d004e00880cd059a033406780110002000c0528013006e050476f40138186033406580cf0022003c0008009024e000c3a1804708d23a843fc83b5010d004600780010012049c00880cf01b60a0c3ba80130032010c0888189014a07cc121851f024100660098001001200441418775024e036400780db03ae033c00185b301123a4c733847f086a025c8348285045d004e01e800d0002002400882830ac61dd409380d9001e036c0eb80cf0006097c12886a9007e022412183991b2a3a7c647822f1c060c5424280250345004600780010012049c001801104be094435480190eea079404d85010072011401d81f30282004c4f24019824e006403780268033062415380510a2d004600780010012049c001803d001a006408087750ac6004400e806f00d6011c09881d903121ffc0a1846108b2010c15884f7000a097200ec011003a000c01380010012000c093801902021dd4007804302220ab405282430a3e019a00ec03d001a00040048003024e006408085630eea003c2d9929b0be23a84134900500860444142804703f200141568120802300040048003024e00640808775001e00742d9929b1d42010c08885f300220a141568c150069007600080090006049c00c800f004600740378c11008d007600080090006049c00c8101001e) (ReplayFast.packedGroup 4 0x31a002c003007a003401080050046001c86e801b018e026a003c0090022001c00e4023800e0044004801d007a00040108005019a002414780110006437403880bd0c5204040f380a7045606d42a740058042000c01e839b000e0044004801d000e008401180110012000400190dd037a001400d802d009232fc01740238012001c0088573003900860038011001200f4018801d80ea06fa003c0110012000c01e80070016032c0668019812a069c53d8398800f004c0078009000e035c0d88019003a0bcc1788459000a06340c880b30002000c15c80a9015617f4271401d8026001c06b800903623f0c00cc00f00c1001e007850b0026002400a801900d215ec0f1845908d23a8417982dd0106001a00cc0090026005400881c6802b06cc28986b0802700440078009000200f406780db002600c484280150032144c005818d014e02cc05480ab0c5207cc0da80848033002406d80d9002206f200ac03d0002033c00480db01b200440068235002a06f400bc00b057202a412140138022002406c92ca8023003c0048001000600f48498fcb00522fec848845708b2004c6498017002202a40ff80ab0bfa00142714017801e00043008013002e41bc0048c9321222fec01e8029212640dc04e85fd0ac9005e00980011f96115c3fd40138012)) (q (ReplayFast.packedGroup 3 0x4c0048003016e006c00b8531000e00540058207018601cc18d4007801200040078005000e007407987750eda0344121401b800600f405e801b002f001c00480050902004400081c1038e033400b82048037001c004803d001a006c2878005001200762408011037a00040668235009d006e00480050902004c0088001002a06f4066870b0b1900560d88014800f002401e8007003600c40f6401b801200142408011007a01e4006856302860072003c0050002001c00d876d08ae0bcc05d401b807a00240188481002201e2003c005016e02cc00484810022000c01e80070202026c061809f003d001e001803d001a) (ReplayFast.packedGroup 2 0x3d00120004155911f000600c486e80711925000e01e800d000a158c00480010556447c0018396800b0014004800105560044001803d000e032c00c80090022001c06580bf00020aac0078b74800f000400482ab03ca0b32002c0090002004424080fc8003002401e80010062005a000c001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26813 : (runProg 6 (evenMask 217) (s26813,get4 s26813 0) p26813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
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
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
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
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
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
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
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
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h68 h74 h76 h78 h88 h90 h102 h104 h108 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u78 (R u76 (R u74 Z486 74) 76) 78)
  have u66 := (R u78 (R u76 (R u74 Z496 74) 76) 78)
  have u106 := (R u78 (R u76 (R u74 Z498 74) 76) 78)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u78 (R u76 Z785 76) 78) 79)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26813 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4306,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1293,Z5367,Z1293,Z1293⟩,⟨Z2319,Z6454,Z2319,Z2319⟩,⟨(R Z3123 u108 108),(R (R Z7318 u24 24) u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z341 79),Z4516,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1492,(R Z5545 u90 90),Z1492,Z1492⟩,⟨(R u49 Z2546 49),(R (R (R Z6796 u24 24) u68 68) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3341,(R (R (R Z7541 u24 24) u88 88) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),Z4768,(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨Z1796,(R Z5735 u106 106),Z1796,Z1796⟩,⟨Z2700,(R (R Z6948 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3716,(R Z7681 u108 108),Z3716,Z3716⟩⟩,⟨⟨Z1053,(R (R Z5234 u90 90) u126 126),Z1053,Z1053⟩,⟨(R u104 Z2063 104),(R Z5994 u68 68),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u49 Z2926 49),Z7200,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3990,Z7813,Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4354,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1369,(R (R Z5402 u106 106) u126 126),Z1369,Z1369⟩,⟨Z2354,Z6578,Z2354,Z2354⟩,⟨Z3197,(R (R Z7401 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z512,(R Z4552 u126 126),Z512,Z512⟩,⟨Z1515,(R Z5575 u90 90),Z1515,Z1515⟩,⟨Z2594,(R Z6819 u68 68),Z2594,Z2594⟩,⟨Z3496,Z7567,Z3496,Z3496⟩⟩,⟨⟨Z888,(R Z4842 u106 106),Z888,Z888⟩,⟨Z1828,(R Z5769 u106 106),Z1828,Z1828⟩,⟨Z2753,Z6984,Z2753,Z2753⟩,⟨Z3765,(R Z7707 u108 108),Z3765,Z3765⟩⟩,⟨⟨Z1093,(R Z5270 u106 106),Z1093,Z1093⟩,⟨Z2104,Z6096,Z2104,Z2104⟩,⟨Z2978,(R Z7222 u108 108),Z2978,Z2978⟩,Z4032⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4410 u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1399,(R Z5453 u126 126),Z1399,Z1399⟩,⟨Z2454,(R Z6716 u68 68),Z2454,Z2454⟩,⟨(R u127 Z3253 127),(R (R Z7498 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4638,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R Z1627 u24 24),Z5611,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2647,(R Z6854 u68 68),Z2647,Z2647⟩,⟨Z3591,Z7611,Z3591,Z3591⟩⟩,⟨⟨Z961,Z4892,Z961,Z961⟩,⟨(R Z1920 u102 102),(R Z5821 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2806,Z7007,Z2806,Z2806⟩,⟨Z3832,Z7740,Z3832,Z3832⟩⟩,⟨⟨(R Z1125 u88 88),(R Z5309 u126 126),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2153,(R (R Z6240 u24 24) u88 88),Z2153,Z2153⟩,⟨(R u63 Z3037 63),Z7251,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4206⟩⟩,⟨⟨⟨Z247,Z4460,Z247,Z247⟩,⟨(R u76 Z1440 76),(R Z5517 u90 90),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u113 Z2530 113),(R (R Z6759 u68 68) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3272 63),(R (R Z7518 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4688,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5691 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2684,Z6909,Z2684,Z2684⟩,⟨Z3647,Z7642,Z3647,Z3647⟩⟩,⟨⟨Z990,Z5205,Z990,Z990⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z5856 u126 126),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R Z2880 u40 40),Z7034,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3874,Z7764,Z3874,Z3874⟩⟩,⟨⟨(R Z1179 u88 88),(R Z5336 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2244,(R (R Z6372 u24 24) u88 88),Z2244,Z2244⟩,⟨Z3091,(R Z7286 u108 108),Z3091,Z3091⟩,(R Z4260 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4314 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1301,Z5374,Z1301,Z1301⟩,⟨Z2330,Z6490,Z2330,Z2330⟩,⟨(R u63 Z3140 63),Z7340,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z349,(R Z4528 u106 106),Z349,Z349⟩,⟨Z1496,(R (R Z5550 u90 90) u126 126),Z1496,Z1496⟩,⟨(R u49 Z2550 49),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3359,(R (R Z7545 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4785 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1809,Z5739,Z1809,Z1809⟩,⟨(R u49 Z2717 49),(R (R Z6955 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3722,Z7686,Z3722,Z3722⟩⟩,⟨⟨Z1070,Z5243,Z1070,Z1070⟩,⟨(R u104 Z2073 104),(R Z6014 u68 68),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2943 113),(R (R Z7205 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z4000,(R Z7836 u108 108),Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4372 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1376,(R Z5407 u126 126),Z1376,Z1376⟩,⟨(R u38 Z2362 38),Z6614,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3201,(R (R Z7409 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4566,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u78 Z1534 78),(R Z5582 u90 90),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u49 Z2609 49),(R Z6829 u68 68),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3536,Z7585,Z3536,Z3536⟩⟩,⟨⟨(R Z913 u66 66),(R Z4861 u106 106),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1838,(R (R Z5773 u106 106) u126 126),Z1838,Z1838⟩,⟨Z2768,Z6990,Z2768,Z2768⟩,⟨Z3774,Z7721,Z3774,Z3774⟩⟩,⟨⟨Z1107,Z5275,Z1107,Z1107⟩,⟨(R (R Z2133 u73 73) u106 106),Z6182,(R (R Z2133 u73 73) u106 106),(R (R Z2133 u73 73) u106 106)⟩,⟨Z2986,Z7227,Z2986,Z2986⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4415 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1407,(R Z5466 u106 106),Z1407,Z1407⟩,⟨(R Z2478 u40 40),(R (R Z6726 u68 68) u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3259 127),(R (R Z7503 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4652 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1631 u24 24),(R Z5636 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2667,(R Z6870 u68 68),Z2667,Z2667⟩,⟨Z3615,Z7622,Z3615,Z3615⟩⟩,⟨⟨Z967,(R Z4903 u126 126),Z967,Z967⟩,⟨(R u38 Z1930 38),(R Z5839 u106 106),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z2820 63),Z7013,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3855,Z7745,Z3855,Z3855⟩⟩,⟨⟨Z1129,(R Z5313 u90 90),Z1129,Z1129⟩,⟨Z2197,Z6318,Z2197,Z2197⟩,⟨(R u127 Z3050 127),Z7256,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4216⟩⟩,⟨⟨⟨(R u78 Z281 78),Z4470,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1457,(R Z5522 u90 90),Z1457,Z1457⟩,⟨(R u113 Z2534 113),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3296 127),(R (R Z7522 u24 24) u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4698,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1729 38),(R Z5704 u126 126),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2688,Z6915,Z2688,Z2688⟩,⟨Z3675,(R Z7647 u108 108),Z3675,Z3675⟩⟩,⟨⟨Z1011,(R Z5215 u106 106),Z1011,Z1011⟩,⟨(R Z1999 u40 40),(R Z5862 u126 126),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7176,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3879,(R Z7787 u108 108),Z3879,Z3879⟩⟩,⟨⟨Z1236,Z5342,Z1236,Z1236⟩,⟨Z2250,(R (R Z6390 u24 24) u88 88),Z2250,Z2250⟩,⟨Z3096,Z7290,Z3096,Z3096⟩,Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4328,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1341,Z5379,Z1341,Z1341⟩,⟨Z2344,(R Z6514 u108 108),Z2344,Z2344⟩,⟨(R u127 Z3164 127),(R Z7357 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4536,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1501,(R (R Z5566 u90 90) u106 106),Z1501,Z1501⟩,⟨(R u113 Z2570 113),(R Z6809 u68 68),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3397,(R (R (R Z7559 u24 24) u88 88) u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4815 u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1815,(R Z5746 u126 126),Z1815,Z1815⟩,⟨(R u113 Z2732 113),Z6972,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3756,Z7691,Z3756,Z3756⟩⟩,⟨⟨Z1075,Z5254,Z1075,Z1075⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6042,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u113 Z2953 113),(R (R Z7212 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z4008,(R Z7844 u108 108),Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4380 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1389,(R Z5414 u126 126),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6666,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3238 63),Z7451,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4576,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5586 u90 90) u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2623 113),(R Z6836 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3543,Z7597,Z3543,Z3543⟩⟩,⟨⟨Z922,(R Z4867 u126 126),Z922,Z922⟩,⟨(R u104 Z1856 104),Z5777,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2783,(R Z6996 u108 108),Z2783,Z2783⟩,⟨Z3800,(R Z7725 u108 108),Z3800,Z3800⟩⟩,⟨⟨Z1111,(R Z5293 u106 106),Z1111,Z1111⟩,⟨Z2138,Z6202,Z2138,Z2138⟩,⟨(R (R Z3013 u90 90) u126 126),Z7237,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩,(R Z4048 u126 126)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4424,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u76 Z1426 76),(R Z5489 u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2509 49),(R Z6749 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3264,(R (R Z7509 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u78 Z705 78),(R Z4664 u106 106),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5653,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2672,(R (R Z6877 u68 68) u108 108),Z2672,Z2672⟩,⟨Z3619,Z7627,Z3619,Z3619⟩⟩,⟨⟨Z973,Z5196,Z973,Z973⟩,⟨(R u38 Z1934 38),(R Z5844 u106 106),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2840 127),Z7025,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3862,Z7755,Z3862,Z3862⟩⟩,⟨⟨(R Z1153 u24 24),Z5323,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2229,(R (R Z6354 u24 24) u88 88),Z2229,Z2229⟩,⟨(R u127 Z3061 127),Z7268,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4232⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4490,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1471,(R Z5532 u90 90),Z1471,Z1471⟩,⟨(R u113 Z2538 113),(R Z6777 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3300 127),(R (R Z7527 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4710,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1761 u66 66) u102 102),Z5711,(R (R Z1761 u66 66) u102 102),(R (R Z1761 u66 66) u102 102)⟩,⟨Z2692,Z6936,Z2692,Z2692⟩,⟨Z3683,Z7651,Z3683,Z3683⟩⟩,⟨⟨(R Z1020 u68 68),(R Z5225 u90 90),(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨(R u104 Z2006 104),(R Z5872 u126 126),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2896,Z7186,Z2896,Z2896⟩,⟨Z3885,Z7795,Z3885,Z3885⟩⟩,⟨⟨Z1274,(R Z5351 u126 126),Z1274,Z1274⟩,⟨Z2259,(R (R Z6398 u24 24) u88 88),Z2259,Z2259⟩,⟨Z3110,(R (R Z7307 u24 24) u88 88),Z3110,Z3110⟩,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4342 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1361,Z5393,Z1361,Z1361⟩,⟨Z2349,Z6558,Z2349,Z2349⟩,⟨Z3182,Z7395,Z3182,Z3182⟩⟩,⟨⟨(R u104 Z383 104),Z4544,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1507,(R (R Z5570 u90 90) u106 106),Z1507,Z1507⟩,⟨(R u113 Z2574 113),(R Z6814 u68 68),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3488,(R (R Z7563 u24 24) u88 88),Z3488,Z3488⟩⟩,⟨⟨Z864,(R (R Z4825 u90 90) u126 126),Z864,Z864⟩,⟨Z1821,(R Z5752 u126 126),Z1821,Z1821⟩,⟨(R u113 Z2743 113),Z6980,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3761,Z7695,Z3761,Z3761⟩⟩,⟨⟨Z1083,Z5264,Z1083,Z1083⟩,⟨(R u104 Z2081 104),Z6062,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2961,Z7216,Z2961,Z2961⟩,⟨(R Z4022 u106 106),(R Z7848 u108 108),(R Z4022 u106 106),(R Z4022 u106 106)⟩⟩⟩,⟨⟨⟨Z153,(R Z4400 u90 90),Z153,Z153⟩,⟨Z1394,(R Z5429 u90 90),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6698,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z7490 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4588 u126 126),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5604,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),(R (R Z6843 u68 68) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3572,Z7602,Z3572,Z3572⟩⟩,⟨⟨Z941,(R Z4886 u106 106),Z941,Z941⟩,⟨Z1912,Z5784,Z1912,Z1912⟩,⟨(R Z2802 u102 102),Z7000,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3828,Z7729,Z3828,Z3828⟩⟩,⟨⟨Z1121,(R (R Z5297 u106 106) u126 126),Z1121,Z1121⟩,⟨Z2144,Z6222,Z2144,Z2144⟩,⟨(R (R (R Z3017 u90 90) u106 106) u126 126),Z7246,(R (R (R Z3017 u90 90) u106 106) u126 126),(R (R (R Z3017 u90 90) u106 106) u126 126)⟩,(R Z4198 u90 90)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4448,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u76 Z1430 76),(R (R Z5493 u106 106) u126 126),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2526 113),(R Z6753 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),(R (R Z7513 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u78 (R u74 Z715 74) 78),Z4678,(R u78 (R u74 Z715 74) 78),(R u78 (R u74 Z715 74) 78)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5665 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2680,(R (R Z6903 u24 24) u88 88),Z2680,Z2680⟩,⟨Z3639,Z7635,Z3639,Z3639⟩⟩,⟨⟨Z980,(R Z5201 u106 106),Z980,Z980⟩,⟨(R u38 Z1944 38),(R (R Z5849 u106 106) u126 126),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2850 127),(R Z7029 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3868,(R Z7760 u108 108),Z3868,Z3868⟩⟩,⟨⟨Z1171,(R Z5330 u90 90),Z1171,Z1171⟩,⟨(R Z2238 u108 108),(R (R Z6364 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3071,Z7280,Z3071,Z3071⟩,Z4246⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4500,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1482,(R Z5538 u90 90),Z1482,Z1482⟩,⟨(R u49 Z2542 49),(R Z6791 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,(R (R (R Z7534 u24 24) u88 88) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z751 79),(R Z4720 u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1772,(R Z5716 u126 126),Z1772,Z1772⟩,⟨Z2696,Z6943,Z2696,Z2696⟩,⟨Z3697,(R Z7673 u108 108),Z3697,Z3697⟩⟩,⟨⟨Z1025,(R Z5230 u90 90),Z1025,Z1025⟩,⟨(R u104 Z2013 104),(R Z5978 u68 68),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2907 u88 88),Z7192,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3982,(R Z7808 u108 108),Z3982,Z3982⟩⟩,⟨⟨(R (R Z1286 u73 73) u90 90),Z5359,(R (R Z1286 u73 73) u90 90),(R (R Z1286 u73 73) u90 90)⟩,⟨Z2314,Z6426,Z2314,Z2314⟩,⟨Z3119,(R (R Z7311 u24 24) u88 88),Z3119,Z3119⟩,Z4294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4308,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1295,Z5369,Z1295,Z1295⟩,⟨Z2326,(R Z6474 u108 108),Z2326,Z2326⟩,⟨Z3124,(R (R Z7319 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z343 79),Z4522,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1493,(R Z5547 u90 90),Z1493,Z1493⟩,⟨(R u49 Z2547 49),(R (R (R Z6797 u24 24) u68 68) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3351,(R (R Z7542 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z766 15),Z4774,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1798,(R Z5736 u106 106),Z1798,Z1798⟩,⟨(R u49 Z2705 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3718,Z7683,Z3718,Z3718⟩⟩,⟨⟨Z1057,Z5236,Z1057,Z1057⟩,⟨(R u104 Z2064 104),(R Z5998 u68 68),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2929 49),(R (R Z7202 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨(R Z3994 u90 90),Z7817,(R Z3994 u90 90),(R Z3994 u90 90)⟩⟩⟩,⟨⟨⟨Z88,Z4358,Z88,Z88⟩,⟨Z1370,Z5403,Z1370,Z1370⟩,⟨(R u38 Z2356 38),(R Z6582 u108 108),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3198,(R (R Z7402 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z524 15),Z4560,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1518,(R Z5577 u90 90),Z1518,Z1518⟩,⟨(R u49 Z2597 49),(R Z6820 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,Z7576,Z3498,Z3498⟩⟩,⟨⟨Z889,(R Z4848 u126 126),Z889,Z889⟩,⟨Z1832,(R Z5770 u106 106),Z1832,Z1832⟩,⟨Z2755,Z6986,Z2755,Z2755⟩,⟨Z3767,Z7708,Z3767,Z3767⟩⟩,⟨⟨Z1094,Z5271,Z1094,Z1094⟩,⟨Z2107,Z6098,Z2107,Z2107⟩,⟨Z2980,Z7223,Z2980,Z2980⟩,Z4034⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4412 u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1401,Z5454,Z1401,Z1401⟩,⟨(R Z2475 u40 40),(R (R (R Z6717 u24 24) u68 68) u88 88),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3254 127),(R (R Z7500 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4640,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R Z1628 u24 24),Z5615,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2664,(R Z6855 u68 68),Z2664,Z2664⟩,⟨Z3593,(R Z7618 u108 108),Z3593,Z3593⟩⟩,⟨⟨Z964,(R Z4893 u126 126),Z964,Z964⟩,⟨(R Z1922 u102 102),(R (R Z5822 u106 106) u126 126),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2811 63),Z7010,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3842,Z7742,Z3842,Z3842⟩⟩,⟨⟨(R Z1126 u88 88),Z5310,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2162 u10 10),(R (R Z6294 u24 24) u88 88),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3042,(R Z7252 u108 108),Z3042,Z3042⟩,Z4210⟩⟩,⟨⟨⟨(R u38 Z260 38),Z4462,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R Z1442 u90 90),(R Z5519 u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2531 113),(R Z6761 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3273 63),(R (R Z7519 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4692 u126 126),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5692 u106 106) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2685,(R Z6912 u108 108),Z2685,Z2685⟩,⟨Z3651,Z7643,Z3651,Z3651⟩⟩,⟨⟨Z998,Z5206,Z998,Z998⟩,⟨Z1977,Z5858,Z1977,Z1977⟩,⟨(R (R Z2882 u24 24) u40 40),Z7036,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3875,Z7765,Z3875,Z3875⟩⟩,⟨⟨(R Z1180 u88 88),(R Z5338 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2245,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2245,Z2245⟩,⟨Z3092,Z7287,Z3092,Z3092⟩,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4318,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1303,(R Z5375 u106 106),Z1303,Z1303⟩,⟨Z2339,Z6494,Z2339,Z2339⟩,⟨Z3149,Z7350,Z3149,Z3149⟩⟩,⟨⟨Z353,Z4530,Z353,Z353⟩,⟨Z1497,(R (R Z5559 u90 90) u106 106),Z1497,Z1497⟩,⟨(R u49 Z2551 49),(R (R (R Z6803 u24 24) u68 68) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3392,(R (R (R Z7552 u24 24) u88 88) u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4789,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1812,Z5740,Z1812,Z1812⟩,⟨(R u49 Z2719 49),(R (R Z6956 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3733,Z7687,Z3733,Z3733⟩⟩,⟨⟨Z1071,Z5245,Z1071,Z1071⟩,⟨(R u104 Z2074 104),(R Z6018 u68 68),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u113 Z2946 113),(R (R Z7206 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z4002,Z7839,Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4374 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1381,Z5408,Z1381,Z1381⟩,⟨(R u38 Z2365 38),Z6622,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3203,(R Z7418 u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4568,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u78 Z1540 78),(R (R Z5583 u90 90) u126 126),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R u49 Z2610 49),(R Z6830 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3538,Z7587,Z3538,Z3538⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),Z4862,(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨(R u104 Z1845 104),Z5774,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u38 Z2769 38),Z6992,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3793,Z7722,Z3793,Z3793⟩⟩,⟨⟨Z1108,(R Z5276 u126 126),Z1108,Z1108⟩,⟨(R (R Z2134 u73 73) u106 106),Z6186,(R (R Z2134 u73 73) u106 106),(R (R Z2134 u73 73) u106 106)⟩,⟨Z2989,(R Z7233 u108 108),Z2989,Z2989⟩,Z4042⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4416 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1409,Z5467,Z1409,Z1409⟩,⟨(R Z2479 u40 40),(R Z6728 u68 68),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3260 127),(R (R Z7506 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u78 (R u74 Z702 74) 78),(R Z4656 u106 106),(R u78 (R u74 Z702 74) 78),(R u78 (R u74 Z702 74) 78)⟩,⟨Z1645,Z5641,Z1645,Z1645⟩,⟨Z2668,(R (R Z6874 u68 68) u108 108),Z2668,Z2668⟩,⟨Z3616,(R Z7623 u108 108),Z3616,Z3616⟩⟩,⟨⟨Z969,Z5193,Z969,Z969⟩,⟨(R u38 Z1931 38),(R Z5841 u106 106),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2826 63),Z7014,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3858,Z7746,Z3858,Z3858⟩⟩,⟨⟨Z1141,Z5317,Z1141,Z1141⟩,⟨Z2212,Z6342,Z2212,Z2212⟩,⟨(R u127 Z3051 127),(R Z7260 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4222⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4472,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1464,(R (R Z5525 u90 90) u106 106),Z1464,Z1464⟩,⟨(R u113 Z2535 113),(R Z6767 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3297 127),(R (R Z7523 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4700,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1736,(R Z5706 u126 126),Z1736,Z1736⟩,⟨Z2689,(R (R Z6918 u24 24) u88 88),Z2689,Z2689⟩,⟨Z3677,Z7648,Z3677,Z3677⟩⟩,⟨⟨(R (R Z1017 u68 68) u88 88),(R Z5222 u90 90),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R Z2001 u40 40),(R Z5865 u126 126),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2886,Z7177,Z2886,Z2886⟩,⟨Z3880,(R Z7788 u108 108),Z3880,Z3880⟩⟩,⟨⟨Z1238,(R Z5345 u106 106),Z1238,Z1238⟩,⟨Z2253,(R (R Z6392 u24 24) u88 88),Z2253,Z2253⟩,⟨Z3101,Z7291,Z3101,Z3101⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4330,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1343,Z5380,Z1343,Z1343⟩,⟨Z2345,Z6522,Z2345,Z2345⟩,⟨(R u127 Z3165 127),Z7384,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4538,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1502,(R (R Z5567 u90 90) u106 106),Z1502,Z1502⟩,⟨(R u113 Z2571 113),(R Z6810 u68 68),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3399,(R (R (R Z7560 u24 24) u88 88) u108 108),Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4816 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,Z5748,Z1817,Z1817⟩,⟨(R u113 Z2733 113),Z6974,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3758,(R Z7692 u108 108),Z3758,Z3758⟩⟩,⟨⟨Z1076,Z5258,Z1076,Z1076⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z6046 u24 24) u88 88),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u113 Z2955 113),(R (R Z7213 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z4010,(R Z7845 u108 108),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4384 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1390,(R Z5417 u126 126),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6670,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),Z7459,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z4580,(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5598,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),(R Z6837 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3553,Z7599,Z3553,Z3553⟩⟩,⟨⟨Z925,(R Z4883 u106 106),Z925,Z925⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5778 u126 126),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2792,Z6997,Z2792,Z2792⟩,⟨Z3823,(R Z7726 u108 108),Z3823,Z3823⟩⟩,⟨⟨Z1112,(R Z5294 u106 106),Z1112,Z1112⟩,⟨Z2139,Z6210,Z2139,Z2139⟩,⟨(R (R (R Z3014 u90 90) u106 106) u126 126),(R Z7243 u108 108),(R (R (R Z3014 u90 90) u106 106) u126 126),(R (R (R Z3014 u90 90) u106 106) u126 126)⟩,Z4189⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4426,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1427,(R Z5490 u106 106),Z1427,Z1427⟩,⟨(R u49 Z2515 49),(R (R (R Z6750 u24 24) u68 68) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),(R (R Z7510 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u78 Z706 78),(R Z4668 u106 106),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5656 u106 106),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2673,(R Z6881 u68 68),Z2673,Z2673⟩,⟨Z3620,Z7629,Z3620,Z3620⟩⟩,⟨⟨Z974,Z5197,Z974,Z974⟩,⟨(R u38 Z1941 38),(R Z5845 u106 106),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2841 127),Z7026,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3863,Z7757,Z3863,Z3863⟩⟩,⟨⟨(R Z1154 u24 24),(R Z5327 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2235,(R (R Z6358 u24 24) u88 88),Z2235,Z2235⟩,⟨(R u127 Z3062 127),Z7270,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4238⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4492,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1478,(R (R Z5535 u90 90) u106 106),Z1478,Z1478⟩,⟨(R u113 Z2539 113),(R Z6778 u68 68),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R Z3316 u126 126),(R (R Z7528 u24 24) u88 88),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R u79 Z748 79),Z4714,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z1763 u66 66) u102 102) u106 106),Z5712,(R (R (R Z1763 u66 66) u102 102) u106 106),(R (R (R Z1763 u66 66) u102 102) u106 106)⟩,⟨Z2693,Z6937,Z2693,Z2693⟩,⟨Z3684,Z7659,Z3684,Z3684⟩⟩,⟨⟨(R (R Z1021 u68 68) u88 88),(R Z5227 u90 90),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R u104 Z2007 104),(R Z5962 u68 68),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 Z2897 104),Z7187,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3886,Z7805,Z3886,Z3886⟩⟩,⟨⟨(R (R Z1282 u73 73) u90 90),Z5352,(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨Z2295,Z6406,Z2295,Z2295⟩,⟨Z3112,(R (R Z7308 u24 24) u88 88),Z3112,Z3112⟩,(R Z4286 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4343 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1363,(R Z5397 u106 106),Z1363,Z1363⟩,⟨(R u38 Z2350 38),Z6562,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3194,Z7396,Z3194,Z3194⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z4546,(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1509,(R (R (R Z5571 u90 90) u106 106) u126 126),Z1509,Z1509⟩,⟨(R u113 Z2575 113),(R Z6815 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3489,(R (R Z7564 u24 24) u88 88),Z3489,Z3489⟩⟩,⟨⟨Z875,Z4827,Z875,Z875⟩,⟨Z1822,Z5762,Z1822,Z1822⟩,⟨(R u113 Z2744 113),Z6981,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3762,Z7696,Z3762,Z3762⟩⟩,⟨⟨Z1084,Z5266,Z1084,Z1084⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6064,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨Z2969,Z7218,Z2969,Z2969⟩,⟨(R Z4024 u106 106),Z7851,(R Z4024 u106 106),(R Z4024 u106 106)⟩⟩⟩,⟨⟨⟨Z160,(R Z4404 u90 90),Z160,Z160⟩,⟨Z1395,(R (R Z5430 u90 90) u126 126),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6706,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),(R (R Z7491 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4624 u106 106),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5606,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),(R Z6844 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3575,Z7604,Z3575,Z3575⟩⟩,⟨⟨Z948,(R Z4887 u106 106),Z948,Z948⟩,⟨Z1913,(R Z5787 u126 126),Z1913,Z1913⟩,⟨(R (R Z2803 u102 102) u126 126),Z7001,(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩,⟨Z3829,Z7733,Z3829,Z3829⟩⟩,⟨⟨Z1122,Z5299,Z1122,Z1122⟩,⟨Z2147,Z6226,Z2147,Z2147⟩,⟨Z3018,Z7247,Z3018,Z3018⟩,(R Z4200 u90 90)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4454,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u76 Z1437 76),(R Z5510 u90 90),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u113 Z2527 113),(R Z6754 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),(R (R Z7514 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u78 (R u74 Z716 74) 78),Z4680,(R u78 (R u74 Z716 74) 78),(R u78 (R u74 Z716 74) 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5666,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2681,Z6906,Z2681,Z2681⟩,⟨Z3641,Z7637,Z3641,Z3641⟩⟩,⟨⟨Z984,Z5202,Z984,Z984⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z5850 u106 106),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u127 Z2852 127),(R Z7030 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3871,(R Z7761 u108 108),Z3871,Z3871⟩⟩,⟨⟨Z1174,(R Z5332 u90 90),Z1174,Z1174⟩,⟨(R Z2240 u108 108),(R (R Z6366 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3085,(R Z7283 u108 108),Z3085,Z3085⟩,(R Z4250 u126 126)⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4502,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1483,(R Z5540 u90 90),Z1483,Z1483⟩,⟨(R u49 Z2543 49),(R (R (R Z6793 u24 24) u68 68) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,(R (R Z7535 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z752 79),(R Z4726 u126 126),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1787,(R Z5732 u106 106),Z1787,Z1787⟩,⟨Z2697,Z6944,Z2697,Z2697⟩,⟨Z3699,Z7674,Z3699,Z3699⟩⟩,⟨⟨Z1048,(R Z5231 u90 90),Z1048,Z1048⟩,⟨Z2029,(R Z5982 u68 68),Z2029,Z2029⟩,⟨Z2912,Z7193,Z2912,Z2912⟩,⟨Z3984,(R Z7810 u108 108),Z3984,Z3984⟩⟩,⟨⟨Z1289,(R Z5362 u126 126),Z1289,Z1289⟩,⟨Z2316,Z6438,Z2316,Z2316⟩,⟨(R Z3120 u108 108),(R (R (R Z7315 u24 24) u88 88) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩,Z4298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4310 u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1297,Z5371,Z1297,Z1297⟩,⟨Z2327,Z6478,Z2327,Z2327⟩,⟨(R u63 Z3127 63),Z7321,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4524,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1494,(R Z5548 u90 90),Z1494,Z1494⟩,⟨(R u49 Z2548 49),(R (R (R Z6800 u24 24) u68 68) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3352,(R (R Z7543 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z767 15),(R Z4777 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1799,(R (R Z5737 u106 106) u126 126),Z1799,Z1799⟩,⟨(R u49 Z2706 49),(R (R Z6951 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3719,Z7684,Z3719,Z3719⟩⟩,⟨⟨Z1058,Z5237,Z1058,Z1058⟩,⟨(R u104 Z2065 104),(R Z6006 u68 68),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2932 49),(R (R Z7203 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨(R Z3996 u90 90),(R Z7833 u108 108),(R Z3996 u90 90),(R Z3996 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4362,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1371,Z5404,Z1371,Z1371⟩,⟨(R u38 Z2359 38),Z6590,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3199,(R (R (R Z7406 u24 24) u88 88) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z531 15),(R Z4562 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1528,(R Z5579 u90 90),Z1528,Z1528⟩,⟨(R u49 Z2598 49),(R Z6826 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3505,Z7577,Z3505,Z3505⟩⟩,⟨⟨Z903,Z4857,Z903,Z903⟩,⟨Z1833,(R Z5771 u106 106),Z1833,Z1833⟩,⟨(R u38 Z2761 38),(R Z6987 u108 108),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3771,Z7710,Z3771,Z3771⟩⟩,⟨⟨Z1095,Z5273,Z1095,Z1095⟩,⟨Z2121,Z6174,Z2121,Z2121⟩,⟨Z2981,Z7224,Z2981,Z2981⟩,Z4036⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4413 u90 90),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1403,(R Z5457 u106 106),Z1403,Z1403⟩,⟨(R Z2476 u40 40),(R Z6721 u68 68),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3256 127),(R (R Z7501 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4646 u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1629,(R Z5632 u106 106),Z1629,Z1629⟩,⟨Z2665,(R Z6859 u68 68),Z2665,Z2665⟩,⟨Z3613,Z7619,Z3613,Z3613⟩⟩,⟨⟨Z965,(R Z4897 u126 126),Z965,Z965⟩,⟨Z1923,(R Z5827 u126 126),Z1923,Z1923⟩,⟨(R u63 Z2814 63),(R Z7011 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3847,(R Z7743 u108 108),Z3847,Z3847⟩⟩,⟨⟨Z1127,(R Z5311 u126 126),Z1127,Z1127⟩,⟨Z2189,Z6298,Z2189,Z2189⟩,⟨(R u127 Z3045 127),Z7253,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4212⟩⟩,⟨⟨⟨(R u38 Z263 38),Z4464,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1447,(R (R Z5520 u90 90) u126 126),Z1447,Z1447⟩,⟨(R u113 Z2532 113),(R Z6762 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3274 63),(R (R Z7520 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4694,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1712,Z5699,Z1712,Z1712⟩,⟨Z2686,Z6913,Z2686,Z2686⟩,⟨Z3671,Z7644,Z3671,Z3671⟩⟩,⟨⟨Z1000,(R Z5207 u126 126),Z1000,Z1000⟩,⟨Z1989,(R Z5859 u126 126),Z1989,Z1989⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7174 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3877,Z7768,Z3877,Z3877⟩⟩,⟨⟨Z1181,(R (R Z5339 u90 90) u126 126),Z1181,Z1181⟩,⟨Z2247,(R (R Z6386 u24 24) u88 88),Z2247,Z2247⟩,⟨Z3093,Z7288,Z3093,Z3093⟩,Z4264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4322,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1306,Z5376,Z1306,Z1306⟩,⟨Z2340,Z6498,Z2340,Z2340⟩,⟨(R u127 Z3162 127),Z7352,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z364,Z4532,Z364,Z364⟩,⟨Z1499,(R Z5564 u90 90),Z1499,Z1499⟩,⟨(R u113 Z2568 113),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3393,(R (R (R Z7557 u24 24) u88 88) u108 108),Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4806 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1813,Z5741,Z1813,Z1813⟩,⟨(R u113 Z2727 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3735,Z7688,Z3735,Z3735⟩⟩,⟨⟨Z1072,Z5248,Z1072,Z1072⟩,⟨(R u104 Z2075 104),(R Z6022 u68 68),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u113 Z2947 113),(R (R (R Z7210 u24 24) u88 88) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z4004,Z7842,Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4376 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1387,Z5410,Z1387,Z1387⟩,⟨(R u78 Z2378 78),Z6658,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u63 Z3234 63),Z7440,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4572,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1548 u90 90) u126 126),(R Z5584 u90 90),(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R u113 Z2621 113),(R (R Z6834 u68 68) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3540,Z7588,Z3540,Z3540⟩⟩,⟨⟨(R (R Z915 u66 66) u90 90),Z4863,(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨Z1847,Z5775,Z1847,Z1847⟩,⟨(R u38 Z2770 38),Z6993,(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3794,(R Z7723 u108 108),Z3794,Z3794⟩⟩,⟨⟨Z1109,(R Z5285 u106 106),Z1109,Z1109⟩,⟨(R Z2135 u73 73),Z6194,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2990,Z7235,Z2990,Z2990⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4418 u90 90) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1412,(R Z5481 u106 106),Z1412,Z1412⟩,⟨(R u104 Z2494 104),(R Z6729 u68 68),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3261 127),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u78 (R u74 Z703 74) 78),(R Z4660 u106 106),(R u78 (R u74 Z703 74) 78),(R u78 (R u74 Z703 74) 78)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5648,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2670,(R (R Z6875 u68 68) u108 108),Z2670,Z2670⟩,⟨Z3617,(R Z7624 u108 108),Z3617,Z3617⟩⟩,⟨⟨Z970,(R Z5194 u90 90),Z970,Z970⟩,⟨(R u38 Z1932 38),(R (R Z5842 u106 106) u126 126),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2834 127),Z7015,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3860,Z7747,Z3860,Z3860⟩⟩,⟨⟨Z1142,(R Z5320 u106 106),Z1142,Z1142⟩,⟨Z2214,Z6346,Z2214,Z2214⟩,⟨(R u127 Z3056 127),Z7262,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4228 u106 106)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u102 102),Z4476,(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,⟨Z1469,(R Z5530 u90 90),Z1469,Z1469⟩,⟨(R u113 Z2536 113),(R Z6768 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3298 127),(R (R Z7525 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4704,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5709,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2690,(R (R Z6932 u24 24) u88 88),Z2690,Z2690⟩,⟨Z3680,Z7649,Z3680,Z3680⟩⟩,⟨⟨(R Z1018 u88 88),(R Z5223 u90 90),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R Z2002 u40 40),(R Z5868 u126 126),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 Z2888 104),Z7182,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3881,(R Z7789 u108 108),Z3881,Z3881⟩⟩,⟨⟨Z1259,Z5348,Z1259,Z1259⟩,⟨Z2254,(R (R Z6394 u24 24) u88 88),Z2254,Z2254⟩,⟨Z3106,Z7292,Z3106,Z3106⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4338,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1350,(R Z5381 u126 126),Z1350,Z1350⟩,⟨Z2347,Z6526,Z2347,Z2347⟩,⟨(R u127 Z3166 127),(R Z7391 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4540,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1504,(R (R Z5568 u90 90) u106 106),Z1504,Z1504⟩,⟨(R u113 Z2572 113),(R Z6812 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3465,(R (R Z7561 u24 24) u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4819 u90 90) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1818,(R Z5749 u126 126),Z1818,Z1818⟩,⟨(R u113 Z2738 113),(R Z6977 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3759,Z7693,Z3759,Z3759⟩⟩,⟨⟨Z1081,(R Z5261 u106 106),Z1081,Z1081⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z6048 u24 24) u88 88),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u113 Z2956 113),(R (R Z7214 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z4018,(R Z7846 u108 108),Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4392 u90 90),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1392,(R Z5421 u90 90),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6678 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),Z7486,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108),Z4582,(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5601 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),(R Z6840 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3563,(R Z7600 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z926,(R Z4884 u106 106),Z926,Z926⟩,⟨Z1871,Z5781,Z1871,Z1871⟩,⟨(R (R Z2800 u102 102) u126 126),Z6998,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3826,Z7727,Z3826,Z3826⟩⟩,⟨⟨Z1119,(R Z5295 u106 106),Z1119,Z1119⟩,⟨Z2141,(R Z6214 u108 108),Z2141,Z2141⟩,⟨(R (R Z3015 u90 90) u106 106),Z7244,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z4190⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4430,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u76 Z1428 76),(R Z5491 u106 106),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u49 Z2524 49),(R Z6751 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),(R (R Z7511 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u78 Z707 78),(R (R Z4672 u106 106) u126 126),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨Z1659,Z5657,Z1659,Z1659⟩,⟨Z2678,(R Z6882 u68 68),Z2678,Z2678⟩,⟨Z3632,Z7631,Z3632,Z3632⟩⟩,⟨⟨Z978,Z5198,Z978,Z978⟩,⟨(R u38 Z1942 38),(R (R Z5846 u106 106) u126 126),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2847 127),(R Z7027 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3864,Z7758,Z3864,Z3864⟩⟩,⟨⟨Z1167,(R Z5328 u90 90),Z1167,Z1167⟩,⟨(R Z2236 u108 108),(R (R Z6359 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3063 127),(R Z7278 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4240⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4494,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1480,(R Z5536 u90 90),Z1480,Z1480⟩,⟨(R u113 Z2540 113),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,(R (R Z7529 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z749 79),Z4716,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1765,Z5714,Z1765,Z1765⟩,⟨Z2694,Z6938,Z2694,Z2694⟩,⟨Z3686,Z7663,Z3686,Z3686⟩⟩,⟨⟨(R (R Z1022 u68 68) u88 88),(R (R Z5228 u90 90) u106 106),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨(R u104 Z2009 104),(R Z5970 u68 68),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2899 104),(R (R Z7188 u24 24) u88 88),(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3930,Z7806,Z3930,Z3930⟩⟩,⟨⟨(R Z1283 u90 90),(R Z5356 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2303,Z6410,Z2303,Z2303⟩,⟨Z3115,(R (R Z7309 u24 24) u88 88),Z3115,Z3115⟩,(R Z4288 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4344 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1364,(R Z5399 u106 106),Z1364,Z1364⟩,⟨Z2351,Z6564,Z2351,Z2351⟩,⟨Z3195,(R (R Z7399 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z424 1),Z4548,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1511,(R Z5573 u90 90),Z1511,Z1511⟩,⟨(R u113 Z2576 113),(R Z6817 u68 68),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3493,(R (R Z7565 u24 24) u88 88),Z3493,Z3493⟩⟩,⟨⟨Z886,(R Z4831 u106 106),Z886,Z886⟩,⟨Z1826,(R Z5767 u126 126),Z1826,Z1826⟩,⟨(R u113 Z2745 113),Z6982,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3763,Z7697,Z3763,Z3763⟩⟩,⟨⟨Z1085,(R Z5267 u126 126),Z1085,Z1085⟩,⟨Z2084,Z6070,Z2084,Z2084⟩,⟨Z2971,Z7219,Z2971,Z2971⟩,⟨Z4026,Z7852,Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4406 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1396,(R Z5436 u106 106),Z1396,Z1396⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6710,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),(R (R (R Z7496 u24 24) u88 88) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4628,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5607 u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),(R Z6846 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3579,(R Z7607 u108 108),Z3579,Z3579⟩⟩,⟨⟨Z949,(R (R Z4888 u106 106) u126 126),Z949,Z949⟩,⟨(R Z1918 u102 102),(R Z5788 u126 126),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2804 u102 102) u126 126),(R Z7004 u108 108),(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩,⟨Z3830,(R Z7736 u108 108),Z3830,Z3830⟩⟩,⟨⟨(R Z1123 u88 88),Z5301,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2148,Z6230,Z2148,Z2148⟩,⟨(R u63 Z3024 63),Z7248,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4202⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4456,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1438,(R Z5511 u90 90),Z1438,Z1438⟩,⟨(R u113 Z2528 113),(R Z6755 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3270 63),(R (R Z7516 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u78 Z717 78),Z4684,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5671 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2682,Z6907,Z2682,Z2682⟩,⟨Z3642,(R Z7638 u108 108),Z3642,Z3642⟩⟩,⟨⟨Z985,Z5203,Z985,Z985⟩,⟨(R (R u38 Z1946 38) u40 40),(R (R Z5851 u106 106) u126 126),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨Z2855,Z7031,Z2855,Z2855⟩,⟨Z3872,(R Z7762 u108 108),Z3872,Z3872⟩⟩,⟨⟨(R Z1176 u88 88),(R (R Z5333 u90 90) u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2241,(R (R Z6368 u24 24) u88 88),Z2241,Z2241⟩,⟨Z3086,(R Z7284 u108 108),Z3086,Z3086⟩,Z4254⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z4510 u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1490,(R (R Z5541 u90 90) u126 126),Z1490,Z1490⟩,⟨(R u49 Z2544 49),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,(R (R Z7537 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z754 79),(R Z4728 u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1788,(R Z5733 u106 106),Z1788,Z1788⟩,⟨Z2698,(R (R Z6946 u24 24) u88 88),Z2698,Z2698⟩,⟨Z3704,Z7677,Z3704,Z3704⟩⟩,⟨⟨Z1051,(R Z5232 u90 90),Z1051,Z1051⟩,⟨(R u104 Z2061 104),(R Z5986 u68 68),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u49 Z2920 49),Z7198,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3986,(R Z7811 u108 108),Z3986,Z3986⟩⟩,⟨⟨Z1290,Z5363,Z1290,Z1290⟩,⟨Z2317,Z6442,Z2317,Z2317⟩,⟨(R Z3121 u108 108),(R (R Z7316 u24 24) u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩,Z4302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4312 u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1299,(R Z5372 u126 126),Z1299,Z1299⟩,⟨Z2328,Z6482,Z2328,Z2328⟩,⟨(R u63 Z3128 63),Z7331,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4526 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1495,(R Z5549 u90 90),Z1495,Z1495⟩,⟨(R u49 Z2549 49),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3357,(R (R Z7544 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z768 15),Z4778,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1800,Z5738,Z1800,Z1800⟩,⟨(R u49 Z2707 49),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3721,Z7685,Z3721,Z3721⟩⟩,⟨⟨Z1063,(R Z5240 u106 106),Z1063,Z1063⟩,⟨(R u104 Z2066 104),(R (R Z6010 u68 68) u108 108),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2940 113),(R (R Z7204 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3998,(R Z7835 u108 108),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4366 u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1375,Z5406,Z1375,Z1375⟩,⟨Z2360,Z6598,Z2360,Z2360⟩,⟨Z3200,(R (R Z7408 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4564 u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u78 Z1529 78),(R (R Z5580 u90 90) u126 126),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u49 Z2606 49),(R Z6828 u68 68),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3517,(R Z7583 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R (R Z911 u66 66) u90 90),Z4860,(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,⟨Z1834,(R Z5772 u106 106),Z1834,Z1834⟩,⟨(R u38 Z2767 38),Z6988,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3773,Z7711,Z3773,Z3773⟩⟩,⟨⟨Z1096,Z5274,Z1096,Z1096⟩,⟨(R (R Z2131 u73 73) u106 106),(R (R Z6178 u24 24) u88 88),(R (R Z2131 u73 73) u106 106),(R (R Z2131 u73 73) u106 106)⟩,⟨Z2984,Z7226,Z2984,Z2984⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4414 u90 90),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1405,Z5465,Z1405,Z1405⟩,⟨Z2477,(R Z6723 u68 68),Z2477,Z2477⟩,⟨(R u127 Z3257 127),(R (R Z7502 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4648 u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1630 u24 24),(R Z5634 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2666,(R Z6861 u68 68),Z2666,Z2666⟩,⟨Z3614,Z7620,Z3614,Z3614⟩⟩,⟨⟨Z966,Z4899,Z966,Z966⟩,⟨(R u38 Z1929 38),(R Z5837 u126 126),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2815 63),Z7012,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3849,Z7744,Z3849,Z3849⟩⟩,⟨⟨(R Z1128 u88 88),(R Z5312 u126 126),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2191,Z6306,Z2191,Z2191⟩,⟨(R u127 Z3049 127),Z7255,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4214⟩⟩,⟨⟨⟨(R u78 Z275 78),(R Z4468 u126 126),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1452,(R Z5521 u90 90),Z1452,Z1452⟩,⟨(R u113 Z2533 113),(R Z6763 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3295 127),(R (R Z7521 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z729 15),Z4696,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u38 Z1723 38),Z5700,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2687,Z6914,Z2687,Z2687⟩,⟨Z3672,Z7646,Z3672,Z3672⟩⟩,⟨⟨Z1005,Z5212,Z1005,Z1005⟩,⟨(R Z1998 u40 40),(R Z5861 u126 126),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7175,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3878,Z7774,Z3878,Z3878⟩⟩,⟨⟨Z1235,Z5341,Z1235,Z1235⟩,⟨Z2248,(R (R Z6388 u24 24) u88 88),Z2248,Z2248⟩,⟨Z3094,Z7289,Z3094,Z3094⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4326,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1311 u10 10),Z5378,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2343,Z6510,Z2343,Z2343⟩,⟨(R u127 Z3163 127),Z7356,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4534,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1500,(R (R Z5565 u90 90) u126 126),Z1500,Z1500⟩,⟨(R u113 Z2569 113),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3395,(R (R (R Z7558 u24 24) u88 88) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4813 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1814,(R Z5742 u126 126),Z1814,Z1814⟩,⟨(R u113 Z2731 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3739,Z7689,Z3739,Z3739⟩⟩,⟨⟨Z1074,(R Z5251 u106 106),Z1074,Z1074⟩,⟨(R u104 Z2076 104),(R Z6026 u68 68),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2952 113),(R (R Z7211 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z4006,(R Z7843 u108 108),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4378 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1388,Z5413,Z1388,Z1388⟩,⟨(R (R (R Z2395 u102 102) u106 106) u126 126),Z6662,(R (R (R Z2395 u102 102) u106 106) u126 126),(R (R (R Z2395 u102 102) u106 106) u126 126)⟩,⟨(R u63 Z3237 63),Z7442,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4574,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5585 u90 90) u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2622 113),(R Z6835 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3542,(R Z7592 u108 108),Z3542,Z3542⟩⟩,⟨⟨Z917,Z4866,Z917,Z917⟩,⟨(R u104 Z1850 104),Z5776,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u38 Z2773 38),Z6995,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3799,(R Z7724 u108 108),Z3799,Z3799⟩⟩,⟨⟨Z1110,(R Z5292 u106 106),Z1110,Z1110⟩,⟨Z2137,Z6198,Z2137,Z2137⟩,⟨(R (R Z3012 u106 106) u126 126),Z7236,(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩,(R Z4046 u126 126)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4420 u90 90) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1425,(R Z5488 u106 106),Z1425,Z1425⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6748 u68 68),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨(R u127 Z3263 127),(R (R Z7508 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u78 (R u74 Z704 74) 78),(R Z4662 u106 106),(R u78 (R u74 Z704 74) 78),(R u78 (R u74 Z704 74) 78)⟩,⟨(R Z1655 u80 80),(R Z5652 u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2671,(R (R Z6876 u68 68) u108 108),Z2671,Z2671⟩,⟨Z3618,(R Z7626 u108 108),Z3618,Z3618⟩⟩,⟨⟨Z972,Z5195,Z972,Z972⟩,⟨(R u38 Z1933 38),(R Z5843 u106 106),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2837 127),(R Z7022 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3861,(R Z7754 u108 108),Z3861,Z3861⟩⟩,⟨⟨(R Z1150 u24 24),Z5321,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2215,(R (R Z6350 u24 24) u88 88),Z2215,Z2215⟩,⟨(R u127 Z3057 127),Z7263,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4230⟩⟩,⟨⟨⟨Z300,(R Z4488 u106 106),Z300,Z300⟩,⟨Z1470,(R (R Z5531 u90 90) u126 126),Z1470,Z1470⟩,⟨(R u113 Z2537 113),(R Z6776 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3299 127),(R (R (R Z7526 u24 24) u88 88) u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4708 u126 126),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R Z1760 u66 66) u102 102) u106 106),(R Z5710 u106 106),(R (R (R Z1760 u66 66) u102 102) u106 106),(R (R (R Z1760 u66 66) u102 102) u106 106)⟩,⟨Z2691,Z6935,Z2691,Z2691⟩,⟨Z3682,Z7650,Z3682,Z3682⟩⟩,⟨⟨(R (R Z1019 u68 68) u88 88),(R Z5224 u90 90),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨(R u104 Z2004 104),(R Z5871 u126 126),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2891 104),Z7185,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3884,(R Z7790 u108 108),Z3884,Z3884⟩⟩,⟨⟨Z1260,Z5350,Z1260,Z1260⟩,⟨Z2256,(R (R Z6396 u24 24) u88 88),Z2256,Z2256⟩,⟨Z3108,(R (R Z7293 u24 24) u88 88),Z3108,Z3108⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4341 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1357,Z5391,Z1357,Z1357⟩,⟨Z2348,Z6530,Z2348,Z2348⟩,⟨(R Z3175 u126 126),Z7393,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4542,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1505,(R (R Z5569 u90 90) u106 106),Z1505,Z1505⟩,⟨(R u113 Z2573 113),(R (R Z6813 u68 68) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3467,(R (R Z7562 u24 24) u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4824 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1820,Z5750,Z1820,Z1820⟩,⟨(R u113 Z2739 113),Z6978,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3760,Z7694,Z3760,Z3760⟩⟩,⟨⟨Z1082,Z5262,Z1082,Z1082⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6054,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2958 113),Z7215,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z4020,(R Z7847 u108 108),Z4020,Z4020⟩⟩⟩,⟨⟨⟨Z147,(R (R Z4396 u90 90) u106 106),Z147,Z147⟩,⟨Z1393,(R (R Z5424 u90 90) u106 106),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6686 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),(R (R Z7489 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z618,Z4584,Z618,Z618⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5602,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2633 113),(R Z6842 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3566,Z7601,Z3566,Z3566⟩⟩,⟨⟨Z935,(R Z4885 u106 106),Z935,Z935⟩,⟨(R u38 Z1873 38),(R Z5782 u126 126),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2801 u126 126),Z6999,(R Z2801 u126 126),(R Z2801 u126 126)⟩,⟨Z3827,Z7728,Z3827,Z3827⟩⟩,⟨⟨Z1120,(R Z5296 u106 106),Z1120,Z1120⟩,⟨Z2142,Z6218,Z2142,Z2142⟩,⟨(R (R (R Z3016 u90 90) u106 106) u126 126),Z7245,(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R (R Z3016 u90 90) u106 106) u126 126)⟩,Z4191⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4432,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1429,(R Z5492 u106 106),Z1429,Z1429⟩,⟨(R u113 Z2525 113),(R Z6752 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),(R (R Z7512 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u78 (R u74 Z714 74) 78),Z4676,(R u78 (R u74 Z714 74) 78),(R u78 (R u74 Z714 74) 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5662 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2679,Z6902,Z2679,Z2679⟩,⟨Z3633,Z7633,Z3633,Z3633⟩⟩,⟨⟨Z979,Z5200,Z979,Z979⟩,⟨(R u38 Z1943 38),(R Z5848 u106 106),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2849 127),(R Z7028 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3866,(R Z7759 u108 108),Z3866,Z3866⟩⟩,⟨⟨Z1168,(R Z5329 u90 90),Z1168,Z1168⟩,⟨(R Z2237 u108 108),(R (R Z6362 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3068,Z7279,Z3068,Z3068⟩,Z4242⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4498,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1481,(R Z5537 u90 90),Z1481,Z1481⟩,⟨Z2541,(R Z6782 u68 68),Z2541,Z2541⟩,⟨Z3318,(R (R Z7530 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z750 79),(R Z4718 u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1770,Z5715,Z1770,Z1770⟩,⟨Z2695,Z6942,Z2695,Z2695⟩,⟨Z3688,Z7665,Z3688,Z3688⟩⟩,⟨⟨Z1023,(R Z5229 u90 90),Z1023,Z1023⟩,⟨(R u104 Z2010 104),(R (R (R Z5974 u24 24) u68 68) u88 88),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 Z2902 104),Z7191,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3934,Z7807,Z3934,Z3934⟩⟩,⟨⟨(R (R Z1285 u73 73) u90 90),Z5357,(R (R Z1285 u73 73) u90 90),(R (R Z1285 u73 73) u90 90)⟩,⟨Z2304,Z6414,Z2304,Z2304⟩,⟨(R Z3118 u108 108),(R (R Z7310 u24 24) u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4350,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1366,(R Z5401 u106 106),Z1366,Z1366⟩,⟨(R u38 Z2353 38),Z6566,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3196,(R (R Z7400 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z426 1),(R Z4550 u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1513,(R Z5574 u90 90),Z1513,Z1513⟩,⟨(R u113 Z2577 113),(R Z6818 u68 68),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3495,(R (R Z7566 u24 24) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z887,Z4836,Z887,Z887⟩,⟨Z1827,(R Z5768 u106 106),Z1827,Z1827⟩,⟨Z2750,Z6983,Z2750,Z2750⟩,⟨Z3764,Z7706,Z3764,Z3764⟩⟩,⟨⟨Z1086,Z5269,Z1086,Z1086⟩,⟨Z2089,Z6094,Z2089,Z2089⟩,⟨Z2977,Z7221,Z2977,Z2977⟩,Z4028⟩⟩,⟨⟨⟨Z164,(R Z4408 u90 90),Z164,Z164⟩,⟨Z1398,(R Z5447 u106 106),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6714 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),(R (R Z7497 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4634,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1606,(R Z5610 u106 106),Z1606,Z1606⟩,⟨Z2645,(R (R Z6851 u68 68) u108 108),Z2645,Z2645⟩,⟨Z3589,Z7609,Z3589,Z3589⟩⟩,⟨⟨Z960,Z4890,Z960,Z960⟩,⟨(R Z1919 u102 102),(R Z5818 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2805 u102 102) u126 126),Z7006,(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩,⟨Z3831,Z7739,Z3831,Z3831⟩⟩,⟨⟨(R Z1124 u88 88),Z5308,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2150,(R (R Z6238 u24 24) u88 88),Z2150,Z2150⟩,⟨(R u63 Z3025 63),Z7249,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4204⟩⟩,⟨⟨⟨Z244,Z4458,Z244,Z244⟩,⟨(R u76 Z1439 76),(R (R Z5514 u90 90) u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2529 113),(R Z6758 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z7517 u24 24) u88 88) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R u78 Z721 78) u80 80),Z4686,(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5689 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2683,Z6908,Z2683,Z2683⟩,⟨Z3644,Z7639,Z3644,Z3644⟩⟩,⟨⟨Z986,Z5204,Z986,Z986⟩,⟨(R (R u38 Z1948 38) u40 40),(R (R Z5852 u106 106) u126 126),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z2859,Z7032,Z2859,Z2859⟩,⟨Z3873,Z7763,Z3873,Z3873⟩⟩,⟨⟨(R Z1177 u88 88),(R Z5335 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2243,(R (R Z6370 u24 24) u88 88),Z2243,Z2243⟩,⟨Z3087,(R Z7285 u108 108),Z3087,Z3087⟩,(R Z4258 u90 90)⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4514,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1491,(R (R Z5544 u90 90) u106 106),Z1491,Z1491⟩,⟨(R u49 Z2545 49),(R (R (R Z6795 u24 24) u68 68) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3335,(R (R Z7538 u24 24) u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z755 79),(R Z4732 u126 126),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1789,(R Z5734 u106 106),Z1789,Z1789⟩,⟨Z2699,(R (R Z6947 u24 24) u88 88),Z2699,Z2699⟩,⟨Z3708,(R Z7680 u108 108),Z3708,Z3708⟩⟩,⟨⟨Z1052,(R Z5233 u90 90),Z1052,Z1052⟩,⟨(R u104 Z2062 104),(R Z5990 u68 68),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u49 Z2921 49),Z7199,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3988,Z7812,Z3988,Z3988⟩⟩,⟨⟨Z1292,(R Z5366 u106 106),Z1292,Z1292⟩,⟨Z2318,Z6446,Z2318,Z2318⟩,⟨(R Z3122 u108 108),(R (R Z7317 u24 24) u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩,Z4304⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26813 ok26813)
