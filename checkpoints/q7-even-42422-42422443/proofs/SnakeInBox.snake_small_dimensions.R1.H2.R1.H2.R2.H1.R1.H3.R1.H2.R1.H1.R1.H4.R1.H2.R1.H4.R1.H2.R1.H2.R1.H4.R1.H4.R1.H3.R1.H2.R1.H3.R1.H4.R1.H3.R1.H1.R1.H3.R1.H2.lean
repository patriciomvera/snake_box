import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s25030 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119859854393360) (lf 57349) (lf 57349)) (node (lf 12550758539) (lf 123155772080156) (lf 12550758539) (lf 12550758539)) (node (lf 12691900403601495359512) (lf 12819251250) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 114852675792889672658419772) (lf 972886378143219782) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15944059559947) (lf 981891933365026870) (lf 15944059559947) (lf 15944059559947)) (node (lf 138001394393267) (lf 7516717108) (lf 138001394393267) (lf 138001394393267)) (node (lf 12987084341976450695256) (lf 990900776048754758) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3285391)) (node (node (lf 5838675991) (lf 1117012565295038554) (lf 5838675991) (lf 5838675991)) (node (lf 118211393167559) (lf 1008919572671742016) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726091) (lf 9395552268) (lf 15906726091) (lf 15906726091)) (lf 3506491)) (node (node (lf 121506840682645) (lf 702645109048705048) (lf 121506840682645) (lf 121506840682645)) (node (lf 16040714443) (lf 138553498501216) (lf 16040714443) (lf 16040714443)) (node (lf 138554908754148) (lf 111062620389426) (lf 138554908754148) (lf 138554908754148)) (lf 3342691))) (node (node (node (lf 1335443) (lf 107212585173016) (lf 1335443) (lf 1335443)) (node (lf 1466419) (lf 7516618798) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 14966997074) (lf 1794139) (lf 1794139)) (lf 9445872513899808129212)) (node (node (lf 113259295359110) (lf 1335360) (lf 113259295359110) (lf 113259295359110)) (node (lf 68723570860061) (lf 917556) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 990910671653404760) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326221)) (node (node (lf 48929945329673) (lf 963853888912556048) (lf 48929945329673) (lf 48929945329673)) (node (lf 48933166964745) (lf 138546787516480) (lf 48933166964745) (lf 48933166964745)) (node (lf 16980484325) (lf 9002857861673805905932) (lf 16980484325) (lf 16980484325)) (lf 3162439)) (node (node (lf 221199) (lf 7896107267041817853976) (lf 221199) (lf 221199)) (node (lf 63228026183699) (lf 1826879) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577781943) (lf 118760409858116) (lf 16577781943) (lf 16577781943)) (lf 3482023))) (node (node (node (lf 1543577607) (lf 1008895937198424092) (lf 1543577607) (lf 1543577607)) (node (lf 33538661834773) (lf 1008919572671741998) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956933029609626) (lf 16376389748) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105567)) (node (node (lf 5570453523) (lf 1117002669690388552) (lf 5570453523) (lf 5570453523)) (node (lf 1441187619047702560) (lf 123157516910646) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7852630117) (lf 846758097832804360) (lf 7852630117) (lf 7852630117)) (lf 3522845)) (node (node (lf 3959660571) (lf 426000) (lf 3959660571) (lf 3959660571)) (node (lf 12175328513094792527882) (lf 8265123239698251857992) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7986913395) (lf 846758097832951828) (lf 7986913395) (lf 7986913395)) (lf 3490127)) (node (node (lf 1564823) (lf 9150593950447406153752) (lf 1564823) (lf 1564823)) (node (lf 48934106587207) (lf 122609640030216) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130805) (lf 129756465823826) (lf 16712130805) (lf 16712130805)) (lf 3416479))) (node (node (node (lf 1812045835) (lf 109955995164724) (lf 1812045835) (lf 1812045835)) (node (lf 16577388723) (lf 100059853537332) (lf 16577388723) (lf 16577388723)) (node (lf 139103053766813) (lf 105015977771068) (lf 139103053766813) (lf 139103053766813)) (lf 8658034801)) (node (node (lf 29139004465157) (lf 15033172035) (lf 29139004465157) (lf 29139004465157)) (node (lf 1459205866317692932) (lf 119859250413626) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 66528037642343) (lf 16375513096) (lf 66528037642343) (lf 66528037642343)) (lf 3326251)) (node (node (lf 51129237069837) (lf 13825064976) (lf 51129237069837) (lf 51129237069837)) (node (lf 1941701) (lf 981897975981359182) (lf 1941701) (lf 1941701)) (node (lf 16309182643) (lf 14764703782) (lf 16309182643) (lf 16309182643)) (lf 3277149)) (node (node (lf 15100813465) (lf 837755300114546716) (lf 15100813465) (lf 15100813465)) (node (lf 8191327264458147414166) (lf 14966489108) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255135803) (lf 9002857878166480322602) (lf 8255135803) (lf 8255135803)) (lf 119857706909763)))) (node (node (node (node (lf 155659) (lf 138549404860432) (lf 155659) (lf 155659)) (node (lf 1400973) (lf 9150566931048665137180) (lf 1400973) (lf 1400973)) (node (lf 136903762043081) (lf 14966816828) (lf 136903762043081) (lf 136903762043081)) (node (lf 139105067245789) (lf 972892975212986450) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1206980094170578948) (lf 102265520652346) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 138001260109979) (lf 963880277192015924) (lf 138001260109979) (lf 138001260109979)) (node (lf 15101305049) (lf 1099000917913403462) (lf 15101305049) (lf 15101305049)) (lf 3350935)) (node (node (lf 10268893331) (lf 123158389456992) (lf 10268893331) (lf 10268893331)) (node (lf 127008023109831) (lf 14630469696) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 108861046964236) (lf 16846250187) (lf 16846250187)) (lf 3408193)) (node (node (lf 121506572181645) (lf 1008889885857529880) (lf 121506572181645) (lf 121506572181645)) (node (lf 16040714383) (lf 8265123247394833252438) (lf 16040714383) (lf 16040714383)) (node (lf 8121147479) (lf 129754318340146) (lf 8121147479) (lf 8121147479)) (lf 3309929))) (node (node (node (lf 872488965) (lf 89620667072540) (lf 872488965) (lf 872488965)) (node (lf 63225878454323) (lf 113254932676654) (lf 63225878454323) (lf 63225878454323)) (node (lf 51133398212635) (lf 14967046232) (lf 51133398212635) (lf 51133398212635)) (lf 1056887)) (node (node (lf 1224988445433233416) (lf 119857706909760) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 68723570810909) (lf 117655261069364) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876131) (lf 1062972122102333528) (lf 1876131) (lf 1876131)) (lf 3490065)) (node (node (lf 10330573011789929414664) (lf 85765396856848) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 57729259970569) (lf 8043708267617806041160) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584211023) (lf 93468420816916) (lf 7584211023) (lf 7584211023)) (lf 3293511)) (node (node (lf 778255) (lf 8265069170114444247064) (lf 778255) (lf 778255)) (node (lf 12470512453668770955282) (lf 122609640030271) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528440393833) (lf 134153572876356) (lf 66528440393833) (lf 66528440393833)) (lf 3178869))) (node (node (node (lf 4765048839) (lf 1134996726765027356) (lf 4765048839) (lf 4765048839)) (node (lf 1387141674136125460) (lf 14630469678) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 53332555816989) (lf 122610042732582) (lf 53332555816989) (lf 53332555816989)) (lf 2056415)) (node (node (lf 14161191059) (lf 981897979403911246) (lf 14161191059) (lf 14161191059)) (node (lf 1441222253865320480) (lf 963870383332311094) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 15906676933) (lf 81370839941128) (lf 15906676933) (lf 15906676933)) (lf 3473695)) (node (node (lf 6107389979) (lf 12214255632) (lf 6107389979) (lf 6107389979)) (node (lf 15772278987) (lf 1117002666804641864) (lf 15772278987) (lf 15772278987)) (node (lf 7986896947) (lf 846758100785922068) (lf 7986896947) (lf 7986896947)) (lf 3359063)) (node (node (lf 2214830105) (lf 837755296490618908) (lf 2214830105) (lf 2214830105)) (node (lf 48934106488855) (lf 6980100104) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114393) (lf 129756868477016) (lf 16712114393) (lf 16712114393)) (lf 3359103))) (node (node (node (lf 5033517067) (lf 1335348) (lf 5033517067) (lf 5033517067)) (node (lf 16711606425) (lf 900822184887795764) (lf 16711606425) (lf 16711606425)) (node (lf 16980353181) (lf 909834883244310596) (lf 16980353181) (lf 16980353181)) (lf 8657969217)) (node (node (lf 86321931657363) (lf 917571) (lf 86321931657363) (lf 86321931657363)) (node (lf 15369576645) (lf 8265123232001670463546) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642313) (lf 990895278289027080) (lf 66528037642313) (lf 66528037642313)) (lf 3162419)) (node (node (lf 51131384569877) (lf 15033171984) (lf 51131384569877) (lf 51131384569877)) (node (lf 1941645) (lf 9298276019115222040654) (lf 1941645) (lf 1941645)) (node (lf 68727329415221) (lf 97867943788586) (lf 68727329415221) (lf 68727329415221)) (lf 3375457)) (node (node (lf 352291) (lf 1008892084880932892) (lf 352291) (lf 352291)) (node (lf 1777753) (lf 891794096455729172) (lf 1777753) (lf 1777753)) (node (lf 16980598971) (lf 8117450201319434911804) (lf 16980598971) (lf 16980598971)) (lf 89620666875920)))) (node (node (node (node (lf 1138821) (lf 927831143637172248) (lf 1138821) (lf 1138821)) (node (lf 1548429) (lf 1134992876326748188) (lf 1548429) (lf 1548429)) (node (lf 123709622395033) (lf 13289119814) (lf 123709622395033) (lf 123709622395033)) (node (lf 141304224719037) (lf 1098997064119681112) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1155205) (lf 102265521045562) (lf 1155205) (lf 1155205)) (node (lf 9224227824150619963546) (lf 1135017065582231604) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101272225) (lf 1004423676739420234) (lf 15101272225) (lf 15101272225)) (lf 3260681)) (node (node (lf 12282159251) (lf 136350381572208) (lf 12282159251) (lf 12282159251)) (node (lf 8486430125394151096454) (lf 16912449600) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727060930667) (lf 120955675049996) (lf 68727060930667) (lf 68727060930667)) (lf 3522881)) (node (node (lf 8117414157133615939732) (lf 1008889885857579032) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8781650092016033906830) (lf 1135024762163953750) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986667575) (lf 111063291478076) (lf 7986667575) (lf 7986667575)) (lf 3260781))) (node (node (node (lf 4630618117) (lf 900805692213190684) (lf 4630618117) (lf 4630618117)) (node (lf 92487031319406406267060242) (lf 7516717102) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 138003542139091) (lf 1564776) (lf 138003542139091) (lf 138003542139091)) (lf 1007711)) (node (node (lf 1204243) (lf 138549404860480) (lf 1204243) (lf 1204243)) (node (lf 16980091037) (lf 138546787516468) (lf 16980091037) (lf 16980091037)) (node (lf 1990891) (lf 129749620686943) (lf 1990891) (lf 1990891)) (lf 3293461)) (node (node (lf 14563877015) (lf 1008892084880637968) (lf 14563877015) (lf 14563877015)) (node (lf 14564270279) (lf 119860189937736) (lf 14564270279) (lf 14564270279)) (node (lf 16040943823) (lf 108861583835156) (lf 16040943823) (lf 16040943823)) (lf 3244363)) (node (node (lf 1319055) (lf 10201464856) (lf 1319055) (lf 1319055)) (node (lf 133605092909203) (lf 81370235961352) (lf 133605092909203) (lf 133605092909203)) (node (lf 70926621024345) (lf 129755660517446) (lf 70926621024345) (lf 70926621024345)) (lf 3375481))) (node (node (node (lf 13745036271623) (lf 548910) (lf 13745036271623) (lf 13745036271623)) (node (lf 1387172460931489812) (lf 16912449582) (lf 1387172460931489812) (lf 1387172460931489812)) (node (lf 1567305453124927516) (lf 1062942977796333610) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 2023615)) (node (node (lf 14161240211) (lf 14362001443) (lf 14161240211) (lf 14161240211)) (node (lf 614467) (lf 963872580610555962) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 12616957960) (lf 7047274567) (lf 7047274567)) (lf 3211559)) (node (node (lf 14698127515) (lf 123151745286160) (lf 14698127515) (lf 14698127515)) (node (lf 8634058124478159274122) (lf 119860592590926) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577896691) (lf 891794097059708948) (lf 16577896691) (lf 16577896691)) (lf 3211609)) (node (node (lf 2214797329) (lf 1008892084880834588) (lf 2214797329) (lf 2214797329)) (node (lf 103367511432038939215052822) (lf 14966423564) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615731) (lf 15838576744) (lf 8389615731) (lf 8389615731)) (lf 3506559))) (node (node (node (lf 13624254603) (lf 123158389325876) (lf 13624254603) (lf 13624254603)) (node (lf 33539064487979) (lf 1008908577555300404) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 1004421477313478724) (lf 778331) (lf 778331)) (lf 17249018081)) (node (node (lf 85772108734610) (lf 16912769148) (lf 85772108734610) (lf 85772108734610)) (node (lf 1630279) (lf 963880277192015936) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 990910671452045320) (lf 1925227) (lf 1925227)) (lf 3506485)) (node (node (lf 85837127663781805736280076) (lf 1008923970718318608) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1695823) (lf 136353804124246) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681444) (lf 111062083518506) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3490145)) (node (node (lf 56628540203047) (lf 7600959364060951412764) (lf 56628540203047) (lf 56628540203047)) (node (lf 66526426882121) (lf 990873288258060308) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846250171) (lf 972880880585080892) (lf 16846250171) (lf 16846250171)) (lf 100066497314832)))) (node (node (node (node (lf 1138823) (lf 981874339165716504) (lf 1138823) (lf 1138823)) (node (lf 129754989936780) (lf 109955995041838) (lf 129754989936780) (lf 129754989936780)) (node (lf 1008925627905540248) (lf 13556768842) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 139104664395965)) (node (node (lf 5301739535) (lf 109962102112320) (lf 5301739535) (lf 5301739535)) (node (lf 35738222026781) (lf 1135020364117164084) (lf 35738222026781) (lf 35738222026781)) (node (lf 876647) (lf 1004423677276291154) (lf 876647) (lf 876647)) (lf 3195149)) (node (node (lf 14429905047) (lf 1135043458626453624) (lf 14429905047) (lf 14429905047)) (node (lf 48933166964805) (lf 123152819290176) (lf 48933166964805) (lf 48933166964805)) (node (lf 1639378441600868452) (lf 7453250294686092181516) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3227973)) (node (node (lf 270359) (lf 10201071640) (lf 270359) (lf 270359)) (node (lf 1843401) (lf 1117015860944175200) (lf 1843401) (lf 1843401)) (node (lf 16712130743) (lf 12617318460) (lf 16712130743) (lf 16712130743)) (lf 3375473))) (node (node (node (lf 13221666949) (lf 10940022812) (lf 13221666949) (lf 13221666949)) (node (lf 1089973376620322978) (lf 1008916274136809518) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003407790235) (lf 15838576735) (lf 138003407790235) (lf 138003407790235)) (lf 115457138689183988937637950)) (node (node (lf 5570207763) (lf 13423370312) (lf 5570207763) (lf 5570207763)) (node (lf 516151) (lf 109963377180726) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 891789696731021320) (lf 1876069) (lf 1876069)) (lf 3490073)) (node (node (lf 14563942553) (lf 123151745138704) (lf 14563942553) (lf 14563942553)) (node (lf 58829979639883) (lf 138551887888456) (lf 58829979639883) (lf 58829979639883)) (node (lf 70926084186217) (lf 120956211920916) (lf 70926084186217) (lf 70926084186217)) (lf 3359055)) (node (node (lf 1269903) (lf 963853890657894424) (lf 1269903) (lf 1269903)) (node (lf 1089988771729391762) (lf 105015977410568) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13872496543863466164312) (lf 134153975529546) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 3539321))) (node (node (node (lf 9740205138888510980100) (lf 136352529055790) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 65424633159703) (lf 1117015860944044078) (lf 65424633159703) (lf 65424633159703)) (node (lf 139103322218715) (lf 1099000916571226162) (lf 139103322218715) (lf 139103322218715)) (lf 8658067577)) (node (node (lf 29138736029715) (lf 14631067738) (lf 29138736029715) (lf 29138736029715)) (node (lf 1663171) (lf 109963645616186) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 14496235528) (lf 6912794663) (lf 6912794663)) (lf 3162411)) (node (node (lf 14698111115) (lf 963880277192015888) (lf 14698111115) (lf 14698111115)) (node (lf 1663117) (lf 138552290541646) (lf 1663117) (lf 1663117)) (node (lf 16577880275) (lf 12616957990) (lf 16577880275) (lf 16577880275)) (lf 3391835)) (node (node (lf 6509830161) (lf 837755296893321244) (lf 6509830161) (lf 6509830161)) (node (lf 135804116164807) (lf 990868890211549196) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255332443) (lf 891820483057057830) (lf 8255332443) (lf 8255332443)) (lf 10939293760))) (node (node (node (lf 13624369291) (lf 12215148598) (lf 13624369291) (lf 13624369291)) (node (lf 94905178124558541550665754) (lf 113254932676660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 909835982755938374) (lf 1827035) (lf 1827035)) (lf 3195139)) (node (node (lf 1237015) (lf 1117010366271782998) (lf 1237015) (lf 1237015)) (node (lf 98530627489893313900199942) (lf 1135017065582231616) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8255266891) (lf 134148204068872) (lf 8255266891) (lf 8255266891)) (lf 3522871)) (node (node (lf 103914386186381) (lf 1008926169741606928) (lf 103914386186381) (lf 103914386186381)) (node (lf 12322848423038629232654) (lf 136354072559706) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104933028069) (lf 134151828045866) (lf 139104933028069) (lf 139104933028069)) (lf 3195235)) (node (node (lf 32438747488267) (lf 113260167282716) (lf 32438747488267) (lf 32438747488267)) (node (lf 53332287234073) (lf 1826854) (lf 53332287234073) (lf 53332287234073)) (node (lf 68727732019293) (lf 7969885260326791331908) (lf 68727732019293) (lf 68727732019293)) (lf 1335312))))) (node (node (node (node (node (lf 90117) (lf 123156241842192) (lf 90117) (lf 90117)) (node (lf 15772115115) (lf 10469900316) (lf 15772115115) (lf 15772115115)) (node (lf 123709622509769) (lf 14966734898) (lf 123709622509769) (lf 123709622509769)) (node (lf 114852675792889672658288700) (lf 8707836089169320017990) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15944059559941) (lf 100066497790006) (lf 15944059559941) (lf 15944059559941)) (node (lf 138001394393243) (lf 138546787123252) (lf 138001394393243) (lf 138001394393243)) (node (lf 106390194929471084095537184) (lf 1004423676470984774) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3293443)) (node (node (lf 3691175955) (lf 1117012567442522202) (lf 3691175955) (lf 3691175955)) (node (lf 113812943986823) (lf 113257214492736) (lf 113812943986823) (lf 113812943986823)) (node (lf 15906726059) (lf 97865930522636) (lf 15906726059) (lf 15906726059)) (lf 3522875)) (node (node (lf 103914654638221) (lf 85772107743256) (lf 103914654638221) (lf 103914654638221)) (node (lf 13893197967) (lf 16643981424) (lf 13893197967) (lf 13893197967)) (node (lf 138555110105316) (lf 118759201898546) (lf 138555110105316) (lf 138555110105316)) (lf 3178857))) (node (node (node (lf 1597587) (lf 1116999920173121560) (lf 1597587) (lf 1597587)) (node (lf 32439284441139) (lf 12214255662) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133398278219) (lf 14496235583) (lf 51133398278219) (lf 51133398278219)) (lf 9335178535360133824700)) (node (node (lf 9346855575561) (lf 548928) (lf 9346855575561) (lf 9346855575561)) (node (lf 35738221977629) (lf 16643981364) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892581) (lf 1004423677678944344) (lf 1892581) (lf 1892581)) (lf 3375377)) (node (node (lf 10330320810210796666888) (lf 1008889885857349648) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 57729259986953) (lf 1135043453861691456) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941733) (lf 7969885229540465754124) (lf 1941733) (lf 1941733)) (lf 3211591)) (node (node (lf 778267) (lf 8265042148516679974936) (lf 778267) (lf 778267)) (node (lf 12470512453668972421186) (lf 122607492390962) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577650871) (lf 120959433146436) (lf 16577650871) (lf 16577650871)) (lf 3506545))) (node (node (node (lf 2617319431) (lf 89620667564060) (lf 2617319431) (lf 2617319431)) (node (lf 64325524299827) (lf 1117005965339246638) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956382669815962) (lf 107758515421222) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105535)) (node (node (lf 10134659219) (lf 1135017068199903304) (lf 10134659219) (lf 10134659219)) (node (lf 1441222253865320508) (lf 12214730806) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 7315693637) (lf 882786895388639240) (lf 7315693637) (lf 7315693637)) (lf 3359007)) (node (node (lf 6107144219) (lf 117653515960336) (lf 6107144219) (lf 6107144219)) (node (lf 12175328519691862294538) (lf 9298140907827865796680) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679251) (lf 882786895388786708) (lf 7852679251) (lf 7852679251)) (lf 3539279)) (node (node (lf 1826967) (lf 1116976278525575192) (lf 1826967) (lf 1826967)) (node (lf 65426915254355) (lf 122610042732552) (lf 65426915254355) (lf 65426915254355)) (node (lf 16712130777) (lf 134154512400466) (lf 16712130777) (lf 16712130777)) (lf 3441021))) (node (node (node (lf 2885787659) (lf 109964249595956) (lf 2885787659) (lf 2885787659)) (node (lf 1107989974220161174) (lf 900819985864507444) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980386013) (lf 1062952873400983612) (lf 16980386013) (lf 16980386013)) (lf 8658034785)) (node (node (lf 10182728842672787832836) (lf 15033983072) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11953940559313576148996) (lf 123157785346106) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500755017) (lf 882808885621522440) (lf 66527500755017) (lf 66527500755017)) (lf 3359023)) (node (node (lf 51129505521677) (lf 1008919572671741968) (lf 51129505521677) (lf 51129505521677)) (node (lf 1613965) (lf 9150593980134220103758) (lf 1613965) (lf 1613965)) (node (lf 2007157) (lf 852006) (lf 2007157) (lf 2007157)) (lf 3293533)) (node (node (lf 123156108116120) (lf 9297996768450533867548) (lf 123156108116120) (lf 123156108116120)) (node (lf 9076798002144061571222) (lf 81370236108820) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599027) (lf 7969903260431649685546) (lf 16980599027) (lf 16980599027)) (lf 123156241842243)))) (node (node (node (node (lf 286739) (lf 878287699444989976) (lf 286739) (lf 286739)) (node (lf 1941675) (lf 1008892085954936860) (lf 1941675) (lf 1941675)) (node (lf 119311441666201) (lf 13154902084) (lf 119311441666201) (lf 119311441666201)) (node (lf 139105067245757) (lf 1062964968028962898) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537246859) (lf 900822190994817082) (lf 10537246859) (lf 10537246859)) (node (lf 7010609527555859234970) (lf 981894675969933364) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709890961569) (lf 1004418179181199434) (lf 123709890961569) (lf 123709890961569)) (lf 3178761)) (node (node (lf 10268893319) (lf 1117015865977405536) (lf 10268893319) (lf 10268893319)) (node (lf 118211393151111) (lf 15033172032) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250155) (lf 111060070252556) (lf 16846250155) (lf 16846250155)) (lf 3440961)) (node (node (lf 121508719730837) (lf 900803493190074392) (lf 121508719730837) (lf 121508719730837)) (node (lf 131405532717255) (lf 1008923971792142422) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147447) (lf 134152364916786) (lf 8121147447) (lf 8121147447)) (lf 3178861))) (node (node (node (lf 1409359877) (lf 819744752848519196) (lf 1409359877) (lf 1409359877)) (node (lf 63225475784723) (lf 524334) (lf 63225475784723) (lf 63225475784723)) (node (lf 50033349713947) (lf 14765514844) (lf 50033349713947) (lf 50033349713947)) (lf 1056863)) (node (node (lf 1224996691971784716) (lf 123156241842240) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12685107357) (lf 1135024762163740724) (lf 12685107357) (lf 12685107357)) (node (lf 1925351) (lf 1099000919121363032) (lf 1925351) (lf 1925351)) (lf 3522833)) (node (node (lf 10330573015638421454856) (lf 85766202163216) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 57730333745161) (lf 8265069196502723313736) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584210991) (lf 97866467393556) (lf 7584210991) (lf 7584210991)) (lf 3342663)) (node (node (lf 86441664369572614215221262) (lf 117657945423896) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 102158438020456222074355730) (lf 122610042732607) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528440295513) (lf 118760544075846) (lf 66528440295513) (lf 66528440295513)) (lf 3277173))) (node (node (node (lf 13355835527) (lf 13086654510) (lf 13355835527) (lf 13355835527)) (node (lf 1387172460931489842) (lf 15033172014) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 68725718605853) (lf 134155384815654) (lf 68725718605853) (lf 68725718605853)) (lf 2056383)) (node (node (lf 12013723795) (lf 1008919577168183374) (lf 12013723795) (lf 12013723795)) (node (lf 1597507) (lf 900822184887844922) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 311304) (lf 16443547845) (lf 16443547845)) (lf 3490079)) (node (node (lf 10537361555) (lf 12482723856) (lf 10537361555) (lf 10537361555)) (node (lf 15772377291) (lf 1135017065582559304) (lf 15772377291) (lf 15772377291)) (node (lf 8255332435) (lf 7305793440084505690132) (lf 8255332435) (lf 8255332435)) (lf 3424599)) (node (node (lf 2214830097) (lf 85766202359836) (lf 2214830097) (lf 2214830097)) (node (lf 65426781003847) (lf 134155384815624) (lf 65426781003847) (lf 65426781003847)) (node (lf 17249018073) (lf 134154915053656) (lf 17249018073) (lf 17249018073)) (lf 3383707))) (node (node (node (lf 9597722763) (lf 548916) (lf 9597722763) (lf 9597722763)) (node (lf 2039961) (lf 927843783054671924) (lf 2039961) (lf 2039961)) (node (lf 1135030266232520860) (lf 1004413780731969604) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8657838145)) (node (node (lf 86321931657349) (lf 1597552) (lf 86321931657349) (lf 86321931657349)) (node (lf 13490495621) (lf 9298167921729048674362) (lf 13490495621) (lf 13490495621)) (node (lf 108807751488355205487820872) (lf 103361072824328) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3195187)) (node (node (lf 51131384569869) (lf 917520) (lf 51131384569869) (lf 51131384569869)) (node (lf 15906611397) (lf 119861129461846) (lf 15906611397) (lf 15906611397)) (node (lf 68727597867061) (lf 103365502009386) (lf 68727597867061) (lf 68727597867061)) (lf 3408225)) (node (node (lf 417827) (lf 85769423683612) (lf 417827) (lf 417827)) (node (lf 53332287348809) (lf 909808494965243924) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846315739) (lf 882808888037507132) (lf 16846315739) (lf 16846315739)) (lf 107212852920336)))) (node (node (node (node (lf 1204357) (lf 927848735823216664) (lf 1204357) (lf 1204357)) (node (lf 1941693) (lf 9298275991627431346204) (lf 1941693) (lf 1941693)) (node (lf 136904298930329) (lf 13288333382) (lf 136904298930329) (lf 136904298930329)) (lf 141304224522429)) (node (node (lf 1286285) (lf 1116994973108994106) (lf 1286285) (lf 1286285)) (node (lf 9224227823600260169882) (lf 13825065012) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9445746397716005191840) (lf 1062960569982378058) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3293449)) (node (node (lf 14429642899) (lf 136352529055856) (lf 14429642899) (lf 14429642899)) (node (lf 8486466154191170060422) (lf 117655261069376) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930661) (lf 9396092940) (lf 68727060930661) (lf 68727060930661)) (lf 3547567)) (node (node (lf 8117414157133615939724) (lf 7379517368183718068248) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1695945) (lf 1008926170815397978) (lf 1695945) (lf 1695945)) (node (lf 16712130803) (lf 115461338054716) (lf 16712130803) (lf 16712130803)) (lf 3309933))) (node (node (node (lf 4630683653) (lf 900809546141335580) (lf 4630683653) (lf 4630683653)) (node (lf 102816619585683) (lf 927851479636181038) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439131) (lf 852063) (lf 121510733439131) (lf 121510733439131)) (lf 974959)) (node (node (lf 1543675923) (lf 927851485340483656) (lf 1543675923) (lf 1543675923)) (node (lf 138551150198940) (lf 837769590544482358) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990851) (lf 666609712007053320) (lf 1990851) (lf 1990851)) (lf 3326229)) (node (node (lf 10805780629) (lf 85769423388688) (lf 10805780629) (lf 10805780629)) (node (lf 14564270277) (lf 123158724870216) (lf 14564270277) (lf 14564270277)) (node (lf 16040911055) (lf 111060607123476) (lf 16040911055) (lf 16040911055)) (lf 3260747)) (node (node (lf 1564833) (lf 136349643374616) (lf 1564833) (lf 1564833)) (node (lf 133605361344659) (lf 1564680) (lf 133605361344659) (lf 133605361344659)) (node (lf 113643749955258445950943320) (lf 134153707094086) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 3424633))) (node (node (node (lf 13745036271621) (lf 1597486) (lf 13745036271621) (lf 13745036271621)) (node (lf 1499191) (lf 117655261069358) (lf 1499191) (lf 1499191)) (node (lf 1567320846287716380) (lf 891810589130145842) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 1958079)) (node (node (lf 14161436819) (lf 14362632278) (lf 14161436819) (lf 14161436819)) (node (lf 680003) (lf 1008908577555349562) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 13153894408) (lf 7047274535) (lf 7047274535)) (lf 3227943)) (node (node (lf 12550627475) (lf 7516717072) (lf 12550627475) (lf 12550627475)) (node (lf 1663173) (lf 123159127523406) (lf 1663173) (lf 1663173)) (node (lf 16846332147) (lf 1062930883168501780) (lf 16846332147) (lf 16846332147)) (lf 3277145)) (node (node (lf 4362346521) (lf 85769423585308) (lf 4362346521) (lf 4362346521)) (node (lf 119311441748167) (lf 882782499154460684) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615723) (lf 16375513192) (lf 8389615723) (lf 8389615723)) (lf 3539327))) (node (node (node (lf 11476787339) (lf 10939662388) (lf 11476787339) (lf 11476787339)) (node (lf 32439015923739) (lf 102262098051124) (lf 32439015923739) (lf 32439015923739)) (node (lf 778327) (lf 990899676537126980) (lf 778327) (lf 778327)) (lf 141304157634784)) (node (node (lf 83572884127876) (lf 16913031292) (lf 83572884127876) (lf 83572884127876)) (node (lf 47834058006599) (lf 1008916274136809536) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742795) (lf 1062968266563715080) (lf 7315742795) (lf 7315742795)) (lf 3359031)) (node (node (lf 86322065875085) (lf 117655261069328) (lf 86322065875085) (lf 86322065875085)) (node (lf 61028197556295) (lf 138552827412566) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724918087124272316468) (lf 118758665027626) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3514795)) (node (node (lf 10847144907794593103878) (lf 109961632350236) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48934106505241) (lf 81370840555540) (lf 48934106505241) (lf 48934106505241)) (node (lf 16846119099) (lf 9002983988851651575868) (lf 16846119099) (lf 16846119099)) (lf 102265520603152)))) (node (node (node (node (lf 1204359) (lf 981891931351760920) (lf 1204359) (lf 1204359)) (node (lf 61026049810471) (lf 113254932578350) (lf 61026049810471) (lf 61026049810471)) (node (lf 1117015867454570648) (lf 14966931530) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 9445872513900345131228)) (node (node (lf 5301985295) (lf 109955995164736) (lf 5301985295) (lf 5301985295)) (node (lf 68723839311931) (lf 14362001460) (lf 68723839311931) (lf 68723839311931)) (node (lf 942183) (lf 1062964968028889170) (lf 942183) (lf 942183)) (lf 3244301)) (node (node (lf 7896026202252887867526) (lf 702645106632753168) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 57729259987013) (lf 1117015860944044096) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980484331) (lf 6936777489418304241676) (lf 16980484331) (lf 16980484331)) (lf 3260741)) (node (node (lf 270351) (lf 1008889885857677336) (lf 270351) (lf 270351)) (node (lf 15034073288) (lf 1135030259722092640) (lf 15034073288) (lf 15034073288)) (node (lf 16577880279) (lf 129754989428796) (lf 16577880279) (lf 16577880279)) (lf 3408241))) (node (node (node (lf 107762072780933) (lf 10469531676) (lf 107762072780933) (lf 107762072780933)) (node (lf 1089971177395601554) (lf 1117002666804314158) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956933029675210) (lf 15839518828) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105595)) (node (node (lf 5570224147) (lf 981894680869027912) (lf 5570224147) (lf 5570224147)) (node (lf 516143) (lf 7896107283534492270646) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 972854491231649800) (lf 7315726437) (lf 7315726437)) (lf 3391773)) (node (node (lf 972865490711134356) (lf 7516569616) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 50033081278475) (lf 8265105225299742343240) (lf 50033081278475) (lf 50033081278475)) (node (lf 1657395039200723052) (lf 9932963860) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3408207)) (node (node (lf 1564827) (lf 9150548914451132366872) (lf 1564827) (lf 1564827)) (node (lf 1089990970752647314) (lf 122608700391432) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13872528070710259417176) (lf 118761349382226) (lf 13872528070710259417176) (lf 13872528070710259417176)) (lf 3187075))) (node (node (node (lf 9740205143286557491204) (lf 102265520603188) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11437512784544503578646) (lf 138546787516462) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709890977949) (lf 882808887433527356) (lf 123709890977949) (lf 123709890977949)) (lf 8658067569)) (node (node (lf 29139004465171) (lf 14631329882) (lf 29139004465171) (lf 29139004465171)) (node (lf 1728707) (lf 7896107285733515526202) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 14764703752) (lf 16040911047) (lf 16040911047)) (lf 3195179)) (node (node (lf 14698373275) (lf 1008916274136809488) (lf 14698373275) (lf 14698373275)) (node (lf 14832722117) (lf 8043744299713359953998) (lf 14832722117) (lf 14832722117)) (node (lf 16577880243) (lf 13153894438) (lf 16577880243) (lf 16577880243)) (lf 3490139)) (node (node (lf 6510092321) (lf 7379535384781250838556) (lf 6510092321) (lf 6510092321)) (node (lf 118211661586583) (lf 1062926485121916940) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255332411) (lf 972886377069330470) (lf 8255332411) (lf 8255332411)) (lf 109962102112323))) (node (node (node (lf 13624500363) (lf 13087719478) (lf 13624500363) (lf 13624500363)) (node (lf 94905178124558541550600218) (lf 524340) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 1004413780866187334) (lf 1827031) (lf 1827031)) (lf 3219847)) (node (node (lf 1677910035) (lf 1135024764781297750) (lf 1677910035) (lf 1677910035)) (node (lf 98531217785703672605851654) (lf 13825065024) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181262891) (lf 81373255860236) (lf 7181262891) (lf 7181262891)) (lf 3359035)) (node (node (lf 121508719730843) (lf 1117015860944044048) (lf 121508719730843) (lf 121508719730843)) (node (lf 12322920488879339945998) (lf 138553095848026) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135043461982863588) (lf 103366038880306) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3228003)) (node (node (lf 58827831894059) (lf 8265069172313467502620) (lf 58827831894059) (lf 58827831894059)) (node (lf 66526963769369) (lf 12819185706) (lf 66526963769369) (lf 66526963769369)) (node (lf 68727329366109) (lf 972885278631592004) (lf 68727329366109) (lf 68727329366109)) (lf 1597456))))) (node (node (node (node (node (lf 90119) (lf 10939662352) (lf 90119) (lf 90119)) (node (lf 1053944578863022218) (lf 136349911810076) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 136904298930391) (lf 12819333180) (lf 136904298930391) (lf 136904298930391)) (node (lf 114852675792889672121417788) (lf 9002983994349209714758) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 9887580933094851559428) (lf 1116992774085738550) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102816351084699) (lf 927851479636181044) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450695200) (lf 1062958370959122502) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3318163)) (node (node (lf 5838659603) (lf 1135026963804553306) (lf 5838659603) (lf 5838659603)) (node (lf 127008023060679) (lf 1135020364117164096) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943819) (lf 103363488743436) (lf 16040943819) (lf 16040943819)) (lf 3350935)) (node (node (lf 121508719763613) (lf 702645112269930520) (lf 121508719763613) (lf 121508719763613)) (node (lf 16040714439) (lf 16912449648) (lf 16040714439) (lf 16040714439)) (node (lf 2023543) (lf 120958225186866) (lf 2023543) (lf 2023543)) (lf 3211625))) (node (node (node (lf 7158066364012550996100) (lf 1134996726496591896) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30240126951443) (lf 12482723886) (lf 30240126951443) (lf 30240126951443)) (node (lf 51133398278171) (lf 14497079384) (lf 51133398278171) (lf 51133398278171)) (lf 9445872510601273245884)) (node (node (lf 18143082815497) (lf 1597504) (lf 18143082815497) (lf 18143082815497)) (node (lf 68723839311925) (lf 16912449588) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925349) (lf 122610042863704) (lf 1925349) (lf 1925349)) (lf 3440913)) (node (node (lf 84628054144109948558278664) (lf 1116976278524854288) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 57730333745221) (lf 113263120072776) (lf 57730333745221) (lf 57730333745221)) (node (lf 2072813) (lf 972854492306014220) (lf 2072813) (lf 2072813)) (lf 3227975)) (node (node (lf 188431) (lf 9150485864056349065240) (lf 188431) (lf 188431)) (node (lf 12470404365078690807826) (lf 122608834625599) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9150697582724241866934) (lf 13154189380) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3539313))) (node (node (node (lf 4764803079) (lf 1116982328255512604) (lf 4764803079) (lf 4764803079)) (node (lf 64324987412501) (lf 1135020364117164078) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810525) (lf 122609103093798) (lf 1810525) (lf 1810525)) (lf 2056439)) (node (node (lf 10403094675) (lf 13826023502) (lf 10403094675) (lf 10403094675)) (node (lf 11806492703664705601568) (lf 136351656640566) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852564549) (lf 891794094777597960) (lf 7852564549) (lf 7852564549)) (lf 3408159)) (node (node (lf 3959644179) (lf 7516618768) (lf 3959644179) (lf 3959644179)) (node (lf 99740291233317385788735498) (lf 9150593976835685220424) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679219) (lf 7969759133148945661972) (lf 7852679219) (lf 7852679219)) (lf 3162451)) (node (node (lf 1564815) (lf 1134990677303492632) (lf 1564815) (lf 1564815)) (node (lf 48934106587159) (lf 120952655151112) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303956283609) (lf 120960775323736) (lf 141303956283609) (lf 141303956283609)) (lf 3506557))) (node (node (node (lf 5033271307) (lf 113260637044788) (lf 5033271307) (lf 5033271307)) (node (lf 1499289) (lf 12214255668) (lf 1499289) (lf 1499289)) (node (lf 15101304989) (lf 1098981670956818492) (lf 15101304989) (lf 15101304989)) (lf 8658034753)) (node (node (lf 10182836929063844724740) (lf 917539) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11953940559313576148996) (lf 12483166266) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642341) (lf 891816085010481160) (lf 66528037642341) (lf 66528037642341)) (lf 3506479)) (node (node (lf 33537050976269) (lf 14362001424) (lf 33537050976269) (lf 33537050976269)) (node (lf 1941725) (lf 9298167932724164952142) (lf 1941725) (lf 1941725)) (node (lf 68727597867123) (lf 15838576678) (lf 68727597867123) (lf 68727597867123)) (lf 3342685)) (node (node (lf 1335331) (lf 900805692213428252) (lf 1335331) (lf 1335331)) (node (lf 9076798002144061472918) (lf 801722103908155412) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599019) (lf 7305793462074738245692) (lf 16980599019) (lf 16980599019)) (lf 136350381572163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212584681496) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12684976269) (lf 9150593952646429409308) (lf 12684976269) (lf 12684976269)) (node (lf 136903762043033) (lf 13154115652) (lf 136903762043033) (lf 136903762043033)) (node (lf 139105067049149) (lf 990910672257384536) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1155211) (lf 12483584058) (lf 1155211) (lf 1155211)) (node (lf 9224227824150620029098) (lf 1008916274136809524) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248821469) (lf 1004421477716131914) (lf 17248821469) (lf 17248821469)) (lf 3211529)) (node (node (lf 12282175639) (lf 1135030262339436640) (lf 12282175639) (lf 12282175639)) (node (lf 8486466157489772093634) (lf 917568) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15772246187) (lf 115458116829196) (lf 15772246187) (lf 15772246187)) (lf 3473729)) (node (node (lf 6936696433977169445004) (lf 927825091356950552) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 113813078204559) (lf 9150593984532266614870) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986896983) (lf 107764756545596) (lf 7986896983) (lf 7986896983)) (lf 3195245))) (node (node (node (lf 4630585349) (lf 837759151358033948) (lf 4630585349) (lf 4630585349)) (node (lf 63225878437907) (lf 117653516058670) (lf 63225878437907) (lf 63225878437907)) (node (lf 104576584825608357357961242) (lf 14764728412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1007735)) (node (node (lf 1224996691971784712) (lf 10939662400) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16980091067) (lf 123152819290164) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 1062970465587028060) (lf 1990887) (lf 1990887)) (lf 3178773)) (node (node (lf 10330573015638421438472) (lf 900805692213133328) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 13490512069) (lf 9150512912042392404040) (lf 13490512069) (lf 13490512069)) (node (lf 7449960527) (lf 103364025614356) (lf 7449960527) (lf 7449960527)) (lf 3162443)) (node (node (lf 1319067) (lf 119856968712216) (lf 1319067) (lf 1319067)) (node (lf 133605361377491) (lf 134155384815679) (lf 133605361377491) (lf 133605361377491)) (node (lf 70926621122665) (lf 120959567364166) (lf 70926621122665) (lf 70926621122665)) (lf 3309941))) (node (node (node (lf 13355901063) (lf 376867) (lf 13355901063) (lf 13355901063)) (node (lf 11363716799950764785684) (lf 917550) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 68725987057693) (lf 891806191083634730) (lf 68725987057693) (lf 68725987057693)) (lf 2023663)) (node (node (lf 14161207443) (lf 1008919579315667022) (lf 14161207443) (lf 14161207443)) (node (lf 565315) (lf 927843783054721082) (lf 565315) (lf 565315)) (node (lf 134156258156740) (lf 11408850952) (lf 134156258156740) (lf 134156258156740)) (lf 3522847)) (node (node (lf 10537361547) (lf 109955995140112) (lf 10537361547) (lf 10537361547)) (node (lf 14698504331) (lf 9298276015816687157320) (lf 14698504331) (lf 14698504331)) (node (lf 7718199347) (lf 882786897804951572) (lf 7718199347) (lf 7718199347)) (lf 3473751)) (node (node (lf 4362346525) (lf 900805692213329948) (lf 4362346525) (lf 4362346525)) (node (lf 47834326425623) (lf 12818939916) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315284696) (lf 14764802140) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 3408255))) (node (node (node (lf 10403029131) (lf 1597492) (lf 10403029131) (lf 10403029131)) (node (lf 16644489368) (lf 12482723892) (lf 16644489368) (lf 16644489368)) (node (lf 1826911) (lf 1004418178778546244) (lf 1826911) (lf 1826911)) (lf 17249050873)) (node (node (lf 702645114753925252) (lf 16644333688) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 15369543813) (lf 9298276008120105762874) (lf 15369543813) (lf 15369543813)) (node (lf 13282160193960349040712) (lf 1098981670956531720) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3375413)) (node (node (lf 85835946946058649289785356) (lf 16643981328) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 14832672909) (lf 123159664394326) (lf 14832672909) (lf 14832672909)) (node (lf 66528306044981) (lf 107763548586026) (lf 66528306044981) (lf 66528306044981)) (lf 3440993)) (node (node (lf 1400995) (lf 1116978477548437532) (lf 1400995) (lf 1400995)) (node (lf 66526963769431) (lf 972858889748545556) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315707) (lf 9002893916859104002108) (lf 16846315707) (lf 16846315707)) (lf 10939170832)))) (node (node (node (node (lf 1335429) (lf 10939990040) (lf 1335429) (lf 1335429)) (node (lf 1941645) (lf 102258474123310) (lf 1941645) (lf 1941645)) (node (lf 136903761928345) (lf 14966898758) (lf 136903761928345) (lf 136903761928345)) (lf 139104664527069)) (node (node (lf 1171471) (lf 1135009371618508858) (lf 1171471) (lf 1171471)) (node (lf 1548349) (lf 963883575726948404) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 1099000918181838922) (lf 843877) (lf 843877)) (lf 3326217)) (node (node (lf 12282159239) (lf 138549404860528) (lf 12282159239) (lf 12282159239)) (node (lf 8486466157489704943750) (lf 1135024762163740736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441600868458) (lf 129751768203276) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3178821)) (node (node (lf 8117414155484147122316) (lf 100065759117336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1843407) (lf 9150593986731289870426) (lf 1843407) (lf 1843407)) (node (lf 16712130791) (lf 118759872987196) (lf 16712130791) (lf 16712130791)) (lf 3342701))) (node (node (node (lf 10000375941) (lf 927831143905607708) (lf 10000375941) (lf 10000375941)) (node (lf 133603213631667) (lf 13422362670) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003407855819) (lf 1826920) (lf 138003407855819) (lf 138003407855819)) (lf 974943)) (node (node (lf 1812111379) (lf 13422362659) (lf 1812111379) (lf 1812111379)) (node (lf 532543) (lf 12214337590) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 9395339272) (lf 1990819) (lf 1990819)) (lf 3424537)) (node (node (lf 119307817394325) (lf 1134992876326060048) (lf 119307817394325) (lf 119307817394325)) (node (lf 118760746303684) (lf 13422690376) (lf 118760746303684) (lf 118760746303684)) (node (lf 131407344877774) (lf 115458653700116) (lf 131407344877774) (lf 131407344877774)) (lf 3293515)) (node (node (lf 1826977) (lf 138548666662936) (lf 1826977) (lf 1826977)) (node (lf 1089990970954113218) (lf 778248) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872528070710259515496) (lf 118760812511306) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 3449251))) (node (node (node (lf 40133315338245) (lf 119859854393390) (lf 40133315338245) (lf 40133315338245)) (node (lf 30239992635415) (lf 1135024762163740718) (lf 30239992635415) (lf 30239992635415)) (node (lf 1567320846489067548) (lf 1004418177570586674) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 9445859000902036996286)) (node (node (lf 7748434236364146507923) (lf 14362894422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1614019) (lf 102262098100282) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 13288128520) (lf 7986798663) (lf 7986798663)) (lf 3309863)) (node (node (lf 14698111123) (lf 138546787123216) (lf 14698111123) (lf 14698111123)) (node (lf 1810635) (lf 13825343566) (lf 1810635) (lf 1810635)) (node (lf 16443662547) (lf 11408850982) (lf 16443662547) (lf 16443662547)) (lf 3293529)) (node (node (lf 6509830169) (lf 1134992876326256668) (lf 6509830169) (lf 6509830169)) (node (lf 135804250415303) (lf 909804096918732812) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615707) (lf 134156257230956) (lf 8389615707) (lf 8389615707)) (lf 89620667195420))) (node (node (node (lf 13624270987) (lf 138549404860468) (lf 13624270987) (lf 13624270987)) (node (lf 67623924949035) (lf 1135009369000722484) (lf 67623924949035) (lf 67623924949035)) (node (lf 778319) (lf 1062957271447494724) (lf 778319) (lf 778319)) (lf 3162371)) (node (node (lf 85771907383428) (lf 981902379597906006) (lf 85771907383428) (lf 85771907383428)) (node (lf 47834057990151) (lf 109958679560256) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742763) (lf 1098997064119549960) (lf 7315742763) (lf 7315742763)) (lf 3424567)) (node (node (lf 103914386186389) (lf 1117010363385823248) (lf 103914386186389) (lf 103914386186389)) (node (lf 43435743043599) (lf 123159932829786) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936101522781798452) (lf 120957688315946) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3539297)) (node (node (lf 10847144912192639614982) (lf 8265042150715703230492) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 66526426882073) (lf 1062930883168428052) (lf 66526426882073) (lf 66526426882073)) (node (lf 9298289549712696230074) (lf 990895279094595644) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 10939269136)))) (node (node (node (node (lf 1335431) (lf 1008913529116033048) (lf 1335431) (lf 1335431)) (node (lf 11142328850567594852366) (lf 426030) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1117012018962432152) (lf 14094426194) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 9445872513900345131196)) (node (node (lf 13892706443) (lf 113260637044800) (lf 13892706443) (lf 13892706443)) (node (lf 33539064504349) (lf 14630469684) (lf 33539064504349) (lf 33539064504349)) (node (lf 942187) (lf 1062972121699680338) (lf 942187) (lf 942187)) (lf 3260685)) (node (node (lf 1253401) (lf 83567178874896) (lf 1253401) (lf 1253401)) (node (lf 40136939708425) (lf 1135030259721961536) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941739) (lf 7231970430594467725324) (lf 1941739) (lf 1941739)) (lf 3293509)) (node (node (lf 778273) (lf 83570400428056) (lf 778273) (lf 778273)) (node (lf 1728595) (lf 9298276029010826690656) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 134153036005436) (lf 16577880247) (lf 16577880247)) (lf 3441009))) (node (node (node (lf 1105927) (lf 13087506460) (lf 1105927) (lf 1105927)) (node (lf 1089973376418857106) (lf 1135017065582231598) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8191345281055680184474) (lf 16376127604) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105591)) (node (node (lf 3422773267) (lf 1008916278633300040) (lf 3422773267) (lf 3422773267)) (node (lf 1564859) (lf 9298059833138968330294) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 990868890009567240) (lf 7852597349) (lf 7852597349)) (lf 3473693)) (node (node (lf 1269787) (lf 4295393296) (lf 1269787) (lf 1269787)) (node (lf 12175328519692063694914) (lf 963880278936961096) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1657395039200723048) (lf 129752305074196) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3440975)) (node (node (lf 1826971) (lf 8265123213309972791320) (lf 1826971) (lf 1826971)) (node (lf 8929206034056095482002) (lf 111057050353672) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710125199448) (lf 120960372670546) (lf 13872528070710125199448) (lf 13872528070710125199448)) (lf 3219847))) (node (node (node (lf 9740205143287027277828) (lf 10939269172) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11437512784544503480342) (lf 1135043453861691438) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16980353243) (lf 891816086688284732) (lf 16980353243) (lf 16980353243)) (lf 8658067553)) (node (node (lf 29139004497941) (lf 15033172003) (lf 29139004497941) (lf 29139004497941)) (node (lf 1613893) (lf 9298059835337991585850) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 851976) (lf 16577781959) (lf 16577781959)) (lf 3244331)) (node (node (lf 8043618171440365453450) (lf 109958679560208) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15906611403) (lf 8265105228598277226574) (lf 15906611403) (lf 15906611403)) (node (lf 16846315731) (lf 13288128550) (lf 16846315731) (lf 16846315731)) (lf 3178845)) (node (node (lf 10805813401) (lf 102265050841116) (lf 10805813401) (lf 10805813401)) (node (lf 135804116066455) (lf 12819005460) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255266907) (lf 1062958370958917670) (lf 8255266907) (lf 8255266907)) (lf 113260637044803))) (node (node (node (lf 7453250302387237781643) (lf 963870386754863158) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916399648939) (lf 117653516058676) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 1004418178912763974) (lf 1827023) (lf 1827023)) (lf 3227907)) (node (node (lf 1677910023) (lf 1008926174237950042) (lf 1677910023) (lf 1677910023)) (node (lf 98531217821732469624815622) (lf 963883575726948416) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 6936642381429482881036) (lf 16040960235) (lf 16040960235)) (lf 3391803)) (node (node (lf 88521223348365) (lf 1135030259721961488) (lf 88521223348365) (lf 88521223348365)) (node (lf 12322920488879339913230) (lf 15033303136) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 138555110105330) (lf 107764085456946) (lf 138555110105330) (lf 138555110105330)) (lf 3260771)) (node (node (lf 58827026554891) (lf 117658213859356) (lf 58827026554891) (lf 58827026554891)) (node (lf 66526426767385) (lf 11409285162) (lf 66526426767385) (lf 66526426767385)) (node (lf 68727329366077) (lf 7969939304621831503942) (lf 68727329366077) (lf 68727329366077)) (lf 117658683621392))))) (node (node (node (node (node (lf 155655) (lf 136350381572112) (lf 155655) (lf 155655)) (node (lf 1548459) (lf 138548935098396) (lf 1548459) (lf 1548459)) (node (lf 123709622509721) (lf 12617244732) (lf 123709622509721) (lf 123709622509721)) (node (lf 139105067245805) (lf 1062958370959196230) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1206973497100812292) (lf 1135007172595253302) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 138001260109995) (lf 13422362676) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450662432) (lf 1062972120894373958) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3326211)) (node (node (lf 5838921751) (lf 123156241973344) (lf 5838921751) (lf 5838921751)) (node (lf 118210990497927) (lf 14362001472) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943787) (lf 107761535320076) (lf 16040943787) (lf 16040943787)) (lf 3375425)) (node (node (lf 103914386137229) (lf 10200924184) (lf 103914386137229) (lf 103914386137229)) (node (lf 13893165199) (lf 138555109113976) (lf 13893165199) (lf 13893165199)) (node (lf 8121147507) (lf 11946229810) (lf 8121147507) (lf 8121147507)) (lf 3228009))) (node (node (node (lf 1089541) (lf 1135014318682636312) (lf 1089541) (lf 1089541)) (node (lf 63225610018867) (lf 109955995140142) (lf 63225610018867) (lf 63225610018867)) (node (lf 67626206978123) (lf 14496292952) (lf 67626206978123) (lf 67626206978123)) (lf 1056891)) (node (node (lf 10035172900632860393480) (lf 117658683621440) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 68723839311901) (lf 1008923970718318644) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990885) (lf 1062968266563772504) (lf 1990885) (lf 1990885)) (lf 3457297)) (node (node (lf 10330573015638421454868) (lf 85764994203664) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 48933166948361) (lf 7896134315027861192776) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 9932423188) (lf 1957999) (lf 1957999)) (lf 3260743)) (node (node (lf 778263) (lf 113259898847256) (lf 778263) (lf 778263)) (node (lf 12470512451469747699730) (lf 122609103093823) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2039929) (lf 129755526299716) (lf 2039929) (lf 2039929)) (lf 3539315))) (node (node (node (lf 2617434119) (lf 1116999920441557020) (lf 2617434119) (lf 2617434119)) (node (lf 64325524299797) (lf 14362001454) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725987057755) (lf 122609640030246) (lf 68725987057755) (lf 68725987057755)) (lf 2056431)) (node (node (lf 12013707411) (lf 963883583041880142) (lf 12013707411) (lf 12013707411)) (node (lf 11806492703664705601568) (lf 138550679928886) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443613413) (lf 990873288056143880) (lf 16443613413) (lf 16443613413)) (lf 3440927)) (node (node (lf 6107127827) (lf 138546787024912) (lf 6107127827) (lf 6107127827)) (node (lf 14698537163) (lf 9298167929425630068808) (lf 14698537163) (lf 14698537163)) (node (lf 7986896979) (lf 7231970434992514236436) (lf 7986896979) (lf 7986896979)) (lf 3277139)) (node (node (lf 8191210140627507527822) (lf 10469359644) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 65426915254343) (lf 122610311200776) (lf 65426915254343) (lf 65426915254343)) (node (lf 17249018101) (lf 14496366680) (lf 17249018101) (lf 17249018101)) (lf 3539325))) (node (node (node (lf 2885902347) (lf 426019) (lf 2885902347) (lf 2885902347)) (node (lf 2039991) (lf 100063074762804) (lf 2039991) (lf 2039991)) (node (lf 139103322218653) (lf 891820484734795844) (lf 139103322218653) (lf 139103322218653)) (lf 8657969249)) (node (node (lf 10182836931262867980292) (lf 1335408) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1459221259480481796) (lf 138550948364346) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66527500738633) (lf 972880879511109640) (lf 66527500738633) (lf 66527500738633)) (lf 3522863)) (node (node (lf 51129237020685) (lf 14630469648) (lf 51129237020685) (lf 51129237020685)) (node (lf 1810573) (lf 1135020364117442638) (lf 1810573) (lf 1810573)) (node (lf 66528306159669) (lf 16375513126) (lf 66528306159669) (lf 66528306159669)) (lf 3318163)) (node (node (lf 319523) (lf 10469507100) (lf 319523) (lf 319523)) (node (lf 9076798001593970114710) (lf 882786897200971796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 7969876248729490063420) (lf 16980599003) (lf 16980599003)) (lf 89620398407696)))) (node (node (node (node (lf 1106053) (lf 89620398735384) (lf 1106053) (lf 1106053)) (node (lf 15906349227) (lf 9298167905236374257692) (lf 15906349227) (lf 15906349227)) (node (lf 136904298930377) (lf 14966882372) (lf 136904298930377) (lf 136904298930377)) (node (lf 141304224719069) (lf 1062968266563846232) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537246853) (lf 13087752250) (lf 10537246853) (lf 10537246853)) (node (lf 9224227824150620029082) (lf 109958679560244) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17248821465) (lf 990902975072010314) (lf 17248821465) (lf 17248821465)) (lf 3227913)) (node (node (lf 14429659287) (lf 1135030264486920288) (lf 14429659287) (lf 14429659287)) (node (lf 7896134315035445444742) (lf 16643981376) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941613) (lf 118756651761676) (lf 1941613) (lf 1941613)) (lf 3506497)) (node (node (lf 8117288054694580748428) (lf 10200973336) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 131405532684431) (lf 1117010363386036310) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986896951) (lf 108864268189756) (lf 7986896951) (lf 7986896951)) (lf 3244397))) (node (node (node (lf 1409392645) (lf 89620667170844) (lf 1409392645) (lf 1409392645)) (node (lf 92487031301390908245950482) (lf 123151745286190) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 104576584825608357357895706) (lf 14967079004) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1007727)) (node (node (lf 1224996691971768328) (lf 136350381572160) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 139100906021021) (lf 1135030259721961524) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892515) (lf 1062972122370768988) (lf 1892515) (lf 1892515)) (lf 3277077)) (node (node (lf 10268893333) (lf 10469212176) (lf 10268893333) (lf 10268893333)) (node (lf 119310502125765) (lf 117661166649416) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449731119) (lf 107762072190996) (lf 7449731119) (lf 7449731119)) (lf 3195211)) (node (node (lf 1319063) (lf 123155503644696) (lf 1319063) (lf 1319063)) (node (lf 120410953375891) (lf 122604941836296) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528306077785) (lf 13288407110) (lf 66528306077785) (lf 66528306077785)) (lf 3252619))) (node (node (node (lf 108861718642823) (lf 1335342) (lf 108861718642823) (lf 108861718642823)) (node (lf 1387172460461703188) (lf 16643981358) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1567320846489067610) (lf 990885382885965866) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 2023647)) (node (node (lf 12013756563) (lf 113260637323342) (lf 12013756563) (lf 12013756563)) (node (lf 581699) (lf 12482773050) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 11945787400) (lf 1892455) (lf 1892455)) (lf 3162407)) (node (node (lf 12550643867) (lf 524304) (lf 12550643867) (lf 12550643867)) (node (lf 129207314800843) (lf 117661569302606) (lf 129207314800843) (lf 129207314800843)) (node (lf 111830139851395719213236274) (lf 8707745989688981749780) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3490135)) (node (node (lf 6509830173) (lf 10469408796) (lf 6509830173) (lf 6509830173)) (node (lf 103367511432038939215151126) (lf 9396019212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 134155183489116) (lf 2056315) (lf 2056315)) (lf 3473791))) (node (node (node (lf 11476770955) (lf 119857706909748) (lf 11476770955) (lf 11476770955)) (node (lf 1531963) (lf 963872580610506804) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 972885278027612228) (lf 794719) (lf 794719)) (lf 17249050849)) (node (node (lf 702645114753925252) (lf 16644595832) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1026930679425286276) (lf 13422362688) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196222757368004680) (lf 972892974139195400) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3424565)) (node (node (lf 85837127663781805736280084) (lf 16912449552) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1062970471896088716) (lf 14362214486) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 68727329300533) (lf 108863060230186) (lf 68727329300533) (lf 68727329300533)) (lf 3473761)) (node (node (lf 1466531) (lf 1134992876326354972) (lf 1466531) (lf 1466531)) (node (lf 53332287348761) (lf 1004421474092253204) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846250203) (lf 891816087292264508) (lf 16846250203) (lf 16846250203)) (lf 13086654480)))) (node (node (node (node (lf 1597573) (lf 13087473688) (lf 1597573) (lf 1597573)) (node (lf 15906349197) (lf 4295393326) (lf 15906349197) (lf 15906349197)) (node (lf 1117015867454570696) (lf 13557555274) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 139104664527037)) (node (node (lf 3154255887) (lf 109955995140131) (lf 3154255887) (lf 3154255887)) (node (lf 35738222026805) (lf 113257214492724) (lf 35738222026805) (lf 35738222026805)) (node (lf 876645) (lf 1004421478253002834) (lf 876645) (lf 876645)) (lf 3178765)) (node (node (lf 14429642887) (lf 1135043456478969976) (lf 14429642887) (lf 14429642887)) (node (lf 1646665) (lf 1008926169741606976) (lf 1646665) (lf 1646665)) (node (lf 1639378441399517284) (lf 134149814779916) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3195205)) (node (node (lf 8117414157133615890572) (lf 102264782405656) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15101190345) (lf 9298276025712291807322) (lf 15101190345) (lf 15101190345)) (node (lf 16712130775) (lf 120958896275516) (lf 16712130775) (lf 16712130775)) (lf 3285391))) (node (node (node (lf 13221601413) (lf 10469269532) (lf 13221601413) (lf 13221601413)) (node (lf 837769598262853778) (lf 963880277192015918) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 120410684874907) (lf 15839256684) (lf 120410684874907) (lf 120410684874907)) (lf 909407)) (node (node (lf 3422724115) (lf 13422362691) (lf 3422724115) (lf 3422724115)) (node (lf 516155) (lf 963870381587300406) (lf 516155) (lf 516155)) (node (lf 8929278100447367282850) (lf 846753699786227720) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473689)) (node (node (lf 14563877013) (lf 376848) (lf 14563877013) (lf 14563877013)) (node (lf 1663051) (lf 136352864600136) (lf 1663051) (lf 1663051)) (node (lf 62129856946281) (lf 118757188632596) (lf 62129856946281) (lf 62129856946281)) (lf 3342667)) (node (node (lf 1269911) (lf 8265105198911463276568) (lf 1269911) (lf 1269911)) (node (lf 981902380672499858) (lf 1826824) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872528070710259515480) (lf 13556842570) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 3506553))) (node (node (node (lf 40133852274697) (lf 123158389325870) (lf 40133852274697) (lf 40133852274697)) (node (lf 65424633258023) (lf 123152819290158) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101305051) (lf 1004421476105519154) (lf 15101305051) (lf 15101305051)) (lf 2105473)) (node (node (lf 1220629) (lf 14630469667) (lf 1220629) (lf 1220629)) (node (lf 1630403) (lf 1116994970222854202) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 14093533192) (lf 7986798631) (lf 7986798631)) (lf 3326247)) (node (node (lf 12550627467) (lf 13422362640) (lf 12550627467) (lf 12550627467)) (node (lf 1941707) (lf 136353267253326) (lf 1941707) (lf 1941707)) (node (lf 16443662515) (lf 11945787430) (lf 16443662515) (lf 16443662515)) (lf 3359067)) (node (node (lf 4362346513) (lf 100066027552796) (lf 4362346513) (lf 4362346513)) (node (lf 119311441649815) (lf 1004421473555382284) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615675) (lf 1098981670956531750) (lf 8389615675) (lf 8389615675)) (lf 100066497421366))) (node (node (node (lf 11476885643) (lf 100066497396790) (lf 11476885643) (lf 11476885643)) (node (lf 94905178124558541550665770) (lf 109955995140148) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843423) (lf 1099000917779185732) (lf 1843423) (lf 1843423)) (lf 3187075)) (node (node (lf 85772108734596) (lf 117658683834454) (lf 85772108734596) (lf 85772108734596)) (node (lf 98531217821735768226848834) (lf 1117002666804314176) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449960523) (lf 129749620686856) (lf 7449960523) (lf 7449960523)) (lf 3506487)) (node (node (lf 121506572230805) (lf 1135024762163740688) (lf 121506572230805) (lf 121506572230805)) (node (lf 12322920488879339946054) (lf 14630649946) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104933028083) (lf 11409358890) (lf 139104933028083) (lf 139104933028083)) (lf 3162467)) (node (node (lf 1400875) (lf 9298059818845317169180) (lf 1400875) (lf 1400875)) (node (lf 66526963769417) (lf 1564710) (lf 66526963769417) (lf 66526963769417)) (node (lf 2072701) (lf 1098981670956892220) (lf 2072701) (lf 2072701)) (lf 113260637044752)))) (node (node (node (node (lf 1204363) (lf 89620399128600) (lf 1204363) (lf 1204363)) (node (lf 11142328850567594819598) (lf 123151745187886) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1117015867454455960) (lf 14093639762) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 9445872513900345000124)) (node (node (lf 13892706439) (lf 524323) (lf 13892706439) (lf 13892706439)) (node (lf 68723570860085) (lf 15033172020) (lf 68723570860085) (lf 68723570860085)) (node (lf 942115) (lf 1099000918718709842) (lf 942115) (lf 942115)) (lf 3293453)) (node (node (lf 18143619751945) (lf 10200743952) (lf 18143619751945) (lf 18143619751945)) (node (lf 57730333745223) (lf 136347495825472) (lf 57730333745223) (lf 57730333745223)) (node (lf 16980484325) (lf 846753702739410956) (lf 16980484325) (lf 16980484325)) (lf 3342661)) (node (node (lf 221207) (lf 109961363914776) (lf 221207) (lf 221207)) (node (lf 63227757748243) (lf 1135043453861691504) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577781975) (lf 108864805060676) (lf 16577781975) (lf 16577781975)) (lf 3457393))) (node (node (node (lf 1006706695) (lf 981874339434151964) (lf 1006706695) (lf 1006706695)) (node (lf 8929061901273685835922) (lf 13825065006) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675162) (lf 16375513183) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105583)) (node (node (lf 5570256915) (lf 109962102440008) (lf 5570256915) (lf 5570256915)) (node (lf 1564855) (lf 119858981978166) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 9932275720) (lf 7047258181) (lf 7047258181)) (lf 3490077)) (node (node (lf 1946378259) (lf 109955995041808) (lf 1946378259) (lf 1946378259)) (node (lf 12175256455500754599946) (lf 9150548940839411433544) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1990771) (lf 134150351650836) (lf 1990771) (lf 1990771)) (lf 3457359)) (node (node (lf 1237135) (lf 1008889886931681304) (lf 1237135) (lf 1237135)) (node (lf 1761367) (lf 122609103093768) (lf 1761367) (lf 1761367)) (node (lf 136905775554777) (lf 14093713490) (lf 136905775554777) (lf 136905775554777)) (lf 3391869))) (node (node (node (lf 1138699) (lf 109955995041827) (lf 1138699) (lf 1138699)) (node (lf 12282388631) (lf 837769590141796404) (lf 12282388631) (lf 12282388631)) (node (lf 14832853149) (lf 1004418178241675324) (lf 14832853149) (lf 14832853149)) (lf 8658067521)) (node (node (lf 29138736029701) (lf 15033720928) (lf 29138736029701) (lf 29138736029701)) (node (lf 1459221259681833026) (lf 113262180548666) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 135255904018630) (lf 15838576648) (lf 135255904018630) (lf 135255904018630)) (lf 3309867)) (node (node (lf 1286173) (lf 1117002666804314128) (lf 1286173) (lf 1286173)) (node (lf 1810629) (lf 8265123242996786741326) (lf 1810629) (lf 1810629)) (node (lf 16846315699) (lf 14496235558) (lf 16846315699) (lf 16846315699)) (lf 3244381)) (node (node (lf 15100813469) (lf 8264979100320919928860) (lf 15100813469) (lf 15100813469)) (node (lf 9076798002144061571270) (lf 9932890132) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255266875) (lf 118754235842598) (lf 8255266875) (lf 8255266875)) (lf 119859854393379))) (node (node (node (lf 1155085) (lf 981884785264377910) (lf 1155085) (lf 1155085)) (node (lf 103916399648923) (lf 123151745286196) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843297) (lf 1004421477447696454) (lf 1843297) (lf 1843297)) (lf 3260675)) (node (node (lf 3691192343) (lf 1008926176385433690) (lf 3691192343) (lf 3691192343)) (node (lf 98531217821735768159698950) (lf 981897974504865856) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846266603) (lf 7305577262904345001996) (lf 16846266603) (lf 16846266603)) (lf 3440955)) (node (node (lf 103914654638229) (lf 1135043453861691408) (lf 103914654638229) (lf 103914654638229)) (node (lf 13893198023) (lf 136354475212896) (lf 13893198023) (lf 13893198023)) (node (lf 136355885498596) (lf 108863597101106) (lf 136355885498596) (lf 136355885498596)) (lf 3309923)) (node (node (lf 10994736881380117200906) (lf 119857237147676) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12691792317210438467608) (lf 14966669354) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 68727329235005) (lf 8117540278809540624454) (lf 68727329235005) (lf 68727329235005)) (lf 119857706909712))))))
set_option maxRecDepth 524288 in
private def p25030 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12823bdc77b09411de63bc84a08eef1ddc25046cd8f021282365c77f094106ae36581aa8d931b240d546c78d9a06aa361c6c703551a1e36181aa801b1a1c00646838d06003233fc67f001919f633e800c8cf319e400646758cea003277ac37f06a109e615b827884f70adc13d442d88e210b21e7c473079d0f4623983d086f311d41bc437788ea0dda1bec47506f90cfe168833e86870b441a1433d85a20cf21d4c2d30751120e2378482890311bc2404ee183b63b82660c2bd198103de23c80f69d5b11ec7564ec9857a3b22768c2db1da13bce0ec8e9c9ceb19ac73a4ea389f63a8a74ac5611d2939861668e609cbf07bc72f4e73856e39ca736c2cf1cd938962308e24872311f41c8443b88f210ea1a8c2d906a1160e0f7858284c70afc13143b585b60ed2149c2bd05250a3615e828c85170af4145423783de08da11dc1ef04750ef616d83bc876f0b6c1db431385ae0c4a1f3c47b07cd0f9623d83e487c711ec1f1423f83de08fa11cc1ef047108f60f7823c840b07b4102431585ae0c52188c2d706210c3616b830c861f0b5c18743bb85b60eea1efc47b07bd0f8623d83e0892711dc249444388f2110a21fc479087d10f623c843c888311e42204edf88163b7a766c2db1d99396e23d8e5a9cdf07bc7374ef1831603c2777c1271ddb1db435ac7b50d691b1636281aa9dd700cc172474f8ee61d3a37ac7b50de93ba60a7818c9dcf15cc172871d0f593b9605b80e49dc71ac43d642e5859a0b92770c46f0cd6120a1dcc2db07713b7e0878ed49dbb073414c814102dd3b6e0e7877502de1b0638986c0998317a4146448788de121a65ec47b08ee105a659c76d0f671ed43d94169998232f40b4816b196532f66638165197933066608cb702ce33a2374c6e90e293b6631e86450c350396166803301ca1d3417243b98ac20ee276bc14d0116063276ac47b0b3e0c141f243b981a60ee2769c477082207843378492851f0af414746e18e0a1b82768c0c907753b3e23d847708353b3623c847b076908be0f5822e9d970b6c06483b89d9317a41474ec785b60ee2762c4d1008a3946277805b0f131e24349c7670d251b8e72886e29d87025c10f454989ae152412b84a103ea1a243c04291857a0a42760c2bd0bd20a4275fc14f03253af632c856b0c053aee25f84ee9d6f07a403181fe9bf70cd41c283149bf33adc6fd83231bf13ae671083349d6f0ca418e8e009d6b0ff459d4eb387ea0fbc1f98b449d630ca425f82e49d5f0e041a84ead821e0f8a755c2bd0aa6155c1494e3f85a213ec71f8ea29d5300c41734ea7835a06dc09d4ea5857a154c2ab828c9d4707a403481fe85cf130c1734677898613d416681e900c600c433b471d8ece1c72358c7670d613a8630c857c8e9b1c7c359c7050d651b7625584ad0be91a9e23987390e7e1f2c3d086a30e9a02ac0cc83d082070764333846f0a560aec04b826f0ed21dbc3e587a10d861b8c3e486a70f3e3a7c10f80ab015a14ec29e81f709a6010c031802909ea12ec0ff86df0dba1d9c3d786830ef61b4c00684a103ea040c2c781ab0c7204f42e782909d3f14ac15d809704391e6e29d87bf0f821e6a162c65f05893a76237866709093a6e16b847d08f60c5274cc12101c91ba63dd86e89d2f369c2608da89d2b034c1de425b8572096a749c68d0e2d39d615a8e7485c700b41714e9187de26d2747c7071d1b1f2c37146bb8f821aea745c53d1ca21ce2744c5e50bc612da743c5050a693a160d080aa9d07179c23086209d03050c2174e7f8a5614f273ec4611cf70ac43114e7988de076c73a84851cef1c3c3b8c7730ee139d60ed82c89ce717840a482789ce311e415e85f30ca939be2b080d30475065e2a884b70b2a15fa0cac195035a065a733c4a11cce145a736c4d900920bf2346c7bd0d1939ae2fd85169cd31c8438a4e678f161eec3bb4e65859a0b9a731c2e30a2e1c643c7c7af0f1d15d62fe85748db3398c36c467783fe1b6433b871505cd1cb63968e638f761c5216fc2cd05bd3986262803305cd397e2af85f30479397605c80e69cb7168c08c83e28d5f1e5c3574e598112395e39687bb0d2d39562dd85198d721dcc3db40f78bce10fa078c0f7002603c228ac519092e1452725c4f30a2d387e06280c3038d0f761ee85a48d9f13bc312ce4b0d9d188e311863b0c491b5e0f78e1e8d131a2436b47298ece1ca271cce390db1394e31c853d0f9239463e587989c9f1eec39647218cee1c82726c7211c971eec3c14e4989ea13cc6b84e478f761b62722c01f01e9390e375872e9c8313d47204747821e071a340c6810e8d1e16277867b8cf61e12391c4ef093615c2375c67b0e450bbe16a82ee8da31b443de86ea9c831e2c28b4e3f86821a1436f4e3d8a2e38ee3968e398f761e2a71bc7bd0da11cd606380f48d0b1a1439a4e358da21ef436d4e338f761b3a718c7af0db938be26984ee9c5b032407a4e2b8ede38a63d086a6822b044c08b80248223045408880249c4f042c08480249c4b179c0a8843e9c47025c05642c7856a0b1a2c1c0c7047515f62c184a70af925964b6896907da2592710c31307260c5270fc0c70aae08ea70ec1af036e064a70dc1b10372064a70cc6430c76053c1474e178c8218ec0ad843e9c2b00d407a42e1859a0b82709ce131c2a00a467d4e15997e384e015802f1969) (q (ReplayFast.packedGroup 6 0xb827fbc1d5024e1ad43b684869feb056c2f9843e9fe719c47ef4f079e0e0b227f8c1411fdf175c13c4fed855a3b027f5c4630cde149415686209fd316841314fe78cba111c2424fdf83be124a7bfc7430e2239d275ac1d91efd3ace0ec8486879f04042c483ce8f031bd437f46fd8dfa1e025c6c5290a7527062258b80936f0fd45b649a3971a27044d183f1136d2e367598eb5171926ee7ef89b2934b26941fc89ba9fcb14a43be4f3d82320f9a73cc1d51e792cfe2ea8e78934b269459f83fb134126961f683ef134926ee1fb83eb13753f8e2c485b6819b034406681c69fc30fe459b4fdf87ee267a7eec44b06853f6e0e98fd9854a0b127ebc2bd029e071a7eac14f05213f4e20882ee9fa305441a584409ef3015c7bc4f77820e3dda7e7c77d0e0e0b1a7e6c03901e53f2e13d8fc98dfa1c227c6cf8d05c93dce1578f729e0b076c7824f218bc23c827e3c14f1d913f162ab8f709f87155c2bf4fc188ce3efe0ef8ebe9f7b075c74f86691d1a1c1c1644f758efa3dd2742c1cb0d521afc7424e2b9c5602aa37bc1070b2206ac37b825a9f771a041d44e178c76385a364c6c901551a960e580dd00ae1a940964fb39f66055411b4fb9808607d27d9ce6f1f6608e27dbc0dd039205ba7dac1cf1ea53e7e7cf816e9f67157c21f4fb18e7e1dba7d7c09305563afa7d6c2231ce53eae11182789f53031c11b4fa782320f927d2c10f07c939ae73586029487026404b8a429cf3197473c4fa385b60b6421e4f778b22096a1a6c34d02b21102053ce2902c2029a7a2c5290d461aa439c87a31eed1cf67a2873c9f431b1c3a14f9f8d7e1c027cec6b50d853e6e09b80f09f33010c2698e3e9f2f043c3e84f5f8cf61de27a8c37d06f613447af83429c2f056c7a88e169f2b051413c4f938d421c7a7c8c1ff00861a0c36f413f81b604fa7c7c7310cf93e362778f8b8cf61c5a7c4c64b0c413e1e35a870b05913c5e2f38f169f0b054422d81929f071294258857e8ed71d643b54171858e05c47c0c6bf0e1d3dfe04c80aa9efb1b8c29d4f7b829605340124f7981fe04aa7bbc37d063e14f2364ce290d911cee3ac873a9eeb1e6429d46a58d4a02b27b9c14f1d813dc6265857e9edf18f432286209edb145c3cac6a10f293dae10282189ed319bc2f486209ecf166c32a4f658a5e0dea2adc55b0ca93d8e297821c9ec31c3c3b884869ebf1a143654f5d806202227adc64507c53d662f384590c41388604b852b1c413d5e15382c49eab025c0554f53889a19742424f2d854e3cb27a8ce6f051d3d3e26582ee8e8f11ec3a34f4d8cbe181616386051e971eac3844f4981d603a40124f478e821dfa7a2c74b07a13d0e02b80ac8d330224277867b0d313d060a88f169e7f076c7804ee79dce14ea79ec4871dda04aa79dc52b1e453ce633d878c9e4719a479146a58d6a1a9279bce2b090d3cd674686a29e6707842494f31858e1ae40954f2f81360df2796c1cd089a3c02795c5f3088504fe09f816e9dff14a477f4f2981320df4191853c9e4f025c792c2c71e0e02aa791cf0b1dee14ea360c6c10f8d1af60b886bd01553c860a4842e9e3f06c40df813a9cf339e42424e859d0a05c278ec15108813c6e294837a9e33050c22585d5085d3c5e1a384409e2b3a3410e4f138f4614f2788c3471e1f056c2f984409e1b19341f24f0b839a3c2633482c69e0f1aa43874f058cd60b1a781c7710dc93c0633582c71cee121277fc09906f53bf671480ac9df71e7c29e4ef98a520bcc1be4ef78e221e92773cec3090d1ae635c870e9d8b1214761c7710f453ac639c86a29d5f14bc10f46bd9c521af274cc6810e353a062ea842c9cf31814735c7ab0ed51b867798e2b01591b3637086cc9cc71df43b44e3f8d061b2a711c1ab0efd3886055853b0d561e923e9c4c51dcd1f4618083e48f9f026405647cd81a6158411e47cb801e006c07a4103857a040a3e4c2d91d5d1f061668e628e4712f4391454983ce15223dfc3231d891ef60158e988f77130473547b5856a39e23d7c02d1d611e860348e3e8ee70aec76142c5856a0b12173c2cd05cd0b8e16682e28ecf11c474042c9856a0b2210ec2bb043907fe0f481fe868b0b441a2475b83ae388a242c46f09090bde16782f685fb0b3c17e425d857209720fac1e703e907ce0f381f2843f0aec10f434185a20d0213bc2b704ed08c60f5823085870ad416142c1856a0b02389c2d71c410e9e16983a685f30b3c17c42fb859e0bea17fc2cf05fd0e8e16983a287570b4c1d543a585a60e92217c471085d0dee23a837a8d8f1c4c36347118e261c42381c7130e051be638986f88dcf1c4c37346ab8e261aaa0d5c77303551afe3b986be8e831dcc3a047058ee61d6a354c7730d511ae63b986b8801b1c1400646a18e0a1a8234ac7050d291a0e3b386828ec71d9c3b147558ece1d5234fc7670d3d1e7e3d0879e8e7f1e8439f46ef8f6a1bba3a5c7b50e951eae3e087be8eb31f043ac46fd8f821bf23bec7cb0ef91a1e3e586868eaf1f2c3ab47498f961d2239cc7cb0e711bee3e586fa8de71f2c37947978f2e1eaa3b0c7970ec11d4e3cb87528ebf1ebc3af47318f5e1cc234dc7af0d351d463de87508eef1eec3bb46758f7619d23a2c7bb0e8918e63e786388f4f1f4c31c47818f9a18e23bfc7d10c711df63e486388a9f1e9c2a744a18efa) (ReplayFast.packedGroup 6 0x18e417e43cb8e620f2a31cc68f0f0e2fbc1fa84ee87971a6c7ee43c580ca11dc23d846d08f211f42118b7516a2235c5b5896716ee076404c85290cce0f2c5d28c8718fe0df427983c507861d0c39f90730d8e18e439980bf0a963eea1e5c2d108da0f041e58bab1952121c25d84f30ed21ce43be854b1ea10e8603282d11d9a11ec6518c99195e2f1c64184bb09e600a402284d107820bf439587250e521cc41a188d10d960e8400650f188ee11e45ba844d0a4a2dea877c423209543b62ab90eb818e08f27c9d0231f260b9a874d0ad00b1439e02484d905f519fe340867ea1cb11dc23d83330831438e65985ba936f0fec4db4eef820207541f7865d1dde120a870c72d05cd396672c8342a1bf1c7c3508088a1bb17ec5bd50db8b9243661998cbca1af132c837c03920dd435619682eea1a701fc0da81bd08f2035c0b3818f21a3108c4ff50cf88d6057c04450cd87da2de2865c4b10779432623b8479140e2dec2248b80a18f1e4c38e8ea8a18b11e423e807b80f614341a843cd8aae08f21bac61908d50dce1e683cb06ea0dcc71150c38f2e15c2860cf4b0c0142fe23d8479214142f606380f2a177149431050b988ee11e44d689af0892260a85bc9af088e26d285ac5570b013d8e04d8f62a167111c5b550b188f62dca3a6c74d01c51d463a88716a15f02e42a18e3ea15b1a6c34750ab85621882854c6690a52075c853cc4905913bee3338ef31d873b0c29e4ca58d3619f237ec5e10dfa3eb262bc6690585312677d870c97df11dc23e805b062e0e6a344cf4b0c05139e23b847b09ce0fc41fb8b6c89cf0c5c23d847908fa32945e184e309ce0ca41918c7118fe0c3c1868c49007a006400d84ab095a079c1a883bd191a325c1af836106c60b446518ca917ae108c279802900ca0d0c39b86850d120034365907f017203042a1825317de315c36b8caaa14b03241de50a388f611e41db4ecd8aaa3b321dbc0c9076d428616d8e94a13f19bc2338fdea13b281c84dc44713fd42662f9815b0521181632f85d50c0925d67c584ec92e325c44ba507380ca41ca84bcccf048a32fa84ac26f2041424e24e83a89cbb091c0b28e5ca123179c21d508f823a106a846c065010d422e09c8131038d422620f85970831421e269804303e5421672d823aa10701942798340a1031344191804505f5380e1918e02a0ff134c7dc507d89a20c8c2774f3d8b463cf271ec06509e638f41a04fc1855e3f0283dc66b090941e633282c7042e16da83bcf570d0e1c1a828c5c91d4105c60e68170a09703042a683a88c2b1854730c4c70b0129d6090805a94bf17242bf4a158b9215f210bc7110f71039e10b8c01179a29d47308bdd180a090405b8c0b059a2fdc15e82bf01ce2fec1388a1514be07c482b8c3117660ca43d780e50e2e047433d826d0b4e13ba073cc05048202dc0734e61842e2f3453a8c0518020afc730904b04460a5c55a504b980a192c15e8643159e0a8c15289dd15ce062410a86209cc32f3410b8a75180a300415e820917f609c453647918f2e1e42541c6650b6e1ee438882c88a07199416440e78a06412c61b84f10986039a53ac21117991eb625290508d671a2438f4217a0ee085c5e640e780660af4732871f0e321acc3c780e70a2e0a9c358c2a1159d15d633a86ac842f40b460582bd057e08dc7d482390162007c5ee853f0962155c1028c3d17f615d410b8c3709ea39841668bf703ce1b2c2698c308aeb30f460e8c0b17ba30143588575042a30da358c64b0c86085430e457580660af412385fd0aea29d454187ad05321ac283bd077098a302a83bc2bd057e409c61e4e618e3a398283ac2bd057e409a2bac5430ae9412e15e904a8a070af4281904a8f7713d43dd507388460d0a838c32320a53f763c78e4b09e63f72837c33305dd41b6044906b8f2a392a834c00f05dd419e36f90658d3e408a831c5551d8d41862aa84b6a0bf12c4102505d816e02e4600902d1839416e01682e51d26016282cc7290d951b3627d86cd1d45415e61884bf1815415637a86c28a33146409346e3a01e1b8c3b95053808a016a828c4b10af5407608e901ca09f003c00d80f2a09b185c2c0504b80de0812824c063010d411e286807b040941163a7877e9ebf3d7c277504389ea1dda358c6b101cd40be27d83409dc700ac5ee47bd816e09148178ee30f7940be25e8245205d41061d3903f8d021c9a4b8c3f507f625c24bac975124a0fbc4bd503d897a16bc3df503b88ea026c0d550398dd619e2817c545205d3f760328fdd011140de7c0816ea06b0f045b842f789a20bda819c06909f60d0a818c065011140be2d78572a05b0af415f902b81a6158411f50298912107a813c5570471409614c8a74a047018c044502189ea3ada80fc5c904d9275619382e49397062470a49c99396272414d89d4a03b169c136501b8646134480cc04505f9405e1e98ecaa02b153406083a6a027032407950118aaa3b42807c52b0a750f3e1fa83cea01b0adc2eb877ca017402c53b829b14d1402e14f82a51595402614d81070b22088c12d82c50de61c1a803c6691e4b075c79250058e221e9a801c4ad062240061d883e68ab7157c2ad4fff83c2043c2498ffd8c7a0f927fdc58907e216ca7b2c09b1ec93d4e087813a9cd7111c2ea865d039e3d4c1548e6a9ff3010c016805b1d26))) (q (ReplayFast.packedGroup 6 0x387c07a4fa78b463e9a825c58b04b53ec62428fb106f941260a8843ea06b17ac81a5045809a0c3a821c1b7035e063a81ac151075a117c21f50038036044c8014fdd8a0a0d427ddc45f07753e8626d83109f17012c0e34f3781320de2794cd370482360a775c2c11d1e1dca75dc0f3031d07ce26981f29d2b06f40dd8e2b8ab608f2657c1d3024d246e0e681d703a6246a643c3ed190d32ae4f38a7b01ba2662654c29705322742651c2230499327e29480990e1e1c3435487410f3e3ca405645318a6212da64ec0971c563bca3dac66b0f69326604c852906f9325631f86470c35324633685cc991714a477d4c89839e05ba643c6631fc508be2a2822e990709146014c7f86363baa63ec44912cd31ee59783ef166531de2ab857a98db42745004c6b980609046044c5f8846424c8394c59894e004c1774c558c3a11aa625d069061d311e196839a988b11ec23e832f06192fbe719868a979700d40794bc7898e41325d6c03f06d22f425d4c5c902091cae34a872a974f00dc1774ba591a20b7a5d1c1e90976410a46bc1270d720b1a01fc03f06ae2f8461d803f218a30d45ff8355185e235c1a98c0e91af13d403184bb059a00c439f8c412146308475486770e2a1c7c38c826f0e8a1a843c790ed0112145c601844b209523467c58eba8f5f17ec2b8473f859a431c3dd472d80521efa31cc15f01e9177600f80ec8b531c7c35090488a5b112c27cc44d16e913de06380ec877b437c732403f807e306c1af8c0f077a2eda212c32905c50ef661a803f077a30ec2798065084a12ec23b847906520b8c3e0871f0bee1a84867449d82be11aa212c03106be303a1e2c18b08ee11e41ba43bd86ca00fa1d0c4d317f1058e0ed866b059239dc77040bfa1be0b9201fc03f17c102ee31c8b7f0892281201fc3a1185e00fc05d83c50c82193c2e686490c8211dc23c8b7916fe111c5c383610c3502ee61783a1007e02ec85183c508ee11ec23c80bf0e7e32aa05fcc350c92190423c85af192e108c1b0861b21ba32a205dcc35192a02fc05d85af191a041609b8ece817f190432783c50b9902ee61a80bb078a323205dd0a3191602ec59b832b177d02ee23d832d206a31ea01fcc2f0742303c05d8c1b186a12fc16690a308da01940828ba9193e02fc19487af007e1c5438f87171c66393c350867b0686058c62384d3008641fc0f98ff909de13b42c5852b01fe16b41e54105806241cc3968e64817f428c5e040bb87420ef46078c352146126405d8c8b193e13dc27c8bc1006212fc73287170cf61c7c34a87150e42428c5d4847708da11f4194839b066231f402282fd09de016c2d485ad208a0f3a01fc329097e00fc46840bb893a30bc1d083bd181e00c461a84bf08da399438a871f0e421d143508105174e32545df8329084a0ea40048007017602fc2ee852d02c61d3c468c0a320b51d3e7d0837a82c700c40b180a50109177623c847d21021d3c594442586522e9c01884bf1cca1c5c33d87151c66126423685dd084a3114021907f03e63fe4277905b09da162c29580ff0b5a028c0528e228e9f0cc463d41058742041462043a39e6e02b2082cc2f181e30d42118479020a2edc1948b30820b30bc1de8c0f006230d425f8e650e2a1d1438b867b09320c5c27783e9186a16b42d4849d174204145db400b88460b4483987330d0a1a04365800b0751041627b846d09f21dfc3a78771062e108c032847708f211f41d183a9000e041405f83d111a2121c1b98b5e91a3058c05290e9010919fe16890ef018219fa1decc2f074230d4320864f0b9a0ef46358c7718e216bc31c8423214631b231cc47916f10f2e21484271c450ef632783a10c8217346178c3507960ef42d78c28893711dc23e839a877b126c1de43cb986a0f2c2698c4a879730d46558325006212fc73287151c9e32541e587170cf61c7c34a8721059a193c32085cd08f611e41de85b10b56234431c84ad11ae0b6c74a8c5903d61ddc62582f108ee11e473690e707da0ce419a8b4091af2eb47198c3508da312c64481e70eee13ec27b84f90f4e1b9c74d803d179613b402c8e9f03e52346655847708f611e439fcc9f08462dd41f68b6a893700c425f847708f2126c2698c4b1cca2de45bf871b088e430a1dec3bd192a428c23c8c9f08462de231cc47b08f242921e5c47b08f2127429f9073214a327a1dec031097e1924320847708f2399438a871b0f2e0ef45bc8b7f088e11242b88b87140a14fc2a285430c3e0abc8758c54877b12fc23d847905b63a5406483bd0a7e15c42fd85ff097e0b3460d8c3b180630240f5877709f6083e1078bfe878b04dc87243a1986a2f841d08c2f00fe0dbc60d80651d9a0f142118c6d097e00c4732871f0d4202240af816b0896317c30b90c8878b306c0328ecd079631b425f80311cca1c7c35083c501110f2e607847d08f22d4423b8b7500fe0dbc263850f183601942b181b5037a11b425f80311cca1c5438f871b1c9e1d14350876120e643bc24e84f9075202ec05f83c513fe114c04281930bee197404c81d9052a18042c087c50aae2e8c0d543c580fe43c41b743a19d9a30d4324864108ee11ec23c84cb00720bbc18b836106660cb41d08c8b191a324463d83c116da2dac2238449216242ac4fe43a19d9a0e841e28c9d192e2f0463e84bb0052011426883cb0e4a) (q (ReplayFast.packedGroup 6 0x19a4798511187e22dba77bd11113613b163338ec50a7537c677b91848a6b136c1c2853499cf37c4673518d9e123bde77b8c86a05f01a4817457580c607a42ba4bef80862fba8c5c0491c7d357602180451ab9039605c80e49edb130c25f8dd08fa700b43e94561883e105c08783e6871712ec6e342e387163a1a02ec2e3005a0172069c56101a5021e27a80631eda021a8c4c4c31d2d34968838d24989319a46248f0aa2d319948b485b6a30f44542748ec2a2cb13a429e4d25933e459459b4c898286112464449bb937634944d751858cd20b227b0cf611ce9455669289bb13353b9e3338ee6a2a72c3c8a9899893672dc41f789b299673bdc78449b7936e45544d74c878cd214ea575c2d705aa0cd23d3c7a705360a9c4ef47a795d60a6450747038cc60fb46598c868df30adc2c582230f4e1be4381904ba096460e0cf8278a1df0bcc1f890ef1fc545fe1fe917e92ab2554154893ca1df43bc7975181809207d28bfc057025142ee15886470c7e11a485d515f87ea457a8bec1af09253b5676a84b693df0a7414f89ee95af0a9414f8ad68d830aa4360517b9d7a38342bf51798ad619640eb8fd9042f085c7f1517783a607244954f9788163e5a069c0d30775443622c861a928f012488649358cba3ec2494c935054a0a9c4944935926a0a8c4a351738616013a7f0c47322e5349608e89bb1fc20ff45994971823a25c2181c303009d348e69183231a4945d627a87c095970a7456551738b1215ac80687b11ff52e2e4f48ad305422c724e1c0c901dd26e64e18b8b137226fa5c5c3fb07ea2e2a4dcc3ed137145c669e82451b1145be2ab823a93a7274c5408ad5053a27aa8b6c2710f4145ae33186651631376e02280431bb545a62c4858b1591459e05b86749ddb11cc7764df19be20c941958ce29be337ac1938cea9bcf0aa45914ce79be2379c1948ce6a2cb0fd45975107a20e0fcc1fe8b70a20f441c4d951638a0e081288ec44916613e0626d830c9c1b128c7c04dffa23a26ca4d2cdab19b20c8c6e349a3934a268a678cdff1c1a0c8c6784abb820203fc55d49e3852e0a8c15289e2a2c3134c6ed515f820245128aecb07161e0fc45774dfb9bf6136c19a4f81894a14d20b6c1cd0546451c7c0816c93c30a8c1528a1293a727844e9829914e52786151829713c1284615182a5142101b6036806b038d456e007801101414566067827f046d444e025831087a31624179911307a1455e1118f76a2ab0fb44d54fe19fc22dfa89fc119227e098a755ceab0af5454e1fd8b0aa2a307b40f788a91d2622228a7c14303552ba62ea8ae88d83175422581430d81453685585b8a29703744eb51498e821c3a8a3c1cd05460b1a75ec4ad096214d2360c16f0d823af25c7c0ff0b161462361cb8f0d853e7e19883e69ddb162480645339fe20a840a08f9e8a6314cc29841259dda04928a2c1d301ba0a8c46b514387c60f7c08b8310a2830b6c16b83dea27f07bc16d8561096d44f61238dcaa27709146c151399b5e0c746d245bd8aaa15fa2dcc5bd0c5216e289bc151077544d60a8818ea267073c495513188ba110288dc3e522360f7a39ec09b020e1cf213bc5d704ed44863d987ab0ad6448239ec2f30b221cf2897c6f504b544b60a8845f08813c762308f1c994b329404445198a3216da895c58b0dfb11c437e5129803e006c05051278232098a892d11f22060c8c84b51239406037455046fd85721bf276dcedb0909447e69d911f1ba54486300862d0b6d447e1228d86a23b0374502473d8e7a0df2770c44d054e3b8288dc11307753aee00f814d1d7544660db82628d1b03fc82546798d1a19e288bc4410876055476351158cce121a889c1a506f9367e19483231b3d44461f78b6e9f3b3e74093510f85463b82886c4d905fd442e0ad815307754426323863f21ef0abc3104199819e43da096c35306be1102091c0dd024504a6096819902512e3e37a904a93872e644e183ef171d441e1f889aa9e63074c7985105848a34a2881cdb31a6209146bf50cf8cc6433a880c45d0c3540162c59004a1f743ec5c14e9382b60a4a02ece9300b939562c58e551ef1189631284eca12f425c67050ff881e104413650fd9502434c55650fb93620fec5be50f98ad62e1287bc27f047926ee7f089baa1eb19642b585b6a1e7162c07f8e22a1e317242664d57848a355a877c7410f6d43a62ea877ca1cb1b543948e6c863337e48728cd306323352872c321064e367a869c1db21a5438e2038fa49bf337e466c50df8056334a86ec2f307a13b867708e771e09434e3358f611e09433e1fb90e3090d431e2e4841ea1633a4c1714cb39966121a855c7b30f392fbe5f7805892eb25d4172422f816e08ba3e4c7b10b6d19fe0f5867e8d9b0b4436646f788e61bda282c5050f911f0626187c0a0d3166c8344eeb83ae3baa3d7c4c10f5d429622290d2967f111c59f46e38a561b8a7bcc1d11ef13c9e0eb8f269d2b033c74a4c9d83b2327263fc4bf18fd39760178e5ca13b00c4732503b857640ea4e0c44913813f861fd8fe09eab075c7aa4f0183b23c02800c59b20013ffe2038ffe9fe30a847f84feb8bd23faa7e8c45f1fa13d5e0e68f569f0b077c7c24f1788ba3c5a7a0c45f1e813aa61668ea89c4b11e47124425897e1092849c4c513a941a625a84b3022a009418383e4a09b) (ReplayFast.packedGroup 6 0x154c2aa90489dab0acc1a38e549da3056c2f9828e8fa3165c20487d09d5f132c1778015096d140616c84c70a013a660aa80249cab056c7954df788e211bc5ba45ef8bd617bc25b4b6388122d8a6f9c03905dd177600885dc9b3f11d42378b52800711d42388002973f2d9c0b387330ec21142280c501096d0d1623a847100d213ec1a24b3d867a2cf45b4433f8b2e1732001c7250e421cc438a833f00060b925b3c47508e22d9a5b4c47108de2da25c8c01b1d8d2da62fd844e867b11d423884f306790bde23a847305ed2d9e032833e969b3a645a44b4b82ce11425a4c47108e602e41d24b43867e2cf6727875c965b0b541748ed485f3011417c41459c8e019c0ff81450ce92c8e234919e8d8713cc1a140b5881a2862059c0b5016602dc3614b158aee15e42984b05857e166432a4afd87fa3952576caed1b3e44e257bc13722492bb666e8cd30636335256ec59f07c92b6e69782451af92b5e2ad823895ab2ce4543856b166d2b4647988ef0ad621b2564c55d0ab2195255ec59b0caa15741f345518aa6154432a4ab783ae085e332821705912ac62f482929557026c7574a8b8cd62a2a54ac6691517076c7b045938b2a164c25b4a8183ae3e1c7bc4a6383ae298a539c4450f69298e78380ac8d731ae48c24a5d8bce178c3228409192215e488d83051d11296e3338eb294ab19b430d4a458c6614f251dccfb048a340a51bd1051ad128662cb83e492ff0ecc22149778946129c8a1911b0776006c188495989ba19524a2d00b15d9132626482ee92870fc41e8493b8ce2104c249479d83ae4632396c4e9229a291237cc4a305dd16e60ef8465012616e44af8faf07320e5424986710cae427c08e857d12ee064c14a8a190df22ce4396879d0ad6372c8ae82c30e0e24ec593895915b628dc23a852f201a16ac8548b3c927711cc2c48b2515b228d4297900c8f3b251454746f98b72077c232809312be427c24986570ce20e541cc8faf12ee28640c982950f3a1be4551893b22ba0fc44a146f988ca16e484f81df092619c41ca83991f5e024c32b897703260a544af8a190df21e764bf879d07e22dca50cc1df08ca0e641ca84930c8618ec31e8a3b0e8d1be62dc846503be0994049909f0926195c31e8671072a0e647d7897703260a542be895f0c8618ec23b8a19025e071c37c8a3ba1c63ab4889804b095a02841a68ed08df315ac51d915d0df128ee161870b0e1a1ecc3cf8a3b1c2213a48b44a3b87e244445238a2d8a56291250cc46503be16e42498671072a024c84f865707323ebc4bb8193052a45924bbc57d12be04740ba815104ca2864516897714762b5c8b24a3b8ad628ec51ec29f054a2b3a51dcdf71be60cac676497792fe2e144b78b1112ee2d62516caa3154213a48cb4a19945a2a8c49f8a8f143229dc5488a691516298c15d852b03ae0b242eb8471200928b6516897f16962b7451e8b43157a2bb4295912a945b402c396856b1b3925de27490a892bf3a9c0c745b9812611940ef85b90cde3f0415885250c42064c2f2814d1ed525760eb82c6928b402c4a28a188b731044203841307d2024c08e846503be0e547d78ab1052a1e742dc91650e5b2bdc5a48b2d1476257c32f852b03ae3c9c8c682c70a261c3c38686a90e821e7c3ad8f2f0e5a14f22dcc3e90826101c208879d0cb216e449d8a1912ba251652d8a69151214ac77687069277196452a893b142e29f44bb8a80927719644a1894512760f4450d49458b1211cc15a865912ee25145398a9703ae175c2978fce92ef13a429591a11ff5250e55489431fc22a522dcc3e90826101c208879d0cb215ac4bb86f905861c2c3d98fe321ea16e42c584e904ca2b2237cc6f91276297451646f98cb22aac5898afd15a214ac23a85d70df2099455b4aab85761964239858914ba2c0c56a852f05e6175c7a38f2e92ef0fa4209840708221e74577856b0cb20b0c38587b31fc62cba3cec79d12fe2aac59c897716ce2c845c890f90a5e199487749778cc214ac52287a50e2225dc1618b0492ef13a41e8897721522c52558c13703292aae54c8a9115560f445584aed95f20a5c56e497f95462bb44bf8b23169a2da45cf8297159b075c3348acca2cb2e0c587896d16ae196c7f0c1d7159b327c1634a5d89d219641e88acd145214ac7f04a5b94ee24fc0eb8f0894ab15ac5508a9307a22a6a49dca311276294c8bc8a20948b19848b2479d94b6297451e8a4514aa0f46294866109d214f43ce87a30e960f428d4cf07015516ce27485b292bb2bd459e895d151e45e45a543d18e820f428d3c55507694696294918ca347026480345b38b6614f28d0d0ab0a79467e158919d8a4a188a8c1c70b0e0e1bd437d918304b5461e3309186a3373d8c7b291998e821b928cbcaa114f625048548a929c0b38441918e0497170b5c8cb47a78f4e2e2a2d9d0ab0b65275601589d4a313143c8c4517783a245da8b5c66122d53cbe2978f2ea007166c8015093805a424a78ec5e71e39400608990009fa317bc7e84fc7855e3f1a1e5c47107950dce23a83728e9f11d43a74eb995d63ae26fdcaeb1bf53e861c28fa0a32f136c25b45a98b520b92092c1d5024926ce4db89b316fd46565998b3707da2cba89fd13f1cb53bde77b8b7ca3272c2c4f384491611464609586b905811d7e3af8718a31f01e421b815c9e63)))) (q (q (ReplayFast.packedGroup 6 0x208647191cb10421fea413c5890b1646ca410c5e108e20adc47783c314b61da441385891041209e1e18a5b0ed211c447782d705b6235479e887b0b1620863be852b10a512ce16b82db0b12162c259481d9c9a41f240dc0dd19111fae0e481d10fd5204e1528f048c7304046574147828e3a02259c8f51e7a22021e1c3e90c7212cc40d83e905ae0b6c31c83e1035e0f0c8a0863d092612cc81b881c8c730fa41e186391042474c409482191aa20841cc88139026238a411d12f0dfd18e646a86391d45208645c83f111dd206e8db88169027211c40988d487fb197c53143c387fa0f0c575481387d622e2405c2f31e5d1d66334853c87870e641fe863908c622e41f8844511de23cc232845704d220f446d887b072a050c2ea82b9020e1fec47588c50396196c04c8529078518e61cc881707e622e21fec3e911aa470c25983fd2096202c3ac43fd85ae0fa48a0864d05b20b6c1f081bf072206dc32284430c720ae42c284b3238640941fe88132396206c48589031232244c42c846f0baa1dfc3b891269037072416b82d907220ae41fd88ff119a24244878471028614a42ea90f30136215a409c81d1046206c40988c7104e198c2ea912710423f943b443fd87d212cc40b83e923860e641fe502588c64092825c817206f46dc47143fd91720ff4477502587d212cc40b902507f6238a812c3e9238623ba751c8e307de205a575c8e307d622e4423c3e915d51d6623288468d8b40dc4ae43c388e206ac362877f0eb20f0a4f1c52911d5202e1f484b313c6119440549e387fa13ea31cc2d705b63cf443d44fb873222e2259c2d705b6471224bc14f05150bd624b82d705ea36ac18d8dc6875711cc23883aa892f0b546d04343a04a278a1a0c21106dd0bd617a8d7306820d0c6ca82db1b760b646da82d51b42008c00b84b31a1e019424b904b011218e469b44978d2e1a84727871f05ca125c83991d71b8912ce17a82091ae50d0e16a8da100620824687434185ea081c6b942f585ae36ac16d8dbb05b236d416a8da10966008c16581e900d213ec1a186df1d4609bc11e8d8304e236548ec80c105c21c5472787450cea0d0417a9014a3b30b546d080310422343a1a1c2d91b6a13ec03482db1b760b546d0871d0d0a0d0c2118dc505be475e26183651b91474616a82d7063247428eac4d111a13bbe2238eeea3a719c479951d195d622e242cc52b10b142c6858805aa30313648c051cf8c8a18728e3c45d238d0f0e1e1842ca39b043c8e65089883242241f348c785ae0b6c237847308ea233440988c7080e47128e6c2d705b6101c1f04e7982020fbc73c51cba396242c3338912a39719843318908a39334342118d0aa38f0b6416d90908ecf20f422688e28e773c6c39d8766a38b043c1f051c38b2e45028c3c3f7230d4706087840b07c124ee0f0893aa37b165c2029140a36b024c1b751b1a36a238c8d891c303a21fea8d8c7fb236a238c8d8813d029e223c15b815111b611c404981b911d646fc8de850f237647048dc91c38b72205a8e0c1ab0f46321c45251b5a36a22928dfc2d705b2149c2948391118946d68d88093237a054446d814f111e46d429288f2a37b0b5416c836ea36b076c14d91b49e6b3ad479a8f62a377025c42951b787f60fbc8db88ef0b2e23528dcc2d705b603fc08091b2a36f0fa41f7914111a946d616a82d906de143c59f51b390f63cf446a51b18046005c04981952362064a7e4cfc91ce546c60ee80f2a35f0f343e680cf01ed3f5e0ee8fd6a04b0a9c4e449e39392278c812513583ba44d28d6c3f7161d46ae009801102f605728d0d1a11a7e090c69551a18482091c6c5519f8caa10d482a519787ee2a7a830c2ab1dd13b6e0e784491db52b6e56d8da889ff0b5c1829061227113f627e84ff0ca944fe18285a3227d462e29480991f6145a62638a44a2cb280c5868b7d1dc22e128aec1132271453e2aa83ba9edb3db46d384bb1b4945362bb8579096d450e26e8597062944e62cb83e292eb34ec1208d8687630b5c182811307c60ec425b45dd897e134c4ba408b81161772895cd1302ce34ea206c10f0b2e10341f15127839e112424251218b46449a468c32911a21092833d06720411e0614f82231f5a1e047bb439f808a0b4c3908675073e406a888c78909dd415656483ba9c77132c2c04e398132073415a8475230a42a4387914f0e1a1e7c38787410d5219a40eb8b8d0a52026425d837b015613cc04085171c761b0a346c0ff20aa1a324f7c5171c723a8a4ecc4a5096216024e4c9c913c627bc4ec4f678126064a522c5550b011dae15e82b2833711ec7b340af9f8e0a3c2f68580815302a40cd80ae8b771984385870d0f661e7c52285ba8d8f0ae407f86c6885f12143b5842e9f970a6478581411f9518b63168278a20b0d2c88b50f5894612b42c046ed853e1bb2877c3f9090d3b0e29586671d86296a871c0d31e7904a60948f8783a63e1a126c2a50ad60932825c02f02ca0222802c1d303ae248a39ec52f0e793fee27a85169fc707a403186749fc3079c8c54fcf8cbe0b1438591210e111bce2a183a88ddb088c2eb856b0de61bb412546f38de61bec8254e7794b639dc8c24fc18b2e0f7a74cc5551d5905660ac8e989ef3043c7b0c1dd02753d1e3af84508a0317bc28084409e57037454f434f8bde12dc1a784409e0f) (q (ReplayFast.packedGroup 6 0xb8245cc1d70591212e32f884a8eb314ac3ac489183aa43ba439c1db1ced2156332915e8fe7179c89846f783b64012366c15512fd0c0e0f486cc84630ae437b421b813e0c0a05ec7f91142239c0eb8231114202f414b8868817b22840f781ed017a330442787f304362242403c3fb15152016010801501e91ff63378f5884633c24118884e8fe33c14747821e8fcf22240a0882e8da314ac8c643a3839e3a7212ec52b0cce3df474f425784ba113412b425d907e111c4204257889623f205ec84f017a22c448a8809043714ac33481d704b902f645080bd039a075c0e987e90fce2084132826b0fe61fc43f686ed100d02f6450865f03de07b416480bd0b9e18bc2eb828d11220e8c3f940bd9142197c1648707109e0aec25a84a9017a099413588550af6095c10d87fd0fda1b44403421b909e07b4295891110e615ac6f0821b1bad1ff6383865f109e0aec1d1891110e61b462c5856b18ca1df212bc7070cbe213c12b8883046314ac1d140bd9142197c1648707109e02f412b82310a5609761d182c88463207c118888284af213c0f788050fe214ac89088b904ce1ff43f98eed100d02f6450865f059202f4387825704ba1f9c38786bf114221543f688c70fe6198c41087ff0fd209ce2258fb684bb0b241d1884f012e0b2438782bb103e03fc0d5903b08de233c4838a63072e015c45f4257909e0aec31b852b100a207c04b80ff035502f638586f51142213c0f781ed033e04f414580bd0c6614ac4488805103e0a6c118888304ba086c6b5423183de448413388f7122221cc1fa9178817b068c0d087071d1a228432f884f0576087c10e877d09ae095c46a85910b1a21540f78cd11af63ee43688273017a08c246ac7fd074623da12bc7071d1a0684427821d03de07b409e828b04ae1fcc14d82731af5095e0f791210e0e3a340d0884f043e0aec32f81a30efa07b409e828b0746220c4488257053635ea1d1c70d0f3e1c3c354884f03da321c1d18f54919b173c2ea85d722a1152637d852b0bae09e480681fb0c02144c2a44855854a2152452c7071d1a1c3c15d809703ae1dcc12c81aa84f709e4452827a918f07bc1118d7a90ab215441082a5054e20a2462c031204522e60f781ed051a0a2c32291188747143c1d148a583f6152205ac10f016909d619b837884ab09d412a82571c45223e14a8f249103075c1e1487b8132298a438c8df1072112446c42cb83ae19a4165486d83ae4612431d1210839216e2328e1a90ab217443a829b10b5214e0eb91a490970a6c4ae484783de07b41568cc0907b1f1c3888f56904f12d42548580904307bc0f682ab092d205e1cc82ee8c5b18b412d466382b6198a406c66514c51d2617987390e920df431990dc8c730fbc31c45bf8b7e171432a474d80661d32400c64d0c7e17323fdc59509bd1fbe01980b90e9b1d3417247eb96622b6459c8b2f0f022ae2344c65f0d120b0a35cc20705251ade0e781cd03962542331c1ef03da17cc14944b3839a072c3fa448189020a941518a0689032a9415389ce878719a485342f585ea338c1918dea85eb0c7418d8cea8597327c8c2401791d6229433484b309020f0c17a8017059621c443187ef1096104c04b880d00ae298a240c4b307860bd4165840f002e21c2093c1d30d7232ba053c4c505c9008e2098480802f0f0c17a88010596104c244840f002e22e447583c3102e46e48d887fb052a015c79888a4802f005c1658023082603cc244883d1042205c16591bd07861fac06e866311aa46e43fd8473024e015c8dd86b7198e029c7ce48218596103c45c48018966238a2e9c669150112ce45283c31515120623191d287a307dc1d1c07f04310b5e04c83a285ab0ad40a1907685970b2c16a82cb238e0b5c1e888db107a112447143d185ae0f0c41e88e3114a443c43642db805a42c216ac46905a90b5e1e891cd07320b5c16d8f3d102e211c45c43d187a20e5446243d191de0f0c1cc88eb11720f4446a42d98ba617443bc42cb859623bc16c82db0966223c4798e550cb2236c23885d50cc612044628855104d120647982db05b20b2c4478e5511b6175447786590902198c16d82d90596223c72a88db08e212cc477839911d6208445c44818cc623cc16d82d90596223c72a88db0baa11c4477865909660f0c471844709021da44f1877c8cc70aec42944818cc612023b3cf3d082d13ee2c585b685970b2c40082d705b61d9c2dc8f3d102e211c27d42cb859620f2400c8ef100219642eb82b70966238c23788558786214c3fd88eb14b614ac73147678b720e6442a42cb85961d9c479485985320b1a3e1c45708751d9e0af82b711de0b5c16c82db0bae19643e184450ece112c46d84b30ff623ac7d1843b072a06dc0dc8645118a46ec8df83e708ea1dfc46a83990e823be445c47c3854223bc32c85d705960f0c2598ad10c061f0c3d985b690af12241b74827872a238a400c8f30597471c16546798cf2016a165c2b711de0b2c46d84710bc220041cc84b31172209c4754855883a4742423c8ef0ff623ac43d866109d22bf216ac2d505b214948da48278cc2208629484e91ca52006462839505951f7e0e99184896723bc16b82db104d0b2e47591cb0bee0adc47783c3059620843ef88ff096611bc42a88010a56076452d8ec30ed23b9c27084e50bbf1df42ed85df1ccd) (ReplayFast.packedGroup 6 0x1b9474687710d521e6489380ad201e14f401484bb20d90f261f482f1109e14ac15d81ef0dc614ec7ba87a30b0a0f1c81d80f90607096413183e510f909760ec884f012e199c237852b05763ad436486a31e8a0f24746877d043e0964481416184ae239c034889d1dfe007442786670a56058437287a31d3e403c29e84bb01b50586427889d03b2025c35480ab015a199c3b8848514b611bc15d8eff193201941908303079206ac0b084530eba393c361903304b90c0e04b852b06061e647468e9f043e40cc7218e6c860714ac807853d0d86390c80d42578fea01a440487f7003a213c473852b017a0a5479f8f0503b6463438787070e1a1d04746879f1eca3d8c3ac84bb10521fa422480dba066393c72040698ff2239c00e8667109e14ac05e8295012e076412b80690a763b9c7108b3f0f461e6435487411d1a02b4014884f10de2272034c89d109e025c034844d0dc214ac7da87691d1a087c02186fb03b2199c3b8815f0a2611bc05e829505763ec416788cd0efe036c0a0827a80d3213c29580970cce22741818f13109e025c29581d906061b9410f8e9f0a22144c333846f00d21d0c35580ad0156010c3ec84ae80d3213c04b852b06061b9410f8e9f0a22144c333846f0576079477f8c9905a201a402484b3064612bc75a8c9d0d46111c2fc877d1ea2163c2c689028967213c3728e9f1dfe01a41688c99012e14ac10f84d30a22144c0ec866708de0aec0f282d70dc20c7c22385f920663d443bf872f0b0e1e12257c701017a0a5442782bb03ca00a483390230bae1a5c3bf814504f50c0e28881d90ee21aa43a08fe7015a02ac0148eff00ca396204dc5130a56076404b866708de0aec38787070ee21aa47468a5b090a02b40558e9f043e17e4014832b00c6134c04d877c84af213c473852b003a025c333846f017a0a5415d8f2d0f3a401c79f90d31e0a1fc428985f90e1e1c1c386877d0d523a343cf84d70eb63a7c3ac80290656018c04dc5ab0d31007642788e70a5602f414a82bb03ca007404d8097095e0c0c46587e31156243423a86690f3a401c0eb895d159a144438787070d521d04746875b1dfe326474f821f121600a4021806504ae022425981aa8607026c473801d017a0a5426a8303106913561cc85b9095e02f441382ab0136239c00e81ef0042005426a852f101e217402b80f3212d14be42780bd052a19a44ae8acd0e1e204435480570eb5135642780970a5602f414a81e511862264459888b0fb6196c3ce900712ba11d42eb85130a221c1c7de8eeb14c61bec80681f90052010c044827b0967051434b44af803a02f425984af056220d2259c0bd05622102257c09b11ce007405e829510520c0e4178acd073220ca04dc01d11ce02f43f487f71006026c158880881371fd432d884f0a5612a400a809b0e1e1c343a0879f1eca321c19b850f08ca024c40b836e813702f414a82c2803b1fe4427809711ce14ac05e829503de007425783030bee026c62486690f3a401c4ae84bb01061c3c38386a91d1a1d6c74f821f008613d47fd84d30f161e4c3c68e471c661a4c33d8eb703ea094c2178317159a0c8c1888865044635fa217c4ef203a016a04dc0bd0422084c18181cb0136057c45587e7100a217444e88e703de0074257846307320c4444c842f22060bcc4538fff14ba203a217c463109e025c29582bb096a12a400a857f05de008c133836f101e21dc19b80ff0e9d0c0e04d815f056602f212bc0ff0202240a04dc09b108e23c204dc09b0fda026c2fb815f0a82219204dc8e70cb6198c137884f0a5602f414a82bb0966095c3fb87ff0fea11d404d81430baa112c30282c70e76144c38787070e0a1d04746877d1d023cbc7b184d50605095e331815f017a0a542178257089622a44648acd073222ea217c26f085e2282181c547060510be42780970cb614ac05e829503ca1e74803895d0a220204041870f0e0e1afc35487411d1a04fc3ad8e9f043e010c75b86df0d060b3c64c87dc81b70764237884f012e02f414a82bb0fb22274444852f0cc6211c45488b10a82050c2248fb50cba233406d8b3e81c3198c423890481b724d47358769085e3b6c279877d0ade15a4467833b01c2036c26a8fe090df3d947978f6315560c8481987370e5e1a54375905307de39b2414c2b101791506427852f08ea20a40e58875017a0a5415d82b310ba09bc331865f1eae21bc38787070e12175422586050e0a1d04746877d0f56180c2608f191e5e3d8c26a85410605297602b909694771eec09d4a17809a3e2a4f1c65b0ad618047a58c5692ff23bc0c749599b3a09146bd4919813e0092489c6190aaa442c764442f8286073c21746e183b21b821efc3df1f4e166c11d42fba0b20bea1d4c0b907510a0e14182b2921f285c53b8a7914c21cf453e490b815a02ac022802900ca016c856808892130ac40ca49078072404a481d0e5230123fe0158a7491eb136c4ac4017802e4532479c0171d5d140600b8500869f005c1a745ef802e17ba0acc01702b123be00b8f7a91d7005c52e4593802e164a471c017162914c600b853091b7005c7a44197802e065a46ac0171d11044600b81108f77005c7134115802e0452012c017004912de00b84b68c5b1c2c38386f50df618b23d7ca3b1a2d1e463dd87910f5d233e0f78d56918f074c8c848bf8062))) (q (ReplayFast.packedGroup 6 0x6f42238b6d01263ebc0c78ae3153e2c2c06b87811582070c23b864f04c6088473986ff0df61bbc383824d1fb62dfc13489ae845711140da81bd1ecd089e2c8822323060b1a0fdcc29026e2f820f8cc8d0846325a0f2c1011fed067e5f08c83188105860218bf8829312f4620411388ca3fca076c0930329026e28d851f0b2501a64c383fb149d015640e901a808f0f7c08983e0804316bc19282df0e361c5c3cb867b0e4500767378e54802b1c343cf865b0a563cb4807809b0a79000643488e7000219a445040019142015413780bd109e0844109852b003a00843fc809700020a5415d84a9002a075c62b8fbd1dd61c3c38387090df61eac03481610566067c3eb88870bae03b443f8471029206ac806804704f615bc2a4419f817a0154137801d04260a5462b87070df601a40b082b30422000425480151f5a2364076c45f068e03b20b0c0bd056220e2034c0bd052a315c38386fb04de084c010806902be0acc3368879028202f414a82231f5a09e42e7861b08ba236202ac0bd00aa0ab444640e18bce440202ac84f003a00843fc8097017a0a5415d80551162221c44a81d718ae2084070870f109211c40a181ab01fe09ac41240558ff202f432d805511120acc0af819e80ab00843fc800106e2198c410816100aa07944548143105d07960f2883f1e5a0e5447e41e58cb6050c0cfc84f1f7a14ac04b80bd052a3c9c3ce8a630052419a0b0c0bd052a213c43b887f1056315c7de870f0f421c1478c40559042198c00e87f91142213c29580bd052a315c02a86351149015605e829518ae1c2c37a884f0a563bac0f887070e1e3ef432d809703ca01540d3847104b620fc3f08f270f3a3124531851303f501560eb865b109e14ac04b82bb03561df407f85d504d6206200ec021003a1fe405e8295109e0aec48888850a5601540b088930cc6240423888af108e19a462b89170e0e2294874416180aa008400e888512221fe40008223109e14ac05e8295095200541098211115e19a462b8eeb0e0e18b437d81a704b23eb48068901122e0d1c22e80ed86de0e4c1774055909e0074488852b004222143f287f9012e000405e8295033e068c09e826d115e19a462b8fbd1dd61c2c383870d03e21bd43cf816111f203b444982230282096c2c2858f1f2e230473f8f270f3a298c5d18055044b1a5c8114161909e0aec0f781ed0b221df48ab85cf0526224a076c663104224040a188448043007413388ec803b213c3fc8069000202f41098211003a0084473852b0cc2089c0b082251c2214f485580ec844b1394270822483f7010c0fd416182c233e2113c84f0a561f6444082cf059a13a43ed8da9065a36ca076c66101da16d427284e1044a05862d3884f012e20341c98160844b359c02181ef03ca07b46c58d171baa35e40fdc02900c613d40fd907f044a089c71f41fb8daa38dc341822b0ef107e633d907f04a610ba076c5ab1ba5008605e829503de0fa401088ad0cca257455b870b11ee1ecc89084fb1105008633083e9017a0a540f788a118ae2adc38588d30f66448427d8878803b02f410882130b4e1fe4034800106e207bc2b5856d04ba008484b911f1c26007447384e91142213c295811d07d202f414a81ef095200544398eeb0086016c34586950e421c7c84082e522062b6c1978fd3166500762d6856d0ace169c05e81ef04da448400e82ad056203b4456881f11ee215442140ed87d21384469881500a207444278097057611cc08080ed0fce20bc06e8f9c81db074405e8295109e07948a28fbd11ae1f5441681f903f6036471f401d8b4e0072010c3e9017a0a540f78021002a035c09b80ed04da0ac489088b111f6245441281d70cd209ce08088d684bb15b42b3856b06e207940f6825d19ba37446e38d631aee344c02184f51c7a36dc1bf8daf059e0c8426c82fa84bb0dc42d78d0f1b92357c6b98cd91c7a134c27a80431b6a0dfc6d582cf06460bea12bc14304e50956890826c82c322bc44c84e9115901a605e8213000212a400a806902c2209c30c82ef04220ac41b7834710e2237c05e82951e7e228210fc6670a7905861c98000828b025c3704069872a000200ec8f10ad623b2000c0bd052a213c15d88e70a560074237866700d2095c04b81d901f200043ce900721a63c143f8870f0e0e1c343548e8d0f3e1d6c74f87590052010c27a84bb09a60cac28b878b0f261e347238e330d261a7c33d902120fe016c81184ef0282095434640f983b2025c333846f0a561d0c39c86e70d561da43cc8e9f043e02b40558a5b201e14f4021802909ea12ec19585170f161e4c7238e330d261a7c810907f00b6408c0a086c68003239c0348257113a00740ec884f0cce11bc2958eff193205840008ec51dce109c21483c88003213c229833906760b4404b81e500023bcc3708c9d19161da40148045097613443ab85171cce1e2c2ec8145073e10b2000c84f08a6076422484270852000475a825d1c521dbc88a400185a2076442780970cce11bc29580bd052a0aec0008ec3222a0b5c25d87690052011474686fb0efa419c13d821e80030bc4333846f109e14ac15d81ef07d2000429e8e530f461e642c283c720763a3407c8303043d000625d84d1063e392c3c587930f1a1c8434f867b204613bc00083ed05f9114e19d81d9012e199c2958e9f1e6a) (q (ReplayFast.packedGroup 6 0xf470f4149807a1952082c03d038d03961cd830d017719c4202833e81672a341f68a8880cf0fac5b8403f933226d414d8996807b05840728c0f21b205840728c0f186a067c60a81bd17a200fc06b8067187612ec05d83e90b4e1724620814901660a5416783a1007a11dc2b987a90eee2374869889e81cb2edc0b0803d01ca169c2e48c3518820ca405987d281cb2edc0b08c35020a2f8416e847708f6423c072406780ce0dac61741bd80ce0d9c61740e5807a303c25f832901ca308476690bf188206f4601416198522edc0b0803d154600f423b847b036b2a7c1f68a9a82c3070c32081b50c9e17340f880d7024204ec0b041bd898a0f220b0c03d131d05260da81bd031a019c61786490c8211dc23c8c54823f12b42bf403d83f6019c617803d023e062c7cd411f807a0b5c12e816118822f840f98c350292126c2d3811f0666303a08fc317074202e45d080b300ce30bc23b847918fe1c5438d87170e421d143cb867b07520e9c2b884eb0bee175432d846b02be1fbc1aa8bb71836420408f842b06e507ce5db81f3062e2f8416b825d188202cc0b0803d08ee11ec5fc820f211e07f2107c1e70056011405c82d300ce30bc34586950e421d1433a871f21ce0ea419d8c1b06ba30ec1ad82e7181d07f60b08be1176e00ac022831700b507ce0b082f1007a0db423b864f0ac1067e23d847d03e5058616b825d05a600f40fd847b08fa31040598c1517f22f8405c8c35176e05240b0802b033e1c542128c0f03e7311419784a31895067e1d081e71c661ddc33a81f3017607f41078c3a807b0b5c614819f04e600f46208bb717c200ac0908c350742052419585af1ca109ce0cf827318520b5c23d847d188230545f08e9b061e133c61a8317029216bc88883c4833f07ec0cf839c84e7067c614836d05ae07ec0338c2f188202cc61083c104e61c9c34083a701723bc45f0427398522edc190836d184209cc5fc419f80ce30bc0e181b50276035c0cf80c7139600fc5e843df8e5609ca1cec0671de230ba16bc1fb00ce30bc828839d05ae0f7c61a8c29181e00cc25f82e50e3e1a541e2cbb702c223fa0cfc19f18050b5e0fd8067185e18640cf82d7099616042ab8c0285af07ec0338c2f20a20f1461a832505ad0f160fd8067185e4144614439d83f6019c61783c517c107ee5db839d186a07ec0b0819f08ee11ec60181f1185200ac2e48cbd08363f0c18b811d0996016c60786950e3e10921cecc3503f6067c0338c2f180607c42ab80d70c2a0e7425d8c3a873b30d419583e902c20e840e1847708f606d45f0813b11fe26dc88841fb988230241ce854300ce30bc1238be107be303c2628c35007e2f440c481fb0b5e2edc5d6909318761c6c2fe90c2873b30841b6c39d1d9a428c12e419f833e090c1208c4103e3019c6178c3517c200fc5fc8ba917a230a41b68189181e03c4192811d1ff22eda0cfc22103e231ac0f880b701ae08840338c2f08ee11e461a819f20a218645fc8c29176e00ac021832b024223fc34886af093a038a181c31f0605109e491892107da24920f8c1f118110f7e033835f185d07ee0fd80f08793091477243399c9e1d1462f4303878209cc81f901485f71ae415942dfa1960d4216bcc7106562eea0f8c03f03e109ce1e08e6c84bb11e423d819f21423082004c6c300121bca113c4f51ccd07c61088bd08167150c2a280b3184102ee27984f5183643145ff40b3a17e300a033c06705ae172476780bb07d2158c113847708f209948c980b304ba199427d87b90e22451c73a8a008167089c23b847913ae2afc2248ac080cf0b7c05d82d717f2079c61a83a103e2158c23684e704e631c45d58bc3059a109425f8043005a3fe438a871720b638cc33d81d120fe421c27680ff0b16025c33085190b6e02cc3db87b10cea06ac74680671d3d09ce16f80bb186a09cc11384450c92070c320847708f606d423c847d136616c409d919301ae09744b2803f175a188414a8f25034202640b689f885bf09742d38c35074207c4113847708f609ac17d80f117c2037450089fd07de31c44688bc28177089c23b80ba83e3070c16f81b503e204ec17d82d71d9a2f841a98363060604845e08bbf214a2eba181c2d71d9a325c64690a517ad0bee11390b883e30bec01c82df05ae132c766822708ee11ec23c847d01ea007c181826b0afe12c41a881f106720f1e50089fd07da281219cc2df05ae3b34181847d08f2089c01c82fb01ea007c265826b0afe12c41a881f108ee11240a18b7f04ba035c113847708f230d401f85b102da464a181c22705ae0bec23b847916ea27fc0e7826b08f211ec5b5847716ea158c3818b7885f7089c07842dfa1b60b5e3208649088a09cc16b861a84e7089c13990c885af089c1398525219109ce113847708f209cc84d8a0084e711dc23c852c84bb089c23b8479153e2a7422489ce84b73f24160425987e22db2115c1d304e5089e1158295088a11dc23d81b5037a11e41138b7516d6024c7d782b1031e2b8454e8b0916f6035c0ed9009157e11dc23c8b750cd6076c23d8b6b04ca099c4d689b304e5089e1158295088a11dc0da825904b609747d78ae7162211ec5b98aa50cd617840ed8227158e070c3278f050e0e1bec739822104c509ee1f68b8684bb0ac4115425b85622e0212cc22b052a111423b847b036a) (ReplayFast.packedGroup 6 0x2240328d708e9b1d346e748799b2a21de6e582431b050966322864d0ca2066a033c06704b11e063c08b808bab149429183930a3a175243acd971a5a059c682427b96e609ec5c0478195822db4571878116e921c60168043216121be7e89035096d01ce01e810500e600921aec07306b921a64f38b0908962c42432c92f12ce112c4b7412980ae04a2420c01b0142032a2cac5951081142e143850a822f351c4688d48813f045c04f917290bb24a44aa892a822306fc088484988962e522fac00f0625142e28585f4908f032c11d41fb821e066c0fd864d1d322e2a422c0390379210e30585ad8b5a05220dac1b5154521062cb8312907f383c7018cf2907333641918daa906b052419f85a487f70fec551483389a62342417c0cb047920b611d8e6f22b920ae68081651a4d20a68c282c9104f45ac5cc472789021c9c53d481f903e2be415489e4904b0a945c048218566207423547e19fea1f82358c64907de1dfa1a1c34313921ac4588481f854a0a8c4fb47ef8fde0c4a40ec5bf040e3b4240cd00b128a2a4240bcaef16720a9c4f9481594aa204664a822e901f2e045ba844b140120262048fa6900b102450c48039b7615346c147ff84be09fc08247f99b52090c6be43a9a3420ea23fbcb811d222dca32dc6670cb62e023facdd30bf637323f7c6dd067d1dfe8598b72830b06dc3bf417b830a05ec082415982b2110a0c1c6510c8617320bcc18302f204123f6d0e308351c8e11e8ebd03e5032e065872282c3058407947e98ce219bc2be45998b3217323f3ca371af11f966998db9048a3602312d16f0aae033c065862504711f8e0b386cc8fc3412415947dd933e2a1c06e89f2802f005c23545d58baa1f6e2c087d99d7a071a3ebcc7b133d1f562168fdd0385058e54f816314f5141e28585070a9107ee78681fa8fa718bc7a647b9966a267c51a877b15dd1ede336861e8f6706c41c845ab857e16aa3d8c9e7050b260c501877b138d08fe142905f047d190601886408f53191431d85cc8f43411c768807a8f3328044fe83ef13051e166be8d2f048236323bfc1af0319001e193800683cb0fbc0f242d5839a0b523bdc1d30ed50f7626e83dc8d9b00c47c946ab8abe1aaa2f5c5eb0d991b16000802489ff072c362449f89fe286216ac47105a902be0a780ae873f127c1cf476b8a5637c23abd13f1f4d1d3e0ee895e8e7b05047db473b8e761cf415282a713a11d361218d848e87379c4f6473d94fe0aa44f4473b941e2c741518aae8e571204393cb110552279a391c0cf0209096612c8b7e8dff1bfc3918a7f053a2b4a391cca9054629c237fc9e91952277a37ec237200608e2379cf291b291ba65c08ae305362c2a162c65f21820b12373d1ad15dd1b8e24090d28dc304541f146c987f22662363c0770409019e1fb80668337066c0a446b983a60a947e746ab850208e234cc6470c411a4633282c28d1b0cfc2da4477837611da088c1b700fa0442340c29102a610c41464663857e04440128105019e098a32ac44d13e5193e5838b0b13322c447778b088c9342dc4d640ef82c203ba0fdc1fb15ba12da320c03319f50ece1d980f68c4b0af40824615806a06f2302c4d30c4a41fa259c03d096604122fecaa3232e2a1a2fcca2b1ec62bea1fdc3fb153d17b62ad8262876341a41d890008bc328845338a970e7a2aa22ecc4c523123752149c5ed052517562c985cc8b7f17cc74945b7a24626c22dac03d062516c600f80a08b5b071c2bf84a30b4915a630685688b57156c0a445a188163de22cec10b009d011e73780468337066c2cf84b68b2334dc89d8dca8b1f266458383ef16151616497894f12d23b844b745739a4632ea2b7c967088e25ba2b6c1d5123915a630981488917122c0f14567867e0c4218ec5671a9a332418e8d508acf159c194831b1989159e66183231a95156e2d0859d096d109e4b884268aa317bc0ac8440824b049444845498b82171c0a4454199b2371c1948da08a772b6c84b8329223d14be6d485af1b4914b629486fc8463050c1184519a2062b6c8ea90968a13170c2e5814889ab347c26a8d1c89fb07740c644fb98162ee41948c6089cf2ccc88e89f285eb0bd42738de4845f137c46a40a799fa34746908d1b045e1ba405344ed8cda1872275c5fb1b39001e09089d50e9a1c7c003869511fd139e6f7832919c9135e0ee874689ab0ca465b44b387ae0c3a257cd9906523342254c8ef020912862658a44893b247c4a080dd125d126e68a84bb1a2511f646a861a88f7056421f44798a5228a223bc64b088111b68118e57205d114e08a83e0816702cc551443984fe0a1410c4431833e08ea217c439085b14241a8442b89ea27ba214c5ef08810fc63e68f0f2141002626084f305a2108c2a1877b09421cc43408008816702cc1fb83f1154d0f260a4861b0ed5055e0ab815300490f161fc8a8a8753256469643a78cde116424943a187b210c42198149007a3e821cec66f08c6124a1b9c4bd1c5d0db600f80f286d706f40b9810486bb01dc0824123839a048a01ec03d142d0cfe01e88f4867700f42df42e7807a2b5a16bc03d09f909ce01e919e84bb00f482a420f807a3f5a0fec03d211507ee01e8abc83e700f4715406d807a01b20f8c03d1591071e01e8550838700f458241bd807a41320cfc03d0ab5033601e80cc82c3))))) (q (q (q (ReplayFast.packedGroup 6 0x63a3bdc32d06663e9a2c2c5851c36013a3b5ce0519e91d5e1368e5b134515be2b7896888a70324229474390021fea395c48f0ce51b8e615816717b91b1e26984bf17491ace130828102911a0615e82368bd70acc15e85ea8c9f124c0d78a188bd7041414181488bab0e54187401d803a08e2148c2370abe0a422e1c04b014116c63f682548ab7156c11a91191d91168e4248b9c839f073c2434585817a22643a742439b0e36641218dd28aeb1f2c0de85b101e915760ef84651f5d148e0c98ebf0d8d14860168033197d14764588b3889f71f642bf44d594d229dc14c89cc892f287414b8a24890329ec567829d13cd0ede76583b7095a10a212ac25508350db6359907e85eb1eb42f6826c831b06e40d8818c85af0e1c19a42cd93c21d0a0a9cd991b2a16bc6ce409d813a2462094c29713b5045e6608fed02a645ba053c0a70426082c28782cd0b92045c2928e611d4a09ac0944117814e0b342e485c7042602f410a852506ca17540dd81b30326045a166c0a70a4a15f2162c86304d9019e0338df8851709641f142898bd608da117c12f020906060c081770209029e1b280a682d300441b64117857a03ce1a18c04814f082c109850f014e045c07985a70f523f543db816882531ee409488c319cd05a61458129845e2502079c2150426045c053820b02d204a40ef909f1fbe18f42dc80f2845f29ec50e8aa103ae1daa079c1950326031470e826d01e6098c007888d112a396c2568d25062637e410dcad51b9504a60b482150426045c70d8e1d032a029c05e812903ba03a40758265041e064c11b88ef02a2013c28785250736229418582890fd6019c43c412982d2084c10a8117032a035c053820b04da26ec094852510f2031c44688c91b96396c56a864f058a339a0b4c399042a084c08b8e1b1c3a065405e850f02d20774075820f03260544477821b0a4a229414488c3045d0a2645d88aa82d3029c1098215022e065406b8e1d017a143c13685250ce60a24291851d0726156c3ab826302d226cc06388c91b96193c46f82c595162092144caa3050b263c53d8807153d045e053820b0426143c08b828504ce09ac3d480f10f6e120439383a919ce22242ba4285822e029c10985250e4e339c30f4117814e084c10a850f022e09ac3d480f10f6e1ec43938874822f084c1cc850f0a4a045c3958393045f237c6ce4117916622aa053c20b042608540538195026e045c11782670b960a24109820b092e08540ca80d707d2143c142840503be3e140c981bb018a03cc00787b9025214943f788c305e904a653d8aa10cd204a2142c3e90a1e14943dc8285118612bc6c6422f832a04dc70e826d083e10740ef8f850b4644840c98ebf01a60f9c44a84b1045d04a64a08a8714f604a44c7422f891e14d474a4117842608540538195026e082c08b85a704ce172c2e1840f0512125c1f4850f066208bc142828b918636346688d9910663562142c94114f62a84439828485133ea42c1855f1fa90a1653f8a1f13221dec556422f817a14841174169832a02f41db8ecb02a212b4253855d032610a47a081b31d0e233208bc195026e09b41cc841b2242223414540a78416084c10a850f1f36149405385a704ce09ac144848107521cac44488cf11961354434828502d2059c08b8d4909a63502144c3e90416084c10a850f081e23742c29165111a2224144872b1b2e21a4439880e814f14947cd83e90416084c28780a702720994166848107521cac444861f119613ec434886503ae1b8c460848f072a1a0446c88df0b9e0b12166c0a704ca14947cd83e90416084c10a850f082223742c29165111a2224144872b1b2e23044399192851322cc16640a78a4a082c109850f04da0afc053841f083a04642d19121111a3cf4240872b1b32187c248848f05ae14d40cf814905120e1c46f8ded065233b2144c105051220ba30fcad51b39029e13682530a4a08547cd821304160c5c05383990c3d237e46c856b161e2e0c4b6885316ad23761d48481939e29ec50e8aa109023cea30fc41b05170cc479e40a79c260a2c44683430752365c05389cf02ce34b2117c61f0c8e08ba2bac817119d0b366cb8e131a72358466d8d111aea373c6d18dbd0172397402182cd0ae923665888b8516b2214c4b748d7822a057401283e7009604121c4c23705ce08e406583891d79234e2078405061d233e6cb8b3913e6112c59848cd83e23b2a465cce91bd20ca46fa48c99cbe412213dc27b0efe111c86648bb954a111c54e48a596162df454f86e917022b8c5ba8c570bae1c1c45286fb16fe3eb445d48c3947a2c4414b8ae691832c2c5be8b811402315c225870716ea1bec84c8ae30bae3fc4452822316fe22ee1348ac091672a7c4e7844d0a4a2a92458c447166122be0db9138915b077444a48a79616229c14b8f7315c5227608783e30c7a2272412c825161522ae53d87b5153d0a3672d89b285174264069828d0516157488548a982a210f2453cb0b05462802452cb0b13c62e02450c5e905cd2276322864d033522660c9814d11b504262c1823b021204ea446c88d01a522560ca8ebf21d5224e0339194911b42643e6488b8e9a365a444d0991f65221e068918e910b33841218cce910734ec1238dd28d031a0411c8ebd05cd1a06148868103723af4423487f9b52091c697487da046) (q (ReplayFast.packedGroup 6 0x71619083c1134107061a982be83270d7c15f418380ca3292079c3c10f11035607982950326194415f832d03820ccc1f28c25038a013c18b82bd03760bac1b0839906c60d7c1a9858f136e033c4d98477186200041608183234e081c385856320ea190c03e86ef0bee009406a80d707921a241288888879317dc2ad8f3e81e71edc15f82bd036606ec1b1835f01e5064e15f80e70f6e0f241af82bd036606ec079c19311b203ca1e4c7b7057e09ac1968bf703ce081c1e484cb0afa15fc1a985f70a7e30c42698c371822392425d82cf1ccd190e32184bb186d190e5fb84d309de1e1c3c78bfb1ff630da1e4c2070f6e06cc15f8333038204ec0738001038a0cb4027864b0ca6190c0dd865106be0d4c1e4807d11b507260e49177115525ee0b38794857f0afc5d948d1897e3e3215fcc0b20ae30c45fb832909a6010c15f88d1203a0b6a3c4d04120310dce02187890b5e0dca3c4c32b11fd0dce3c483728857130c215407b86de0e4c03d4971839a140a02cc323008a0162182c3050669246e11182488a13099c355850891ef3b64648446188c2034a459d15d21090ec625883b086d7039c1b548a7817a25ea414c1b711ed203e33789be8b3f19344b8456d8b3e246a067c8b308fe15b203bc0cf00ed076e0ed880e85eb31dc17a458583ba16123abc3e90ead1ac673a88288ab711fc35844b5896a156a0f6c8a7104901ce0f68072876312d41d849c588c646724dfc5e7221926d63c488fe910f221c1b7499d807238b248ecaf7119907260e481cb039a247246ac64712ae177659a89f315de38e4592419b8a3e23540cd44dd87c60f8426e831086b707744bf42d596622ce457782d513e50a26021802d0986109419484d30e2a177482d82db11a238cc29c81d1171e41fa00ec46b06b639bc00e8e550511266e02290392035264e6fe8cef064638224c8d12b1b9926260dc81b1031d1c5e09b90c701e2029c50a442388461b0a34ac335073507e638a871f0e2e38cc34a81f88313062431149858c7a1914326819681cf0d8c03f80e68d9f1b3c83f422d8bb608b47ca43bd80620ef244ac04707711a2644a86888f77077400082ab20c23b5c04787ba930325a479f894e905720ac6ac497b82ae3b024bac39908d525c631e82610861177e25d84e10bbd259e08f83108543018c718869b0f1e408404482a11ff5257e3e6912092b31f3479e86fc832f052419d8f83032d2556198841e92a30dfc19a46f79e063a7a291c52501260ac44908b2300720ac404984691c36148c086c557021a42f2291c2b11f8e1bdc158821911b2141c29149239246266c4c48fbd137d1bde7c1852285931bdc164494597322c6c4bd8fbd14b124f631e91ce8a47065410c8523040a07740b447b18bd243da346c7b10329119e1ea868c814f029c233875f856203b2320c6411cc905ce1ca807a829b1d7c73240a7a13e029c2e48b22814f427c158849108ce3d9c84f81370562119c0a68173029e052c7e680a70c463e0c7b54795a0461e547fd493591ba147628e8b32925739bc7fa8fb29253236c4d949258b7621b22efc5370bbd210e3b781a51df9085e0e983f5042d1d66421857c8e9302643e787490d4507fe27a81fe817f00c405f469999661d6231fc63f0d312486234819489b313648b08e0092370c241f24919966a2bbc592885312ad245e3238e38922b107c7cf841a92233cbc8cc8f6280b301643c4907c921b14ac39648a18c66433a30ec66d0c3a2284276490b9b72091c69949058bf62ce2201c31108060c5226dccdd024234ea171c4db05c524066e683231b5923f62cb8c908a17067c285814889b3134426c8dde9023186c76c88108c8f2aec4d08107132507d626981f48b4b20042e684310036450a2acc0e1085a186a1ecc3d909ba15642d2422f82ea08ba30ec63f0c8e187247dc33f062523e6193832519b9237657787b51665135626a812991ba0a8c09448f7895a06647f448f58c2619ca37cc30f061a003c37c48f180ca1b0a476d1711ba917662ec8e968be7132c6f9411f8946047a221c5f30885239e2f3911688873fd41aa844284b309641f3420f8aae083a423c0cb108d237e4428cd091bb2b2c4f248d98c863e22423c8471d7a10c2467c9751b310b7e669832b1b4901e60688079086e0b7a466c31f1349232e4648dd10982374a464c4bd0976375218fc31f19ba0c846d74839805240f2348c6910b7713a42dd42918522042218fc83906560c7c66a48c1820a032c03b456d8dee15b2459c6f7116607444a848bb9ce2098476848b38dee15b44cd47f989e613d46f140479f4e011a340c7f91b1915b60ec856c88631a0421848b1929e2a2c4b448ab92362602452c46f08e611d45ae4899882a15f244ac5d715d120ce4198a7e87670e4c51f423f8a7e0ed203bc077047d05560aa83b2885f01e421743b1894e0ec235ec1cb0d7904961fc812486d700d41b5449f8812127a280c4c70a010e8e08183a2911322ec54f45a38b4628345098447141121a60dc8ec88b47168c2268449172d2196048803a804312f40104849961e2a2c5bf420f847608e40678ec0821b43ac2c1810d041d0fee1fd898e84b318f412c483383b224f2407c1d922651fee19a839706291fbe06582368f73365489e8d368f6f0d8405342cd859a2a8a153c9c5130a0a9c4ce47b18332) (ReplayFast.packedGroup 6 0x11142d786ef012609947d7874f1446289406b8a1d092e328a034c937149a01a4515447d9456293449b847d00d3047424c8a4b00d221ca24cc399075d11f64c38a4d145624dc436870d0f3e1c1c37d870f0ee2271c1d787b701ce293c330884d10a209945118a1d0b160a8c23e8a510732292c2378ef3224e11145248499144a050411182790c5e22042ef8c8689330ab42f48e170c4111f651583af1e5a0e6452543af875e177451a43af949e28d41d783f7072a292a1d7ca4d145624dc51a8925149d0c7e19b8f0e84b726bc7958a00844f00941d7847a838b2a8487c8b8281770a7439e408781763fac23e8399010e0bbc00983cd00222e9c2f980230a4a029c231866f08fe1724249839506a606b40d787f3229e44e437c85c10b92384c2fb8267099e18840a49163038a126424a84d904b6145c3c982270d3e21f418f8b3515de2c9448b895684b7096c26984d11bb907160e2851f063e235228fc7f90716269440188b7116a399a267c5e50c163daa24dc30f061a006c1e68fe8838b372466f8db11a7a07146e0425b99ee383c6a98e0b1c0e071609081c4844f126c11385171ff613cc1038d18844f1e2c3c98e4f0ec6089c12d8d1088fb02ec1ca80870cde13ea05dc08708c619bc05d81e10732008c1ca8361092637cc177862301c2186c64a840700260a542f486f903e6099429691250c862a8a22acd1702ce373a211cdbd02ce34d2113cd0b1a1a108c68840bb86c202ea088c93f14ee2a3c8d18a8481770e64231866f0c36188c05385e9010e000423e84cf0b9e0a5464a80e1017617dc0e480f105de2a1c57789f3116a2b644cf8b35116e004c06e81f31a7e04447e5911f22e2151446482268177021c00084630cde0c5c05d82ef00260d8430d8c9508fa17a40f98455035e3fa222ac66f08c6124c133886284b7115422791c900ca059c69940e5996a32fc0b38cda8177118c33785251db202ec13685cd07d212e205dc4630cde149430d89c50d560c5c04380a701e20bbc88f9125212e003c19583950b22234c136408788c619bc253851f09960ba430d8ed90bd2211c07280870472096c13685cd01760fa425c8573806e449225cca7b12822a844c785d314c9096e23184cb0a3e129c337861b0bd2021c11c862301ca0ba425181e1072a124c203830d08c619bc0f08493080e0fa41ca8023052a2bdc551890f0d221782043c51f08c6132c3118211040e19bc30d80e5108e17a476c82e9094e12e425180a70bee384c133826504b608f400d8395010d0c467398279028227fa043c3110f9a2564883841d0ae620fc3b5899319e2150c2ee86a5093a021c6a246a5812e22243c889b115421a94501488994f6279c35289988f233ef449287908bbb28ac5268a3f059624da12dc263058a45f2088caef1662096c56c40e58a3e118c26586230cde186c2f48211108e0a5407082e9094e12e42518395022208e4709852d072a029c2fb85a70046039405d8647150e447c84b91030bba0162088c4cb05d20bb41a983950a3e118c311866f0c3617a40538211040e3b6407080010bee044413282630ca212444bb8aef164a27cc4ab8b35165e267c0808e388a5b2a1c55c8b3715de2c945988b3515b2162c332852c908f0bb405380f103c20e542ba419b872a0c42004c009033514260048508908b00244c2416180120582077c00901dd0d76004835c8eb300243ac41978012065a233c00908cd1876004861c9083002447d47ff80121ffa27dc00909f508be004822e8b5b00242d6483580122112417c009108d185600486148a17002428547ef80121fba359c0090d651f6e00488c0830300240c047d9801222723c4c00911ad15d60048574871300241c44073801201ca0fdc00903f51e1e00488348e8f002441740cb8012032a0bdc00902f5141e00485068e4700243914179801205e2371c0090fb112ce00484b28ad300242b445b5801216d22b3c0090acd1526004854889af002426b43a180120e8201ec00900790cfe004833e8677002419d42e780120b9a139c00904e50976004825c83fb00240fe41f3801207ca036c00900d9071e00481c6837b00240de46cf80121d1a0cfc009033d033600480cc829300240a4410580120412344c7d7135e0fcc5b644f998da270427c8b7a8ca73b1c0f8c0091d7a07c20aac01f1f0615fc0aa83508ca30024391801f1081192e004835d0409190e5508a9b12862a4a27bc1d11e8513260088e44897b002482780a102c112a68c384e9114111de00481dd095108967f182248793040433583ef22890f0600487da857f1cd445690bc857b17ec69f41c18b5e34fa0ddd01b20e20fd483e41b3807213da073c2b5057628aa06ac4d30d9d0026004907518020afc06a8361186d03560738bcd057e03542f98bb31dc62f7482e8c3109962fdc0f3864b037612ec1af835305de305c220801305a20194279914f1f32153460e419380ca13cc7cc4037872a1be2013cf87195d002661e8c31097a2fdc2698027057e079c01b8c37032630ac2fd8353182e0b442798009183a40b460085451ccd00de06a84c9057d009e15f8039006e009c5fb81e70f6e06cc81681c1179a2ecc5ee8c37182e30f461888cb20ba3004168806509e615147cc41b3857e0d7c15f8039006e192c0d981bb031e10fc1a98bcd0dc6307461590d1182d))) (q (ReplayFast.packedGroup 6 0x412c82f706de1114184829507de180c3e287c70d7e1c440b782c713d10fbe0d1862b08de283c4be84ff16390c261d083a7075606a416e814d057e1554765844f0726000412c840d08de1cec60342f7829a0e9c206916884b303242aa845f02a20fbc1b784c705ee140470e8e1b06120962227c2bf1b3d10361d083ab03520b7422e852506dd0fbe26b80eb01390e9e1d583a103520b740a683a7212210ec1b785531cc10e9e1d083ab1caa0afc237845f14020e8422e8445057e035c0a685630c62068c0ce862b08de0e9c0b786bb0d7e1c243e2860317363c2c58e43a78742117c22e82bf08de1e9a1d0cdf7057f053423a847108e60fbc0f08395057e40445ad840d080e0e742be42bf873205341f781e1057e1554765840707420e9c2be42bf829a0eac1f7839508b6116422782be88b710ec15f8645080e3ab2227c57d0743165c1d043ef88ea11c41ca83ef08ae2d421f7c395075606a416e814d08ea11c4239836f07de185c17b87e901e215f44548fdf080a2d6a1f7c39508ea11c45a88f8501e10eae1d5839507560d540a6847508e610d41f7844f01e23ffc5a7444f829a0d541d5843507de1fa40d482dd08ea11cc0538fdf0afa10142078aed164d10d63e585b9209d0fbe3f483ef0afa24ec4698fdf01e10fbe05380f112763b4c4b343ab88ea11bc5a983471bed0e46238847308de22941a38b88857f11d42398b4e855f43b42ab8735057e42f4157834f84d615f2086c10d0e690bde2aa8bc6835330341a98c0d029a06a418b85f3179e0d7c106cc1917be126461641a98ba60e4c1d58bcf05ee08342e9834f07222f9c0a685630c6a11d4238819d035218ac2378b5f12c6117c0ca9135052a26a4580895d0e1e1aa4056812118de41e45b143ab8732174a1c8cbe7073211d4237839313f605342b181650c6218ac0b3847508de31cc62d861916ca180c3e387111eae2c021a7c5d30732113a1a2c45b02a20cee0ef818e84b30d3c29884ab0ada0e4412c841f086a0cea106c2f7029a11d4238847308de132c1068345088a0d4c1f783ab16822cac59d88bd1e0e05441a78531031e0c243d943ab888a410c0a6832d06660eac227c39311490eae26583aa87df0834821847508e211cc0ef818f02a20fbc1968333072e3f7c7fe8b5a87df11d4238839516510eae1f08a190b790d1617b835f041a057c5e78bf1005e0d4c6478b671cae40c2106cbcf06a60d7c1d5844f068a059c6478b670e5e1bac10683ef19010d1623a846f068a0e641c989fa889f0eac1a98beb16ce1cbc375820d17d20fbe19685d287572ec41af8353092d0d1623a846f13e20e544fa42f7979e0bdc19ec14d181a0cb42f942f7982630341a982f70e4a1cc45b38c1885ef0bdc1068bc88183153406083aa85f30c9425f82e484171c94398833c829b05341f7820b05f22f6c61f835f06a62f6459e8bd485f30d8c0a6420d88ea11cc17c414d899e177c5da802d0b16082c1ac814d195a1364647414d987e1314732871b0ec21c54727820b08e211bc0a6844f192617fc1a28c63041a31422efcc3f041631d42678c73167a31a41f7835917a50536262814c8b1730fc26283ef04162f6c5ec814d829a2da226cd0e10679133e1f78367179d0fbe26c8c3f099e162c1aa84c107de30622e9c47508de2ccc1ca8b248b1700c42608e650b161c6a26cc5d3181a0d7c1a984d9191d174e61f84cf0ba630322eec39516a1174e1af847521061ccc2c5c76116d230b228fc47508e6251a26cc4cf187e17ec2608c0d06a611d471e8c188933019423a847116861262267c20b187101e61e9837f061e229403c849100791266238846f1695125e238846f177a2e7c5e243ef87de2d9a241ce6905ed082e10a8c3f0426082c1b28361179e30345fe8c07185a131403183bd82d60ef223ec31b05ed0fe601884c305c90fbe727871521390e862038ead1f4a078433883a112750fae3db820304310f261fc83eb13550f16436914919310ece0ee80011dae28ea1d7c1d7235104ae01e830e8233015c0e8876d0ede1ad4714812b034a13da034ca2b126e0ecc4c381d108fa0b0438786a900d2046451a80570f9e0eba08cc39900d328741d98987126e292c1e28a3503a211f4160870f0e821afc38586ef00d2213c3db8483144a0f241f78a470232294433682b111d629cc31041198766261c49b83c5146a0fbc52387b703a211f4160870f0e821c2c37780931e0211142238a49092e04648218a2301ae246a1f7c3b3130e11f41f790d2892f3f440348937109e102481a8a190fa22cb41788a3f06de0cdc79b43c9944a0ecc4c38069126e213c4e380f10792037440d80bb148e34b452484450b2e0acc2f3866d14aa05242b188e3194628fc5118a4d19320bc4404448394960ecc4c3847d0906271c07880dd1a5a0ab47968a5089070ecc4c3893714960f1451a81d108fa0b0438787410e161ad4155809314e60ecc4c38069126e065470e80d70c72291c2048a190fa229341788c99147d11f649b83b3130e0744034829508fa1c3c3b88a1d092e0a8c15289c714a2149433680a71f8e17a42768e830f62292c2ab80d30b92111433588b31de63bdc241447d8766261c3ef8a4c876709ac03443af872a28fa034c3af076624dc5268499149611f4034898703ba28ac527886d10e61ed4854870b07d2) (q (ReplayFast.packedGroup 6 0x74402b874883f319bc79940f389a203ca0f7c0390aae1cd42348e3a83873f042aa911a835719941d741a991f20b7a0d3c6450b2e21020ccc08f0075055619c86972061053e06080110032007c1ae88a7079903de06e82a31a5903060a780c104c20432060c61702aa08440608557033218641dc80f7055a08f400f850506dd065e1c28f808183030472d82ad0f99030630b80c1029f0ab481340c1818215e40aa82110c320dbc2ab8199029e3c5c1c9839506fe034c3b3414f82aa084430c836f055a18643088557047a46bc0a740c182aa084430c836f0c22182c2ab81ef034e065c060839b09220ab4328419782aa084430c836f0aae184430581ef032d069e30c821102aa0dbc2ab86110c1607bc0d38197847624ac00f8505032d069e0aa82110c320e4c1b785570afe155c0cc86190c2210241dc80f7029e0ab41e641558c22155c15682390c16132c0aa81c30afd05562ab82ad0472132c308802703de14c4328857f04d2021c0f1414f803e0d443ea84a502a9030629883490b55009e158802680cf0fa41464027804e43b423480ec804f3dcc0a7802704ca1b5c0d44027804e06740d3826d04c208cc26584a50946155c76380c100cd069604582e480cf38941368261014e2c2c053841b13663dcc1048201019e17a485d846906de052403d8ef50cae019c2438af5144e253444d88970205030671280a7033a26cc20d8a8b01820cd42f48f73041201ec307853502910306053841b08d22ccc18c8313209e03b2013c1ab033a09b4119855707763c7419b80c104c239c432b85e908c2029c0678f7303ee08842b182091212035c7a0802722a60fec358870b0dde093a013c0cf004e2a2c24387691d1a17e2013c0cf124625140d2919b004e2c020d2ca57148228bc49c852901320dec8a486b0804f1ac40138a830e0e06943198f1483570674136826104be029c48a8e5a8353082427e41a79f86067629282b10339068e0088eba833b19b40ce84690f61067613580930432141c10281691241000e0018f9c8313000c0d5417d80061a1a0a6c0030ef90436308860b0291030623091090f99022e02184d303f101e60c3818880e315f4053841e80df3d6c23d406d9666195459c406b89ba0c3a002c2670861000e0018c13000a01b2012c32f1e9d00160028c271866053419887170b922ed4194806b183e009403c406b866211d423983d3164e0e5420b4025969a1092002c06b004a00cc5da832708e611bc09083ff0ea61c6c17284c3000a085461c406b80060014035806d981a0014037814c804b000c002814d004a01b45f38be900df132c1968ba680db009419e8003000a01ae1b18c66804b000c002814d018215545ef80351d96022c0be802500da01ac08783db18ba061c4e14025800a00d400080c9086a0092035c005029a15547658035000611d4035807100de043403683db18a631348b68c7882fb07840ef89c281170014064819d011605f470a419d800a00040648035013a367a045c005011606dc1b5408b800a05342aa8ecb000200d408286cf01160452060c19d17bd01e60a6847108e6109438a8e330e8a0e9406080b117ca45bc1298078833b30cc5da8325097e11cc237802d05ca1c5438d87450ea60ffc08e800508e211cc60f83a501622f2a001c003000a069c10a819d0345069e0d4819d041a31a410581a6841b000c18d8c328347068c63a41a986b20012001c19d181a30cc25f847d000a000c1ac8c18834f147c621419d86c6001203cd07f17c500161068355033a01e45f981a9033a01e40028bed04b20c942e9407984b2069c002819d03522f3c31b8475072a01e41a285d313f22bec17b8b5480f3069c1ca825900f2001410681a9179e18dc23a847102e62ca457f8b61057e0bde0b2816718920c9465042bf83522f3c754871b0ec211c423784510d9a313a12cc399034d01e603c8357041901e60028bcf035200c4238846f195a329c65882bf1e8e0be2002c20d179e06a4018847108de30b4002825902ce11443ae87610e8a1c6c5a48ea905c20c5c1ab820d190a01e464d425987d208340ce81a9029a158c1ab8be317ea2ec41448bf2800b067412c8bf3179e06a423a847108e611bc0b384510eba1d943b087210d421c6c84e849505fe00147ae4259835212fc5e780310636120c172420d979e09640ce820c84b3069c22b81a708ea11c42ee41a788e211bc5ba8bcf029a158c318862b08de0964222835506ca11740d38b8105ee059430187c70e223d5c58541a7834e11bc50042f7833a2f3c0d4803117d613645fa42bf833a0afc5e7425984b20d1c6cf42bf97ea059c6564259834e06a416e814d0ac618c4315846f06de3c3c28785250f4e096415f8b9b163220f430042bf8c6e3c8c0a685630c6e18c4315846f163a1e6c30042598c6e11bc4988a0b0f3a27a20d3c19d034e0d9412c41a788e211bc0d3845f16e9069e6cf839303520b74238846f06de0dfc1a38b41063211c46cf846f068e2e4c1c98b4107220dfc1c18381033a410c0a685630c6e18d431583e9034e052c15f85b317290afe2cb85c504e60f9a0d3c3e908e2367c237897907262d040ce8195052a069c26b89bd162e015c4634259842606520d1c31b196106761d082bf0756035c0d482dd029a158c31881a3033a18ac23783a70aaa3b2c206844f0726) (ReplayFast.packedGroup 6 0x245b781d5136203f45c181230e4e16dc5c2810f0cbe2df411583f307322cd207ec9b100122dbc0ea8a0310aa2a82004c00901fe03f42fb81d5038a15f407885b71a7d03f607f8b8304ea1c2c35a87070cca00244d882b512d6075450181cb11ca23a45c287b7154203c42db826d054645fc0bb82df166a0ab4572814102da05f4040808301f603f433a87150f160b8428a877b1a9d03fe00480ff170a048e4d881d51406099c55080f10b6e2b0c151847d1a5a0ab457240ff8bee043c5be839903aa280c7ab870b0d6a26c44b58b3500ae099c5508ac301fe048a004c26b0011043e5c281d51e5a280a004c96b03aa280c0e58b830cca09d438787710e8200240d681e116fa043c5bb8f2d039e12145c283f7088a179c59a82270881043e09d8b7c80132e0c13a870f03aa280c0878b7d00123cb45c24009970619943b88b7d03aa280c0e783f700122cd209dc77103aa10ac501410f880e043c1ce8b84821f2a8408780d7170609d438586ef049a088406b81d5140625ac0e586c116ee099456186ed103a2b92087cb8304ea1c3c3b88665021e114c5be410f821e04ec4b583e91d6509d60ea8971140507560ea89b10b722df44b58b0d03ae09d45c2865f0696111424287750e2222e20eacb0d03aa2cd44b5805704ea0ff45c2427583aa2cd4053846716fa2e0c1fb8a8b161907560ea89b103ba01cc2dc8b7d04ea2e14586848321a60a541878ae51ee608247744275961a25ac0ea89b10b722df40ec834b088a197424287750e22204c55041d583aa0e645be41d592d60e4c5aa809908fe0474586866b100e1ed41d78a8b1706111403f83e91dee3dfc0ea83350f6e0bc413a836e86972c342dc8b7d0cd601cc0ee896b05ee0d2c1a68b7716aa054489a8099032201fc447434d85ee2e142dc8b7d0cd601cc4b5834b16ee3c4489a8ae500fe0a6c1d6434b970a25ac0ec8fe70eea1c447ec8aa0861f0a5c5504009961a0bdc5018b830cca25ac03480970a4a1ed454583af1cea111422483e907da01fc3878b7716de1d04004822706dd0bde2348378844f0e4c5aa833705ed002676f810f00020bac174886f0bde280c1a68227089a0c3c1838b85069600221d6cf2700d10de6039875e8013117484883ad1dbe1fcc0db85e707ca18f432680090c363dc419a412583b22244421812483ab09ac4d881d506f2132c2438b85088e2ddc81a858086f32c342438b8515423f6438787410ee225ac3d48fe716ee0e4c8968b55066e02641bc82f105fd120e1f4847f090643ec77b8487833a23f2241c07307d209ac7bc8b8307da2dba23ec141039a0a8c07f82230c5a0b1c313862910460a7223dc10d0565068e0d184bc88ef01cc0cc847688eb2b5469f4473920e01cc4ce427b87a609ea0fcc0a701e23e6c0fc447189a62342237c1c714bd119e3db8469033a39ea230c2ad1d910ff60bb83fc88b701cc3a7445780e61682229c1e1080e3d4a228c7cb037a03d4064806a889f00f41c78314800703fc001442b839a112483d43d19d1a0f4410e44298e6a01cc85e43df8266078a1d9c0731ec10ec64128a9e861f0bac1d88b2c84f70c3418784ad172109c620583b8847b25a463e892e83e3031c7e6807301e9033606681f0845f1dcc7c8821c8137067433684690b9a026c76c420580021fcc87a8428830f0ebc0bbc09700d103ae00f845281d307747a98892813b34f46948d2d1a5634cc138842a811f01cc0ee813b0766023c0c24073800203a4075812f040a060404e81771396061c09b85b903ba1edc10c807306be1a52102c187025e04dc07581dd0f6e3ebc049821907be0d74823820506de129486a4187845e00040ba81dd047a00f446d807501d603a404e8187031616e41cd832d0f6e0dba11ec00101d203ac117809d026e16e411e82ff073508f6158818b01d203ac117821304d6000404e8175030e04bc13281370b72057c08e82ab040e0e6c1b7831705d208f413d8cd91bb6343c014805b0d1e1a6c43e423d800208f476f842884f719cc2be811d03e20f840da827b1a2236b466d8dcd005240f46e7427b84f61e02221c093043110c60148794884b0dfc1b742af96fa2d4c8548b0a853b0a7415742578552095a105c3f304150ede32283b6875712c41d543b18b360ec2013c525004d103626585bc87ff1b8c25b43fb9db220521f7c5990b490f7e70e85848013146c00443cd859e266a1ddc15b08850ede31e84668757129c25a41a983521502117c133045d0e9e3e9918c874b13447af43a18b0e05320d3c1a70b990e4617286d920410e0640c81df08ca3afa1bdc2c71e12209a1b9c6dd049d0db68ad857486d704bc0998104841b083466980291a0d0d263ad8a1a83e307c41dd40cda252033214fc2d1032509e62eb8223053e09e2157c1411f5507be0f782ae867b0cac1b94193805212ec0c9433980820622192c36d084903be0d781bf1c3a03ba190c1db0d6e27a218dc10314b50c262c385d10aca19640a687c885ff0d4c19a42f9880a044a17bcf6500d100ce01990de85bf448c0788d2c8093012419083df11fd0afe0638fcc80d70e1c035428d8b9619ca068c0d1226d07ce0a4828103e509660f38f98849f0cfc19a423d876e10f211dc2b9056a0adc5594233812e02b47588f6482ab00bc0b38154842b3e6c1d4420d806200b465a420b8202)))) (q (q (ReplayFast.packedGroup 6 0x13f414a826b062e02cc161418d84d60774039809320c206340c7807305f615f488f418f83ba01cc049906105f606342be809f00e616441959096831b027c0ee80731e3e09943f7409f85ee16e40ee807302be027c135818d0afa0d8c1a98195031e09948ac8295062e0e6c1b883e9040e384c16187e70fca11b43d742c3954643f416f916b0b760b0c419418d813e0c5c2dc87b700e606641cd809313120dbc1ad837f0b39027e04f83170b720d7c1cd813102f60e1c576409f86ce0c5c13585b907360d7c20b8073031a04c404f839e877b01a47978afa86431adc0ed83bd06410fde09a817f03c50fce3938279950e00244a08a93159a29ea0f7c00b1b1904660678a95222a22c408c899883d71e4c3c6871d0cf613bc268827903de0b920e1c597100a07ac20481b714aa11040e143ed82ba10cc44343e58aa617c40b643d3866642221e8c81701c50f263fd803d06690ef60eb8930824714ac09140338a4200ca1daccab090234b21d6c4d501c503fe72487c08003000407f4159800205621cfc00108ed03ae00080ea873b00041ff409b8002026a1bdc001102101be000806e86f300042f641578002055a1b4c00110890d6e000835a86cb0004494435780020fea17ac00105e90d3600087d885170004145434b80021e22193c00110dd07ee00081fa802f000400b42b980021b8215bc0010cc50a7e0008550848b00044bf423f8002127a102c00111dd07ae00088ea839f00042c94189800214c208ac001022905b600084b681fb24ac27c40ef856e0622074c3e900e603a2071c0f10489000e15c8002816f151c2a5814c810b41ac846404583ce0a7a006cbef20fd002e00583611b35002e006800b1b2a33440228d2d0be63664195835f1b3a143c05b8d96808b00340228d9d01ae0d7c1b18d97032a21d40424045808a132c5d38d0501ae002c6ca8cd1088a059c0ca89f3017b0cac6cc40b78c462412022c35f1b2d00361af8cd106c6002c6ca832d1b1e01146cb850f016e00e417f83991b2202f46ce81530c4617ec5c3826b01de003205ecd0500ca334401481cf1af611cc33f8d92816f33446c78045059e365c1b18d0505d200a40058d95017a34b40ca887501fa048417f88371306364475384f3064e364c0428d9d0aaa12dc1028edf0769021628785630bf6188c503400d94321fda005c00b06c63412005cd9919a20d841a9833306be366c6c88d97097613cc006906f21ae129c6ce86230bf62ce41918d8f202e364c83985430e66002c3cb84e30ae100361b08d9b06a63644279806505a20d7c6cb833319a200a403f8d2d032a21d405b834b1b261a5c35680b920e60214071873700ae0144418800c816f366c6c88d05016e05b46cc40b7847e34146c8806500521cbc39886eb03d602dc6bd83b9077e0f4c6c7901b1b3108fe0218d5883d73644168867d03ce35620b6c4f300ca0b4425d802921061b0c1b8842102da034c6c78d7b008a13440f580b70d060f3436583bf047d0d2e279806505a200a4727907321061b0c6c98371084205b40698d8f1af601140f5916681fb03f4101c7b7043103f669681211b2e21d468280290a1a36440328203011203f434e8d930d5e1f3407180b71af50c9e03280b91f1e41ca187c85707350bee234875e85c31a241e487d684670cdc11941f1807207c216fcaa321fa12a42dd837b14fd091e1238b46855f073442c427b82d212f213cc4d109a6376213bc097013228ca13ac17b1151068e03981a284af361c1b08d7d06d2340c1ab8d8100ca12fc1b28d8504260ef46bd424d80e6092e1ef8574848f2bcc4ad8b45151a45e459d418982820622018c0310b5109163ee8d2c845710e4082422784be1892112c25b0f6a32aa111c327024227543a8840083df07bc662802919fd07be015802f197107b63de8dd483ab009c2be412580ae04920e7c03903dd07162308f6a828f13cc26882cf09761ddc02282cf1c9e19d41cf81470d85068631d82fa82fb17ec3ca415988d60d540ac4177a056457411b416d865e09ea0aac3bb08d504ee65f824719c1048e04b88b9075e0f44383410f8af60d0c2a9828e821b075c0e68932820f02642948e8b1e3500ce0198d2e81fb02e40aa40df855a3da202ac05508ce03f202acb0b12d201545718b8110961c1c37d86e901fa2a7c06f81dd00e6041c1348ac104f23eb409e8b7508be063a083c09301f9037e4d78a9f161625a402a8ae31702212c38386fb0e1e1aa437480fd02be075c4708009021a037c06c8107048a3fbc13b81a1200e02b40288224820f212c38586ef020e092a086c84b0e161bbc12481078446041a07ecb0b00aa2b8c5008a9f01fa041e1338ac081fb11f407e40ff91c6043202aca9f001225a4585866901fa047416487071d1a01a474f81f703da1c3c35f80ff140203c406e8d2d055a2e0412b8b750b7e099c1108a0100122c2c334811d153e0b2438786bf1702095c5ba80f101ba34b438586f5158239bc7bb8ed500a903fe3db800912d22c2c33480fd023a0b243838e8d00d23a7c0fb82ab088501560048b0b0cd225a408e82c90e1e1d042d382af16a6214c43d8c990976015207ec26b135d0026586896b02ee03fc5c182750e161bd4387800916de03f415a896b03aa280c0e582651586041c7bb8189044205040a18ae5103a2dda07fc26b01fb) (q (ReplayFast.packedGroup 6 0x10bc0954189a08a126a0bfc1bf044d05ee3088758824f02ec000866d0662064c1bd40db8e0e1bec38786a90eb63d5406d8f3a82030fd40808217079e42bc09340a588ca03b2018c3f90e321e3c38f86a10e2a391c260873f006240848118ffb014a14ca0b8c32b09a6010c4da84ee82df0e0c894416789ce23720b1c2071a51051600088f682870fc42c841419202336a09fc2610a1504964af8e5a8177000405d412382fe09ea07cc0750b8500be0b3802f204503de7de806881cf101c79940db89ea018c014805b0cf21a2c3478e470eee0a8411681fe81771edc47b40b59a26345c67d8cb5067a3402056d0d300a902a6000866d01c101e600087b704ce188c49e844519220fa405490ff02c602b400082670f6e13b42f285e90c3a09ac1d4807902d23daa056c0010f6e02a4133893d192243fc1f48623088a187410a8162815300043db893d1922119c133861d042a00043db826b09da17a423383ad127a32441f482670971008e3348122800302a42a485770af219b40c4806900461114056893b0002253c57d8999012e02d43518739077a0bc405d8aef04162c1c202864e81770e6405640b5929e13dc1cc8aee800306740118445015a24ec0e485790aee06243db80a90cda18840608295001201a432680010cd20b1c3838e8d016a24bc4b0891f1ec607dc2e48493035a06bc5588263129611f44a440b5833a008c22280ad1276072407887b7015219b43108295016a01a40048669058e1c1c7468e9f012e11142d385f7010e1b4434c9007097601fc0b38ffb06de0b8c18e81ea816b02b42bc857703121edc054866d004611143108295001206744fc8acd02e102b62bc857703121edc054866d004611143108295001201a42938001033a158c2fb832100aa199c05a80bb058e1b4434c892f0e1e1c1c25d8097200e1aa474680ad0862087205dc29508923c2c6248f3b0e1e1c1c25d87411d1a02dc4b08f6501b63d8a05bcf0b0e161bbc04b900702ce094205ac5770af2002402a86670046111403481890f6e06742fb894f23262bec07c8eff19320cdc17888e7016a070c6558999024a2bba011c5770af2002403481890a4e06742d385f701ee008c19080551e7e260407c81451df63b1457d8eff193212ec279907d1e72145a011c17b01ee15dc2bc800900d2062405b894f15f6072c04b802301561af4351814102861ce45678b091dfe116418f40238aee15e405b894f03122bec0bd81cb00d21edc03f80231332118c1cc808715de0dbc02b8232816f05ec07b85770af200240348189033a0734785870f0e0e1afc74680b712c23d8c0fb802301e21274696816f1dba030409e8ab1129502de0bd80f70aee15e40048f0b0e1e1afc03480e70312149c0008563016e3fac0118adf0176269a05bcf0b0e0e3a3474f81e90ee6025c0e6870f0d7e04fc3a086a90e2219a442991a30f9e3bfc64c8c4909ea020c04082d1031a0f34117858d0bb608a405b854e82f703dc2bb8579001206240ce892f13ce27e47808acd140205c61cc89f281ef00240348001033a0a5407b892f106e20ec4f381d7052e19a40818feb1401040e081848481ef0a54004806900020674151889f0902228c4a78feb07460152000c0a9033a19b44e78a7b00020a5414c8a6d0f6e18842228feb153e21ac433894100d20e8c004400194f606744e781cd128202a42bb85790cda17dc07b87b7153e00247808f0b088a112438787070e1a188454e87411d1a1e7c0b881490002149c549918d043e01a477f84bb01b63a7a0b8c597220a073a07bc399072a09e2054c19d0c12182c2f486070bce03dc4e7894114da2a7453d829904d22a7c49d80f1131e0024696866902f61c3c354870502e2059c1cc8a8700ae02a20b8c299028205c4790807f066e021c1b7426981ee29ec0ce89cf0bd229b414c85e7153a25042248f0081ef17a40ce80f703b70a5c24040f7833a076c19080f70df61c1c38087710bce002402a8f09129e464c77941db81ee1bec38385e90c1618240ce893b0392076c00482971e1103de2bc85e50bce17a430586090b9e067433680f705be24ec07881db052e34b4157829d0622088413485c9092606bc1bc4269a296265207bc5e90c16067413480f703b703c41da40f7833a09a407881db08fe179c2f4860b0b9e19ac14b8d2d055e0a7418882c721a60884387877105ee10ac07b89ac85ef06743cc912113ad0abe4cb80dd13b909a62f385e90b9e06741578481159e0a741348ab485bf2c2c5ba8ae30dfe28047d68ac104d203c407b89ae855f0674304893b0642179c2f485cf04d2002402a8667230a1c3c38387710df60abc4e7912715390abe19082970cce121433382af053a2afc22489d6855f27748938ae0853b0a747d689fe852f0a5c15189dc82f7273c1578a6c82f305e40bd836e836306c41b642c3895e07ba12bc1b9089d083e060820e843704e4245406b837e01aa0c9c7b721e103ae00980ea80f3149403c41918a4a39f20c7c2571b1106360f3819281e70c8c079406b809601aa085c957166621cc57740e984d602cc04f845b08d216e4074821a816709ac22d84690b7219cc22d845f00e63de423483b302160d7c75c87bb06e5027e135818d013e0c5c2dc82950bfa0b0a04fc0b3013e07740398ea706ce0642059c09f031a16e40398ea71ef2) (ReplayFast.packedGroup 6 0x359c6d48dd305123752055c1371f9a030c239815107a5009e09b8f9b0322285438b85c90156009c12a41919f3604dc0da801f00f206442d8826c836b3e6c04981b50f6e08640fb83e9001201a424481cb9162008c0888b0a836b1edc1f481b4838720647df8af2836b00fc10c81f7001201a40da88c31d7e077c1d88111116106d60048d971b3636742fd8b11004625ba0d7c2ad08ba46aa0d5c3930141068e1c391128313357416d4173861e12cc217856681cf0cc4073416b80e604d441a410780122c444b78b590cd2041a028c5b9003e01440b582c28297046c005814b003e16e42be816b807e0b3444184e9142227ac1548b208297002c0a5835f0f6e188c04f872682970c5c08d800b028a00fc1f484cb0afe155c46780f981f221220a2c4cb1f8600fc2068f831e520d34449410f98ee043a08dc00b0236007c039872682370c5c03980390be604cc214824d007e20d41c3891c817b02f466840598012007c01f88ed00b2103c5778b39133e074c1528df11b36149c2844059803e0fa401f83991672267c59b86b915dd004e199848905ba007c2098405002605440a58f4f05de07241ca8e0d00b20024393891900d21b440a24059882600fc00f872703de0164284912480b31f740b58d3880270d8c248848f06c20ccc0a5841302a2384c20285a7007e007c007801100260e541a982ed078202843298267023620bc08283a9223e23b484b9103224a0a0c25d80590c8e09dc3e182d482d72ce43ee82bc8297104c0a8848909220d8c830833b068a052c0b5841302a21014199848f007e007c1ca82ed07821c8c13391250fd505ae24483631312410c027809682a31224248836301e200e41ca81a2829b1edc07341478d922bba0a2c94f13322c1c1058afa825700fc1f89096822b0d7c19a41118dee296a081ca151195040601e831481f313a400440f7817219e2077c57d0751039e212839a81bf425c88f832b0b21036e0048b0f12da0f145ab40ab803e103c2be4099803e104c2be409783be0912041c3470735014e1c680f880a3007c2be40419cb6255479e403f94f600fc1cc8040807f2504020801f0012014404185b9072a014c4c6803f1599014e02080531546020c17c839501b601444a0809705360264105855d14dd0266020855d14d5025e0208941001201443348057072a2b344ae870f0d520d22041c0970082007c1f9405180a2025c54240518082007c00486691282075c294809900a214f43d187a50d521c44055895d00fe0a541c0881680a3020c4c5885f10c2010400f8a9100a60024334894100a22574054881680a30264294866903ae0ad438787070e1a1aa43a0879f0f9e0df45c6805109a2144c2888f5f09de17443c1814d0e42163417e40838082007c54880531546250400481d7023a16e449d89cd102e11147ab83a70e1e144c35487411d0a0e540418a850a5202643e7837d0f7e3122029c9410012075c020801f012e036c06f885f150a14a404c8053023a16e44e688171eae312442981110e1e020c04086a90e0a1d043e78f1b06fa414c3458e4f028e112c47840539282025c06f8a8501320024294885f10c2036c33481d7056a262c436887b07860f146f881ab0e161c3c383805300a2139427085110e961d0478d80650202406c37582d907421de206fc097001225041658a9281b7025c4a080090082007c59c82cb153102a62ae8818807f157401f4097872a01064a08a7b153e00240348041154a00544364041801201a42958a7b153e07640548aa3050a461c5438041139e115c0da8872808302a4551800900d22a7c0ec886710d629ec333804101b60a64536809702d6040a04bc0970cce0eba06dc52b03b2461c40380971e12334434c87f10086138427280db1f7901060348009153e14ac0ec80a91546461c53d8807012e219c4358295055a3c2434c8a6d0e1e138427280ef1f7a203402080da815329ec54f807908ce0a544e78f01153e1edc7968449154a02a454e40cd86024702053c45f02a20654048c43d08e60dba046c1f701ed021e2db849d1956008c0344075872e0e7200fc4630a4a007c3fe808d1fd60e541cc8079014e01d413284d50a5901d604680870a4a007c3fe80df043201fc33780e7138a01d41f48563072a01e40538091019a2c3c48684790e59033633480cd121a16ec4928971124d03364b68a43075d0246048810d1706140c541870f0b121aa45298f5512e502465188b1312a62c0c58f809710160bcc2c486a6811b007c4e28075092214947b7866f0ffa3fac1ca839900f2029c20e812b011a024408a80cd07ce0d2c2e1801b056e407a095c0870a4a007c3fe821901bf05cc104836e80eb19bc799801f0a4a18842f185e51ede1ff47f583950732021c053807502da0eb44bb830d063101d600f89c500f2047a00fc213003e051400f8491081e101404383950002295410884cd06de04ac1ab401f873219bc03a8395003e124416280c10c3617a4328401f80ea09b400f80df0249007e06f8075010e19bc24981af04da0e540c48ed9192a098c0f9801f0ab20d020c4c0a703f201d40438d2504da0e540c483190fba34da03ac66f1e66070c30d880f072a021c1a0842d085e01d40fe41c3872a19bc073826522f605ea0d6ca2d033b37fc5514193864a35920c6cccd1aaa35dc1928d6c8257))) (q (q (ReplayFast.packedGroup 6 0x1bc1368253004e080c0fb8355121638f4488806880df04ec3dc83a9023a09947378ead078e20ac0b28ff91a5d00f61088017066a00fc01e808100021864060806f04da081c8908001003e26cc6e48dc51a6e343c6d087e31ae501be10380010c2209947c18ea7023a007c06086190ac600ec14a82f1062e2ac4034853508f6071c3ac83dd07b20c1c066806f0012011411e9193078a02dc4fc4081807a005c15980a101120204159803d103a0e641ba40a1869e00f2040c2b3007a005c1a7808101130a0404282670af902162ab826d22de20b42a4801b1bf5020601e834f056620741cc8084807b011c01e8081003e17dc00b8033062e00fc10382ad00be08843e68089088a089465f8d3d1a7e34bc0188d288113007c093826d00ce37246e28dcb1b421cfc6b94081807a005c0198335062e00fc13280810c260222010c0211acd02262fb8207055a017c11c82e7096214d2040c265007a005c01f8ed90bee00cc19a8317040e0ab402f8e6f047208dc75684ad00361c4a02fcadb11da45d43f3403d808e005c266803b066a00fc10382b304de00bc040827f050202ac1cc81e3007a017c1338e6f02b1017e19a827f007a0a04137804700660c5c136867304a61ffc11a86b3049e0b5c050816d04ae017c27883bf031a3adc36f86db0d3e1c743aa8e37011222fc0538da101ba14bc20040ab807e005c10382b30102011c137802f0732078c02987ff1256021627c812c80a70cd4029836e8103011c137802f04ca39bc04080f302a9020608e831712560e6403ac4f9008b336c6b08ff91b4500be56d88ed0cee1f9a00bc3630102002c02284cb005e00fc101808501561bcc00b8001039a09b200bc4cb01560d0c2be90f513b220742e38075002d021603084cb01760004136832d1cb618fc7b7800b1c26137c04283eb075605b2042c01f0bee07dc03486ff13a6411c4d98dc91a1e04446da838b010902ee005806106863fd41968049016b0e6427c4081808a00bc103835f065a01840248081000218441c98136810301842658081016a039a024ccdb1ac2371469c8dbd009236b205ac4cb072e19c41e0408185ea06dc07b404586be011404040b193661642022c35f0089011e05a8d0e808b0844103802f007e01141cc832d008e02c413380bb1cde039c096c2251a7102c670988cb016217dc4d98dc91b8a34dc687897b1ae502c61598439050204b44d984f91b89016e26d8dc6808b384c465831711da164484b87af0fce02c413782b30bee074c0d0832d033500be01f804509963a9c135802f0016043c7e18ec903b500be022806109963a9c135811d062e08441038ea11f8a039407b86111c26018418b832d026e0dc4017805b19b104de26584fa80b7332c66a8ccf0606335a017cd5d00b61a2c34787210d3642046d68d311ade00bc68440f79d560aca022c35f008903ce78f81e1026d03967098cdd1a76358c6bb8d131b7e079c021806305a603da058c063212e164488f81ff0dbe1b6c19687290d2619ec0dd9102808b09ac132803f008a020600586230e4d011608e8211040e064c2fb801f055a3b640e98e6f047208dc756853f0162076418b832d06a602046e48d5f19b2343c0228db48103384c05a83c712ca108c04080e505a63574079867903d235ba0eccdc713220f1a0e9ce131196447c4768591212e1f9c3d7832d220640f43ca84551a7d064e0c98e6f03a20e640738cdb1ac2371469c833d1b9d07466e889910fea281a0c9c2b31d4e447c84b817d0b7e13e40c98d84839f086c2b4828d0bd50736030857d003e019a0e5c52f1b41070602e82db01460ce20dacd3f0bf634e20cec2c3001636640f78d5902a6083423840bd817a06746ac41ab801224b401189e483070cb41a98dab1b6a0b3c0c1419d83de3fe4668419b9196136c090819b033a34ac69f8d3103d213d42a282cf0749069e66e8cd90b5e33820d0c4db024207020cecd731af234a43de8d68833737240c781ed1a79064e6e28dcf0f7a34e20c8c7cb099206aa0c0c5c7078105f600f81a11e6505ce2e485350ac105ae1cb8574800b2004002801b034d04de1cb848d105d04d611b8c5904710416098915902720414355832f076e00f420b8135051a0ab41c386fc826b159c1c781488233129c177800f072a100a086c19d0b6e127465589250fb9004e0cb801281cf0acc7fa84f88187042c00440bf8012046402a40ab9f8601e485a40a79a9a350c83f8cc280e701a40e5800880c3103400084a080330b0462b810c8023004400c8201114d00963db895b00122bcc0118a38800701840398025026e03c4001841907ae06041c3839a80e70cc40014025804a000c03087b70662039c1cd8387012603c409a861480c3000c198800300c201cc21a81690922123c3db802501260e542e1817280c3000c21a80f1080e1752012c003065e37cc2518025086a066a012c35f00060cbc1b081f1007200941b1803f06a6311c1c3816b02c203c41fb8b23014e237c445851d0ade015c3244003826e000c07840279b4e064c6e84003815604dc01382b1142a057c1098ef1040e08441f480d715da08340018cb519be336c6708cd30e7e3332001c5d9018635740a882e520b60b6c38f86a1000634040458d128007074405f88c5014601846bb8d5500060c920a8cd6d1b46369c0be8d068187) (ReplayFast.packedGroup 6 0xc401d820d005e169c013809b1eda0e4c0598399066a057c26687a9000e01541f7863d007a0c141838327040a034c72d82b9227205dc0df9043030a09f41aa807c807b0ee401ac58f0fee1ed415284450ab61f8401040078b22425c0038ada805f0834059826d005e413c01a811f03aa448475c4035a09e05a413682531eda0e6418b84cd00fe0b94019806706ca0c14890832701a500be01782fb0af900be059826d04a608347b6839307320cd41788317099a01fc06d8641005e00cc03389b701a60c1419340339b8e33640458d5e805f448405840279b8e357c2388da0801b0cb40064023a16a002c05788c2801b004401f83990166003404d82e905d60e4c01190bd0302413c10287a90246002c14788c280470e4c00883990166003404d82e9030204540089043007e02cc4c4804f073200344028195052a384c17f809b0b4e0ba4175815f0e86011c14f80230092002402a877f0c92196c0f2855b015a39e406c889f1aba060a011c8cb112a04ac0a1911f220623b43df87f7024206d2006c0cf04da0cb4129831705fe04547d389b31846343c6e38dc919b2357c6d5838b1b8a36d40148d5d20fe079c0068605059e240c06a80650daa028c29b85390b121a4c342868320e223c407d83ca802f016c0724011802e0044013821100060d8c0198f6d07d20c5c0178023197e349c69d81a51a5d00be0018033062e007c3938020804f005c008836300060c5c1088027142a099401f80331eda082408b81db0041009e00880170422000c1b180331eda0c5c010809d0e4d00866cc802703dd005e010801100060c5c00b8031005e16dc655849d011a0862018cf6d1c2632fc6938d3d1a7633ec697808b07f100be008802107d2104410c81f700e5008618b801107d2000c0108221040e005c018802f0732008a018ce13197e349c69e8d3b19f634bc6948031051100be010801104e204e400b826522b207f401782ad071208dc309816f06dd00be208811d062e0acc1dd84f908d60112011c25b093a16dc4398caa804300fc00880170042081c0018e13062e008c2e4802f003e0952017c0031c262854011c7af15b623b43f3805f07f217dc38a82b31c8e4252010c265002210542058017007e000c7098317040e00842fb805f02f60e4c8bd40218006226415987af04de00ba00bc3330023004400b803507320e4c12540178022005c010805d003e0f7c01180f1018e167c19a8265021239bc2568ead040601dc01e836a80470044078801100ba007c1ef801700a60084097820303ee0d7401f8079062e3db410685f700de3e0c304860f04ca0cd41788f6b00d214d44898911004616b2037c68111be090c0d2801880bb0044078805d0022031c2cf8021066a04cc1358265021239bc7d484ad0962157c7568439079214d4339814880bb00440788053002e09ac2be805d0339014e00880f100de00440108017025e04cc132820300a61f6a037c021002e080c037895106dd01be3d0836e80430d7c010405d86863b444ba4021802200e42148017002200fc078813304d6008431184c9106a3e0c0dc81c48043002c1a1857d1da202d43a640178022005c07840199ac600846af4017810a004400b801f07be006402e81b9035e06f202ec36b05ae06c200cc085066a005c14a801101ae00fc2648087018a01742b1861104a21bc437787410e16006403782ad02b901be1358f8304ca0bc40ad853508f61d641ec80cd077901760088087018a04f4264826504d60474042833505e23db400b801f06420c5c1568069047605742f380a10876002403789510a56036c0d381cb038201747fc86e50ee5028621b836e810f0214008805306d5021600b80110072007c1ef81bd0322004200bc011002e03c203fccd31b4236946ad852f01a901d66e68da30d8e358200bc2b3002204cc1328017018e160c737827f0b3e12b41b58ead03e20cd401ec2d70201005e15982070b7e005c1cc846b007901be65a8d011ff2341a01ec11d062e01d200bc26b002215f415982070b7e04cc08e832d002e13e42358dcd1a22373c66d8dc5107236b200bc03902d5004601f803d002201fc037801f00f2005c13680a1003e01e41368209010e021469b40a18de6448421389b922a619a40c3401780de004401e8265002e0824107809d86ce188a00bc06f002200f400b803f04121e14379811d0bee00cc18b8359013a03fc05e8241031d01be008803d007e082403780870e4e34b2042c88d00cd01be132826b1e3e3a9c077806f03c215f41b387271256365c0a985a280df032c148402799a206946ac4011807a005c013806f003e00440f18079003e0cd401f820300d207dc042855702fe053c04482d70b8502261158746810b022437940818e72253c64c8afa8023099401e806f00f2009c00b833505e200fc101806903ee24440408557204e39bc2f483eb002214d4042860f0f0e008e066800915f6008c4b0408592563bd41b740819d4e04743798ec903b602f2037c027007a005c19a806f040602041cc81e30142099c0428287204d02860bf87ad04da19cc29a864b117604fa040c03d002e00fc3c288cf00de0204013408984da448421389b91f7a454a040c033062e15f42d3808708e2349a037c34f004f005c01e833505e23db418b803f008e067409d87270bee007c03c8623127a)) (q (ReplayFast.packedGroup 6 0x1e4008872705850046000800d00f2004400383d0801b00040088007007e003400b801f03c6107c00c826d0352233400980610eae1bcc2ab825f06c601ac0444017807e001c0088001001a005c00cc2c3000606a42f981b3048621dc1958884802f003416182cd002e285442e813b1106015c27482a6802f0b0c0d480130996043c0db82f480270b0c09d888306561ee2006c00901c6207c094801f00d206ac1518005929a225c44d8af322aa0c6a000c01101e20044003803f002e0064009800107d202fa000c267001a19b40008004801b0acc103801b0b7e208427c800c803700ec0d44013807e005c00c8007003e0acc103801b0b9210140098aed0a76065c2844013880a17242b980130a11006e338801f0352233400d8f4f21ea276447980610996003c1f28557052622bc420401b8ce2001200cc011000e006400f841f1376043469b4019807e00441368253002e0a540038211056615f4137806900360fa40868cbf1a7a34ec6938cfb0032058a00dc1c901be088400e82c11956006c69d401d8e161c34377879f049206b42db401b997e0cac69b4005919a001406f4019a0fe13d471a8eb6802f004400380170b4e1f7469e8d3b0032007c336800101c2059a00cc7dd001212ec10882b3167233ec13781630a223adc36d867b09de134c6934017800e004413682530fba32fc69e8d3b1a4e41fc25d86d30f1e00542fb8ffb02c500562be8474802300640088003002a046c0d4401584d6001c01f801900220054099811d00d206ac00b8f6d00360a8c577401b99a207bc4388d58802f002c01c8835025210a44344015902e15f430f40118032001c01f8011002a09ac00b8aed058606a41cd8387082e219418581fd02ae076a00bc26b00a1005600a8007001200bc0038015007e00640088f6d1d4e009c00b4015807e001c00c8011003e205c6968019000e007c40b8cd100563db401040118022002c00a800900360fa41b1821903ee01a40d582a3129a0444579401b8016207c03c801500d206ac0a282a30f721b9c5794019800e0064001812f0266006c0d488cd0072114200dc26b000e006409784c90422000c08e801b1eda083400e8031055a00cc449804107c23e94075803d20220fb43228ea100690106099814d11ea183419f81a3037a06bc1b5403d87c23e94075863d0c9a038412e40339b4200cc172401d8422007c15982070afa2b541378dd51b5235e41c88d168037001c00c8133025e000c01c8835085203d40dc801b003a1144075401d8012224c085401b80060d7c0be401984d60064003803f04ca006c0d48aed0262007420b839b07aa0e141bf83870422073c1b7401d95da06a42298099091e065c29d819f0d561e1a00dc01904ca001c01f801b007a007415681350082018426586111f0611bc1b48172803b0994022801d020a24ac27c8140808b15f4020c3e901f2447a01ec8cd007a01042658f4f0c22182c08f8f8303f617d2020c0df055a04d201ec57d01be00ee00e80fd0019006e00c8265000e00fc00f8453042215f400d9159006e247200dc45303c2007c2be801b03fa025401d835f001208842be892b03a213a4587896d16f22dc45028ac503ae08c201dc91d070e1be200dcea7119a037c2da84ad02110066135801b000e002401780070036047400c8f6d00623a9c013403581061102018c57d15aa33846d488711acd006e00c8007003e0844103826b056609bc2be8ad51baa36a46bc86771a2d00661358019000e002400d802f87d2042a00dc01904ca3a9c003801b004f0e6c78b8166803701b42be8ad51b9e00744104019800e007c10882b3040e09ac709826f0afa2b5469f8dd51af2345c833835f08a9005e0038817002e07bc0168cd0802f001c40b8020802b007c40b801184d6052a006cdc519b60cac6e64007800e024c0084007801a005401f800700060fa4008833107320bec50a80170b4e102400c8221001201544588a5b15161db458386f504ce3ddc55a40198a32447a00bc00304da095420d87ed0082117c3e682ab0329005601f8011000e000c17d8a15001a232c2dc828d03ba047418b8331072600548308650802b425c0c48ada801b0ccc003c0110126003401f80110166001c827802f0136005487a8eb90ac60cd41c9914301ae0e6406782f1002e44e400c84450012015474e87b501021da200cc0cf1c3a0a5412886f10dde01a43a0870b1e5e0b0457d40178b8e276400883db0aaa0324808823f01a23eec0488e0d04e500560178335072602cc827914302d2026c1068f6d0732033c17884cd0b9a195c00a8305064e005c06988b300120154258835106de11143da894f23162bea00bc4cd073202cc7b6820d005e026c00a8305064e0cd41c9904f2286173418b85a702be005c0c5836f00f60cdc03a801b004e11c46b28d670bf60062013cdd10fea041a00dc1511b51005e0ce8e19118500563d4904f062e169c0138eb9095a3b2c01a8054800f00fc18b800d00620834008802f0b4e009c7b68007077e00541118cdd08e2332a00accd31b4a05c46ad4007807e0044006802f000e026c87a8563062e08342d380271eda0e4c0598399066a0bc477b858f0fee3ae433482c9054a006c026804b0e1e1c2483187410f5601540108035040e05e42e78017066e01a4300853706ee00544b04007862e) (ReplayFast.packedGroup 5 0x7b7000e00fc000800d001e001400480030586002c20f85c9110604ec076832906be21fa005c003014900260038009000a0fa40858007007e0014007800d0002002c24480030b92007c59c80111b2e13ac02c400b803e003c000800700290016002800f001a0004003803f035223340058467002e004c2658022801700140d4800f001a0004003803f0016148c2be89bb00260afc43c400b8352007c0ef857d0026024c01c885b02c100160038001000a119c59c800f001a00fc00d800b1eda00642228093041a00cc01287b5028d006601f8007001a003c002800108ce2ce400d800b1eda024c0a6820d1c3a2864170803280170064005401b800a044c0004019854a2bba002c007001e0034000803f003201a40028f6d137633646d0802d00650016004800b0a46206459c82a50009006600f80158afa2b540548d9c8023007c59c847f054a024c0e1400f801a0004003803f0022005400783e90006172400c8aed0a7602fc2e5800303be101424481970422067c34640198022003c01f83e9002a0004003800d017e0d8c2e48003080a15cc244833b04ce4562007c0150002001c008800d007e06a4466801706be003a00bc169209e37cc01c84730b2a128c15c8312801f0aac10888cd0352119c82180170b8e132c7a790f513b20184007828b0625005e13381a9026a037a00ac007001200540178015000e0004008800d0422005c22288dc802f119c00b836f010624d200bc467002e05a48278175007211cc2f986c50f52457421f8018802f2624821846706a6005c2e0806107c609d400cc2e10a3a371200bc4670f5244b449a401580220054202803f00060004003821105560d1423382670fd50056000811300230034000815f000e09b40088211040e0aac20f8253024a268c66c8dc71abe343c6b9804303ea00a483286d48023001c000800d0022005400181df003e09b410882ab068a0b1420e80d304c2097c1f3801703321cac81486510616025a00bc00303be119419d868d1052046200ac1a9119a09b41558125006d0046006803f04da0004003801105620aac20f8b39019e094c09289a319b2371c6e48d5f048e12ec06a8a8b0ad61c0c5784011800e0024006826d04a6000400f8b390422081c008806907d2000c08182bb0a56384c1a2807115aa0b1406980151ba633846b38dd51a2e35e46e180d50a22018c16980b906120962008c01f001a09b40008007055604942be8ad51a4a372a006c00d0002027c00385b90022023a006c26b00020ac40038001013e16e4006801187d2030a006c2110afa03a2000c001001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25030 : (runProg 6 (evenMask 217) (s25030,get4 s25030 0) p25030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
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
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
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
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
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
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h18 h42 h82 h84 h86 h88 h90 h92 h102 h104 h106
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25030 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4032 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z1057 86),(R (R Z5174 u42 42) u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2266 u42 42),(R (R Z6182 u18 18) u82 82),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3199,(R Z7788 u116 116),Z3199,Z3199⟩⟩,⟨⟨Z249,Z4452,Z249,Z249⟩,⟨Z1480,(R (R (R Z5539 u90 90) u96 96) u120 120),Z1480,Z1480⟩,⟨(R Z2475 u40 40),Z6587,(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3324⟩,⟨⟨(R u15 Z519 15),Z4702,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1796,(R Z5728 u96 96),Z1796,Z1796⟩,⟨(R u113 Z2732 113),(R (R (R Z6901 u18 18) u82 82) u83 83),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3595⟩,⟨⟨Z710,(R Z4910 u96 96),Z710,Z710⟩,⟨(R u104 Z2006 104),(R (R Z5849 u42 42) u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7219 u18 18) u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4112 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1235,(R (R (R Z5428 u87 87) u90 90) u120 120),Z1235,Z1235⟩,⟨Z2295,(R (R Z6212 u18 18) u82 82),Z2295,Z2295⟩,Z3227⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (R Z4526 u42 42) u96 96) u106 106),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1510,(R (R (R (R Z5569 u42 42) u90 90) u106 106) u120 120),Z1510,Z1510⟩,⟨(R u49 Z2524 49),Z6675,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3380⟩,⟨⟨Z580,(R Z4745 u72 72),Z580,Z580⟩,⟨Z1827,(R (R Z5751 u96 96) u120 120),Z1827,Z1827⟩,⟨(R u86 Z2797 86),Z6991,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3642⟩,⟨⟨(R u15 Z732 15),Z5015,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2102,(R (R Z5886 u18 18) u82 82),Z2102,Z2102⟩,⟨(R u127 Z3062 127),(R (R Z7252 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4174,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1294,(R Z5484 u87 87),Z1294,Z1294⟩,⟨Z2345,(R (R Z6232 u18 18) u82 82),Z2345,Z2345⟩,(R u127 Z3251 127)⟩,⟨⟨(R u1 Z426 1),Z4582,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R Z5634 u42 42) u106 106),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u49 Z2546 49),(R Z6737 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3458⟩,⟨⟨(R u15 Z621 15),(R (R (R (R Z4819 u42 42) u72 72) u90 90) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1894 u38 38),Z5779,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2914 49),(R Z7057 u83 83),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3686⟩,⟨⟨(R u79 Z752 79),Z5052,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2191,(R Z6008 u68 68),Z2191,Z2191⟩,⟨(R u92 Z3101 92),(R (R Z7281 u18 18) u82 82),(R u92 Z3101 92),(R u92 Z3101 92)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4383 u90 90),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u92 Z1371 92),(R (R Z5510 u90 90) u96 96),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2384,(R Z6522 u116 116),Z2384,Z2384⟩,(R u63 Z3269 63)⟩,⟨⟨Z476,(R (R Z4659 u42 42) u106 106),Z476,Z476⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5688 u42 42) u106 106),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2652,(R (R (R Z6763 u18 18) u68 68) u82 82),Z2652,Z2652⟩,Z3525⟩,⟨⟨Z680,(R (R (R Z4876 u42 42) u72 72) u106 106),Z680,Z680⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5829 u120 120),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2958 113),(R (R (R Z7184 u18 18) u82 82) u83 83),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3746⟩,⟨⟨(R u79 Z791 79),(R Z5135 u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2237,(R (R Z6104 u18 18) u82 82),Z2237,Z2237⟩,⟨(R u63 Z3140 63),Z7443,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4046 u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5185,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2276,(R (R Z6192 u18 18) u82 82),Z2276,Z2276⟩,⟨Z3209,(R Z7834 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4470 u96 96),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1492,(R Z5545 u90 90),Z1492,Z1492⟩,⟨(R u104 Z2491 104),Z6600,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3328⟩,⟨⟨(R u79 Z539 79),(R Z4712 u120 120),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1808,(R (R (R Z5733 u42 42) u96 96) u106 106),Z1808,Z1808⟩,⟨(R u113 Z2743 113),(R (R Z6908 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3615⟩,⟨⟨Z715,(R Z4962 u87 87),Z715,Z715⟩,⟨(R u104 Z2013 104),Z5853,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z3024 63),(R (R Z7225 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4134 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1242,(R (R Z5456 u87 87) u96 96),Z1242,Z1242⟩,⟨Z2304,(R (R Z6216 u18 18) u82 82),Z2304,Z2304⟩,(R u63 Z3233 63)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4534 u96 96),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1519,(R (R Z5574 u90 90) u120 120),Z1519,Z1519⟩,⟨(R u113 Z2529 113),Z6684,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3397⟩,⟨⟨(R Z589 u28 28),(R (R Z4754 u72 72) u90 90),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1834,Z5763,Z1834,Z1834⟩,⟨(R u63 Z2814 63),(R (R Z7038 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3649⟩,⟨⟨(R u15 Z739 15),Z5032,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z2108 u42 42),Z5930,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3073,(R (R Z7256 u18 18) u82 82),Z3073,Z3073⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4186,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1309 u18 18) u28 28),(R (R (R Z5489 u42 42) u87 87) u106 106),(R (R Z1309 u18 18) u28 28),(R (R Z1309 u18 18) u28 28)⟩,⟨Z2352,(R Z6276 u83 83),Z2352,Z2352⟩,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z441 65),Z4630,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5640 u120 120),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2573 113),(R (R Z6745 u68 68) u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3464⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4831 u42 42) u72 72) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u102 Z1900 102),(R Z5786 u120 120),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2927 49),(R Z7125 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3716⟩,⟨⟨(R u15 Z759 15),(R Z5103 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2198,(R (R Z6019 u68 68) u116 116),Z2198,Z2198⟩,⟨(R u92 Z3113 92),(R (R Z7285 u18 18) u82 82),(R u92 Z3113 92),(R u92 Z3113 92)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z4394 u42 42) u90 90) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u92 Z1430 92),(R Z5522 u90 90),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u102 Z2394 102),Z6539,(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u63 Z3273 63)⟩,⟨⟨Z486,(R (R (R Z4663 u42 42) u106 106) u120 120),Z486,Z486⟩,⟨(R u102 Z1750 102),Z5698,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2664,(R Z6835 u68 68),Z2664,Z2664⟩,Z3553⟩,⟨⟨Z690,(R (R (R Z4885 u42 42) u72 72) u106 106),Z690,Z690⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5837,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2972,(R (R Z7189 u18 18) u82 82),Z2972,Z2972⟩,Z3758⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5144 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2242,Z6135,Z2242,Z2242⟩,⟨(R u127 Z3154 127),Z7693,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z3978 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4090,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5191 u120 120),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2286,(R (R Z6198 u18 18) u82 82),Z2286,Z2286⟩,⟨Z3216,(R Z7847 u116 116),Z3216,Z3216⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4502 u120 120),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1497,(R Z5550 u90 90),Z1497,Z1497⟩,⟨(R u104 Z2498 104),Z6616,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3355⟩,⟨⟨(R u79 Z550 79),(R Z4722 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1814,(R (R (R Z5737 u42 42) u96 96) u106 106),Z1814,Z1814⟩,⟨Z2755,(R (R Z6913 u18 18) u82 82),Z2755,Z2755⟩,Z3619⟩,⟨⟨Z720,(R Z4975 u90 90),Z720,Z720⟩,⟨Z2029,(R Z5861 u120 120),Z2029,Z2029⟩,⟨(R u63 Z3037 63),(R (R Z7240 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4149,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1261,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1261,Z1261⟩,⟨Z2327,(R (R (R Z6222 u18 18) u82 82) u116 116),Z2327,Z2327⟩,(R u63 Z3239 63)⟩,⟨⟨Z406,(R Z4550 u96 96),Z406,Z406⟩,⟨(R u86 Z1546 86),(R (R Z5585 u90 90) u120 120),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2534 113),(R Z6703 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3418⟩,⟨⟨(R u92 Z601 92),(R Z4764 u72 72),(R u92 Z601 92),(R u92 Z601 92)⟩,⟨(R u104 Z1849 104),(R (R Z5769 u42 42) u106 106),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u127 Z2846 127),(R (R Z7044 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3665⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5039 u42 42) u106 106) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2125,(R Z5959 u68 68),Z2125,Z2125⟩,⟨Z3088,(R (R Z7263 u18 18) u82 82),Z3088,Z3088⟩,Z3858⟩⟩,⟨⟨⟨Z146,(R (R (R Z4343 u42 42) u87 87) u106 106),Z146,Z146⟩,⟨(R (R Z1314 u18 18) u28 28),(R (R (R Z5493 u42 42) u87 87) u106 106),(R (R Z1314 u18 18) u28 28),(R (R Z1314 u18 18) u28 28)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6343,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z4649 u42 42) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5657 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),(R (R (R Z6753 u18 18) u68 68) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3500⟩,⟨⟨(R u79 Z648 79),(R (R Z4855 u72 72) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1923,(R (R Z5818 u42 42) u106 106),Z1923,Z1923⟩,⟨(R u113 Z2940 113),(R Z7142 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3726⟩,⟨⟨(R u15 Z763 15),(R Z5111 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2214,(R (R Z6036 u18 18) u82 82),Z2214,Z2214⟩,⟨(R u63 Z3125 63),(R (R (R Z7290 u18 18) u82 82) u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4408 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1452,(R Z5528 u90 90),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6552,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3296 127)⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z4670 u42 42) u106 106),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1765,(R Z5711 u96 96),Z1765,Z1765⟩,⟨Z2700,(R Z6874 u68 68),Z2700,Z2700⟩,Z3569⟩,⟨⟨Z695,(R Z4890 u72 72),Z695,Z695⟩,⟨Z1977,(R (R Z5841 u42 42) u106 106),Z1977,Z1977⟩,⟨(R Z2986 u42 42),(R (R Z7194 u18 18) u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3762⟩,⟨⟨Z935,Z5149,Z935,Z935⟩,⟨Z2250,Z6155,Z2250,Z2250⟩,⟨(R u127 Z3165 127),(R Z7724 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4102,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z5421 u87 87) u90 90),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R Z2290 u106 106),(R (R Z6203 u18 18) u82 82),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3222⟩,⟨⟨(R u15 Z309 15),(R Z4514 u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1503,(R Z5565 u90 90),Z1503,Z1503⟩,⟨(R u49 Z2514 49),Z6660,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3373⟩,⟨⟨(R u79 Z557 79),Z4732,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1820,(R (R Z5747 u96 96) u120 120),Z1820,Z1820⟩,⟨(R (R Z2779 u22 22) u38 38),Z6938,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3635⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5005 u42 42) u96 96) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z5869 u120 120),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u127 Z3051 127),(R (R (R Z7245 u18 18) u82 82) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4162 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1283 u90 90),(R Z5469 u87 87),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2341,(R (R Z6227 u18 18) u82 82),Z2341,Z2341⟩,(R u63 Z3247 63)⟩,⟨⟨(R u1 Z415 1),(R (R Z4564 u42 42) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5610 u42 42) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,(R Z6722 u68 68),Z2541,Z2541⟩,Z3437⟩,⟨⟨(R u92 Z610 92),(R (R Z4809 u72 72) u87 87),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1885,(R (R Z5773 u42 42) u106 106),Z1885,Z1885⟩,⟨Z2870,(R (R Z7049 u18 18) u82 82),Z2870,Z2870⟩,Z3680⟩,⟨⟨(R u79 Z748 79),(R Z5044 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2133 u106 106),(R Z5986 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3095 u28 28),(R (R Z7271 u18 18) u82 82),(R Z3095 u28 28),(R Z3095 u28 28)⟩,Z3864⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4364 u87 87),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1361,(R Z5504 u87 87),Z1361,Z1361⟩,⟨Z2377,Z6448,Z2377,Z2377⟩,(R u63 Z3265 63)⟩,⟨⟨Z462,(R (R Z4654 u42 42) u106 106),Z462,Z462⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5665 u42 42) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),(R (R (R Z6759 u18 18) u68 68) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3517⟩,⟨⟨(R u79 Z659 79),(R Z4862 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5822 u42 42) u106 106),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2952 113),(R (R (R Z7177 u18 18) u82 82) u83 83),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3735⟩,⟨⟨(R u15 Z767 15),(R Z5127 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2229,Z6087,Z2229,Z2229⟩,⟨(R u63 Z3136 63),(R Z7353 u83 83),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z3931 u96 96)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4442 u42 42) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1470,(R (R Z5534 u90 90) u96 96),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6571,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3319⟩,⟨⟨Z512,Z4686,Z512,Z512⟩,⟨Z1787,(R Z5716 u96 96),Z1787,Z1787⟩,⟨(R u49 Z2717 49),(R (R Z6882 u68 68) u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3579⟩,⟨⟨Z705,(R Z4894 u72 72),Z705,Z705⟩,⟨(R Z1999 u40 40),(R (R Z5845 u42 42) u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3002,(R (R Z7201 u18 18) u82 82),Z3002,Z3002⟩,Z3767⟩,⟨⟨Z1037,(R (R Z5165 u42 42) u106 106),Z1037,Z1037⟩,⟨Z2260,(R (R (R Z6172 u18 18) u82 82) u83 83),Z2260,Z2260⟩,⟨Z3185,Z7736,Z3185,Z3185⟩,(R (R (R Z4022 u42 42) u72 72) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4034 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1058 86),(R (R (R Z5175 u42 42) u106 106) u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2273,(R (R Z6184 u18 18) u82 82),Z2273,Z2273⟩,⟨Z3200,Z7789,Z3200,Z3200⟩⟩,⟨⟨Z258,(R Z4458 u120 120),Z258,Z258⟩,⟨Z1483,(R (R Z5541 u90 90) u96 96),Z1483,Z1483⟩,⟨Z2477,Z6588,Z2477,Z2477⟩,Z3325⟩,⟨⟨(R u15 Z524 15),Z4704,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1798,(R (R Z5729 u96 96) u120 120),Z1798,Z1798⟩,⟨(R u113 Z2733 113),(R (R Z6904 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3596⟩,⟨⟨Z711,(R (R Z4914 u42 42) u106 106),Z711,Z711⟩,⟨(R u104 Z2007 104),(R (R (R Z5850 u42 42) u106 106) u120 120),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z7222 u18 18) u82 82),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4116,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1236,(R (R (R Z5436 u42 42) u87 87) u106 106),Z1236,Z1236⟩,⟨Z2300,(R (R Z6213 u18 18) u82 82),Z2300,Z2300⟩,Z3228⟩,⟨⟨Z354,(R (R (R Z4527 u42 42) u96 96) u106 106),Z354,Z354⟩,⟨Z1512,(R (R (R Z5570 u42 42) u90 90) u106 106),Z1512,Z1512⟩,⟨(R u113 Z2525 113),Z6676,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3392⟩,⟨⟨(R Z586 u28 28),(R Z4747 u72 72),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1828,(R Z5752 u96 96),Z1828,Z1828⟩,⟨(R u102 (R u86 Z2798 86) 102),Z7004,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3644⟩,⟨⟨(R u15 Z734 15),Z5017,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z2104 u42 42),Z5902,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3063 127),(R (R Z7253 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4178 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1295,(R Z5486 u87 87),Z1295,Z1295⟩,⟨Z2347,(R Z6255 u83 83),Z2347,Z2347⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z434 65),Z4586,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R (R Z5635 u42 42) u106 106) u120 120),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u49 Z2547 49),(R Z6738 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3460⟩,⟨⟨(R u15 Z622 15),(R (R Z4820 u72 72) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1896 u38 38),Z5782,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2920 49),(R Z7058 u83 83),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3688⟩,⟨⟨(R u79 Z753 79),(R Z5054 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2192,(R Z6012 u68 68),Z2192,Z2192⟩,⟨(R u92 Z3107 92),(R (R Z7282 u18 18) u82 82),(R u92 Z3107 92),(R u92 Z3107 92)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4384 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1393 u83 83),(R Z5511 u90 90),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u102 Z2388 102),Z6527,(R u102 Z2388 102),(R u102 Z2388 102)⟩,(R u63 Z3270 63)⟩,⟨⟨(R Z481 u42 42),(R (R Z4660 u42 42) u106 106),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1735 u38 38),(R (R Z5689 u42 42) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2655,(R Z6829 u68 68),Z2655,Z2655⟩,Z3536⟩,⟨⟨Z686,(R Z4879 u72 72),Z686,Z686⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5833,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2965,(R (R (R (R Z7185 u18 18) u82 82) u83 83) u116 116),Z2965,Z2965⟩,Z3747⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z5137,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2238,(R Z6107 u83 83),Z2238,Z2238⟩,⟨(R u127 Z3151 127),Z7463,(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4052,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5187 u120 120),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2277,(R (R Z6194 u18 18) u82 82),Z2277,Z2277⟩,⟨Z3210,(R Z7840 u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u86 Z281 86),Z4474,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1494,(R Z5546 u90 90),Z1494,Z1494⟩,⟨Z2493,Z6608,Z2493,Z2493⟩,Z3351⟩,⟨⟨(R u79 Z543 79),Z4716,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1809,(R (R (R Z5734 u42 42) u96 96) u106 106),Z1809,Z1809⟩,⟨(R u113 Z2744 113),(R (R Z6909 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3616⟩,⟨⟨Z716,(R Z4969 u90 90),Z716,Z716⟩,⟨Z2015,(R Z5857 u120 120),Z2015,Z2015⟩,⟨(R u63 Z3025 63),(R (R Z7226 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4138,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1245,(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),Z1245,Z1245⟩,⟨Z2313,(R (R Z6218 u18 18) u82 82),Z2313,Z2313⟩,(R u63 Z3235 63)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4538 u96 96),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u86 Z1534 86),(R Z5576 u90 90),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2530 113),Z6688,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3399⟩,⟨⟨(R Z590 u28 28),(R (R Z4757 u72 72) u96 96),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z1838,Z5764,Z1838,Z1838⟩,⟨(R u63 Z2815 63),(R (R Z7040 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3651⟩,⟨⟨(R u15 Z741 15),(R (R Z5036 u42 42) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2109,Z5934,Z2109,Z2109⟩,⟨Z3079,(R (R Z7260 u18 18) u82 82),Z3079,Z3079⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4316 u87 87) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1310 u18 18) u28 28),(R (R (R Z5490 u42 42) u87 87) u106 106),(R (R Z1310 u18 18) u28 28),(R (R Z1310 u18 18) u28 28)⟩,⟨Z2358,(R Z6292 u83 83),Z2358,Z2358⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z446 65),Z4634,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1659,(R Z5653 u96 96),Z1659,Z1659⟩,⟨(R u113 Z2575 113),(R (R (R (R Z6748 u18 18) u68 68) u82 82) u83 83),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3465⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4842 u42 42) u72 72) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1905 102),(R Z5787 u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2929 49),Z7128,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3719⟩,⟨⟨(R u15 Z760 15),(R (R Z5104 u90 90) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2203,(R Z6028 u68 68),Z2203,Z2203⟩,⟨(R u92 Z3116 92),(R (R Z7286 u18 18) u82 82),(R u92 Z3116 92),(R u92 Z3116 92)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z4395 u42 42) u90 90) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5524 u90 90),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R Z2397 u106 106),Z6540,(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u63 Z3274 63)⟩,⟨⟨Z496,(R (R (R Z4664 u42 42) u106 106) u120 120),Z496,Z496⟩,⟨(R u102 Z1751 102),Z5704,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2668,(R (R Z6836 u68 68) u116 116),Z2668,Z2668⟩,Z3555⟩,⟨⟨Z691,(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),Z691,Z691⟩,⟨(R u102 Z1967 102),(R (R Z5838 u42 42) u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2978,(R (R Z7191 u18 18) u82 82),Z2978,Z2978⟩,Z3759⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5145 u96 96) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2247,Z6139,Z2247,Z2247⟩,⟨(R u127 Z3162 127),(R Z7694 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z3980 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4092,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z5192,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2287,(R (R Z6199 u18 18) u82 82),Z2287,Z2287⟩,Z3219⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4506,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1499,(R (R (R Z5559 u42 42) u90 90) u106 106),Z1499,Z1499⟩,⟨Z2503,Z6623,Z2503,Z2503⟩,Z3357⟩,⟨⟨(R u79 Z551 79),(R Z4724 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1815,(R (R Z5740 u96 96) u120 120),Z1815,Z1815⟩,⟨Z2764,(R (R (R Z6914 u18 18) u82 82) u116 116),Z2764,Z2764⟩,Z3620⟩,⟨⟨Z721,Z4981,Z721,Z721⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5863 u120 120),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u127 Z3045 127),(R (R Z7242 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4150,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1273,(R Z5465 u87 87),Z1273,Z1273⟩,⟨Z2328,(R (R (R Z6223 u18 18) u82 82) u116 116),Z2328,Z2328⟩,(R u63 Z3241 63)⟩,⟨⟨(R u1 Z408 1),Z4558,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5587 u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2537 113),(R Z6713 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3420⟩,⟨⟨(R u92 Z603 92),(R (R Z4765 u72 72) u120 120),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u104 Z1855 104),(R (R Z5770 u42 42) u106 106),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u127 Z2849 127),(R (R Z7045 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3666⟩,⟨⟨(R u79 Z745 79),(R (R Z5040 u42 42) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2128,(R (R (R Z5962 u18 18) u68 68) u82 82),Z2128,Z2128⟩,⟨Z3092,(R (R Z7264 u18 18) u82 82),Z3092,Z3092⟩,Z3860⟩⟩,⟨⟨⟨Z152,(R (R (R Z4344 u42 42) u87 87) u106 106),Z152,Z152⟩,⟨Z1341,(R (R Z5496 u87 87) u120 120),Z1341,Z1341⟩,⟨(R (R Z2373 u38 38) u42 42),Z6415,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z4650 u42 42) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5659 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),(R (R (R Z6754 u18 18) u68 68) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3501⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5819 u42 42) u106 106),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2943 113),(R Z7170 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3729⟩,⟨⟨(R u15 Z764 15),(R (R Z5112 u90 90) u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2217,Z6063,Z2217,Z2217⟩,⟨(R u63 Z3126 63),(R (R (R Z7291 u18 18) u82 82) u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4410 u90 90) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1464,(R (R Z5529 u90 90) u120 120),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6555,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z4672 u42 42) u106 106),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1770,(R Z5713 u96 96),Z1770,Z1770⟩,⟨(R u49 Z2706 49),(R Z6876 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3572⟩,⟨⟨Z702,(R (R Z4891 u72 72) u120 120),Z702,Z702⟩,⟨Z1989,(R (R Z5842 u42 42) u106 106),Z1989,Z1989⟩,⟨(R Z2989 u42 42),(R (R Z7197 u18 18) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3763⟩,⟨⟨(R Z940 u20 20),(R (R Z5150 u42 42) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2251,(R Z6159 u116 116),Z2251,Z2251⟩,⟨(R u127 Z3166 127),Z7726,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4104,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1142,(R (R Z5423 u87 87) u90 90),Z1142,Z1142⟩,⟨(R Z2291 u106 106),(R (R Z6204 u18 18) u82 82),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3224⟩,⟨⟨(R u15 Z320 15),(R Z4515 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1504,(R (R (R Z5566 u42 42) u90 90) u106 106),Z1504,Z1504⟩,⟨(R u49 Z2515 49),Z6667,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3375⟩,⟨⟨Z562,(R Z4733 u72 72),Z562,Z562⟩,⟨Z1821,(R Z5748 u96 96),Z1821,Z1821⟩,⟨(R u102 Z2787 102),Z6960,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3637⟩,⟨⟨(R u15 Z728 15),(R Z5008 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R Z5870 u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u127 Z3056 127),(R (R Z7246 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R Z4163 u42 42) u106 106),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1285 u90 90),(R Z5471 u87 87),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2342,(R (R Z6228 u18 18) u82 82),Z2342,Z2342⟩,(R u127 Z3248 127)⟩,⟨⟨(R u1 Z421 1),Z4570,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5611,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6726 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3452⟩,⟨⟨(R Z613 u68 68),(R (R (R Z4810 u72 72) u87 87) u120 120),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨Z1886,Z5775,Z1886,Z1886⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z7050 u18 18) u82 82) u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3682⟩,⟨⟨(R u79 Z749 79),Z5045,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2134 u106 106),(R Z5992 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3096 u28 28),(R (R Z7278 u18 18) u82 82),(R Z3096 u28 28),(R Z3096 u28 28)⟩,Z3866⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4374 u90 90),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1364 u28 28),(R (R Z5507 u87 87) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2378,Z6495,Z2378,Z2378⟩,(R u63 Z3266 63)⟩,⟨⟨Z465,(R (R Z4656 u42 42) u106 106),Z465,Z465⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5666,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),(R (R (R Z6760 u18 18) u68 68) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3519⟩,⟨⟨(R u79 Z660 79),(R Z4864 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1955 102),Z5823,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2953 113),(R (R (R Z7178 u18 18) u82 82) u83 83),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3739⟩,⟨⟨(R u15 Z768 15),Z5128,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2230,Z6095,Z2230,Z2230⟩,⟨(R u63 Z3137 63),(R Z7365 u83 83),(R u63 Z3137 63),(R u63 Z3137 63)⟩,Z3935⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4444 u42 42) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1471,(R (R (R (R Z5535 u42 42) u90 90) u96 96) u106 106),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6572,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3320⟩,⟨⟨(R u15 Z513 15),Z4690,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1788,(R (R (R Z5725 u42 42) u96 96) u106 106),Z1788,Z1788⟩,⟨(R u49 Z2719 49),(R (R Z6884 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3589⟩,⟨⟨Z707,(R Z4899 u72 72),Z707,Z707⟩,⟨(R Z2001 u40 40),(R (R Z5846 u42 42) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3013 u90 90),(R (R Z7216 u18 18) u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3769⟩,⟨⟨Z1038,Z5168,Z1038,Z1038⟩,⟨Z2261,(R (R Z6174 u18 18) u82 82),Z2261,Z2261⟩,⟨Z3194,(R Z7760 u116 116),Z3194,Z3194⟩,(R (R (R Z4024 u42 42) u72 72) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4038 u72 72) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1075 u87 87),(R (R Z5176 u42 42) u106 106),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2274,(R (R Z6190 u18 18) u82 82),Z2274,Z2274⟩,⟨Z3201,Z7790,Z3201,Z3201⟩⟩,⟨⟨(R Z269 u38 38),Z4462,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1490,(R Z5543 u90 90),Z1490,Z1490⟩,⟨(R Z2478 u40 40),Z6595,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3326⟩,⟨⟨(R u15 Z525 15),Z4706,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1799,(R Z5731 u96 96),Z1799,Z1799⟩,⟨(R u113 Z2738 113),(R (R Z6906 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3613⟩,⟨⟨Z713,(R Z4918 u120 120),Z713,Z713⟩,⟨(R u104 Z2009 104),(R (R (R Z5851 u42 42) u106 106) u120 120),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3018,(R (R Z7223 u18 18) u82 82),Z3018,Z3018⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4118,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1238,(R (R (R Z5447 u42 42) u87 87) u106 106),Z1238,Z1238⟩,⟨Z2302,(R (R Z6214 u18 18) u82 82),Z2302,Z2302⟩,Z3229⟩,⟨⟨Z364,(R (R (R Z4528 u42 42) u96 96) u106 106),Z364,Z364⟩,⟨Z1513,(R (R (R Z5571 u42 42) u90 90) u106 106),Z1513,Z1513⟩,⟨(R u113 Z2526 113),(R Z6680 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3394⟩,⟨⟨Z587,(R Z4749 u72 72),Z587,Z587⟩,⟨Z1832,(R (R Z5761 u42 42) u106 106),Z1832,Z1832⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z7028 u116 116),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3645⟩,⟨⟨(R u15 Z735 15),Z5019,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2105 u42 42),Z5918,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3068,(R (R (R Z7254 u18 18) u82 82) u116 116),Z3068,Z3068⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4182,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1298,(R Z5487 u87 87),Z1298,Z1298⟩,⟨Z2348,(R Z6264 u83 83),Z2348,Z2348⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z437 65),(R (R Z4624 u42 42) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1629 u28 28),(R (R Z5636 u42 42) u106 106),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2549 49),(R Z6739 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3462⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4823 u72 72) u90 90) u120 120),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1897,Z5784,Z1897,Z1897⟩,⟨(R u49 Z2921 49),Z7077,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3697⟩,⟨⟨(R u79 Z754 79),(R Z5055 u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2193,(R Z6015 u68 68),Z2193,Z2193⟩,⟨Z3109,(R (R Z7283 u18 18) u82 82),Z3109,Z3109⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4390 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R (R Z5514 u42 42) u90 90) u106 106),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u102 Z2389 102),Z6531,(R u102 Z2389 102),(R u102 Z2389 102)⟩,(R u63 Z3271 63)⟩,⟨⟨(R Z483 u42 42),(R (R (R Z4661 u42 42) u106 106) u120 120),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1736 u42 42),(R (R (R Z5690 u42 42) u106 106) u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2658,(R Z6830 u68 68),Z2658,Z2658⟩,Z3542⟩,⟨⟨Z688,(R (R (R Z4883 u42 42) u72 72) u106 106),Z688,Z688⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5834,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2966,(R (R (R Z7186 u18 18) u82 82) u83 83),Z2966,Z2966⟩,Z3749⟩,⟨⟨Z811,(R Z5138 u96 96),Z811,Z811⟩,⟨Z2240,Z6119,Z2240,Z2240⟩,⟨(R u127 Z3152 127),Z7688,(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4068 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1110 86),Z5188,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2278,(R (R Z6195 u18 18) u82 82),Z2278,Z2278⟩,⟨Z3213,(R Z7843 u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R (R Z4486 u42 42) u106 106),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1495,(R Z5547 u90 90),Z1495,Z1495⟩,⟨(R u104 Z2494 104),Z6612,(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3352⟩,⟨⟨(R u79 Z544 79),Z4718,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1812,(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),Z1812,Z1812⟩,⟨(R u113 Z2745 113),(R (R Z6911 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3617⟩,⟨⟨Z718,(R Z4971 u90 90),Z718,Z718⟩,⟨Z2016,Z5858,Z2016,Z2016⟩,⟨(R u63 Z3030 63),(R (R Z7238 u18 18) u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4142,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1254,(R (R Z5458 u87 87) u96 96),Z1254,Z1254⟩,⟨Z2318,(R (R Z6219 u18 18) u82 82),Z2318,Z2318⟩,(R u63 Z3237 63)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4542 u96 96) u120 120),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u86 Z1535 86),(R (R Z5581 u90 90) u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2531 113),Z6695,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3412⟩,⟨⟨(R Z591 u28 28),(R Z4758 u72 72),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R u104 Z1845 104),Z5766,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2820 63),(R (R Z7042 u18 18) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3661⟩,⟨⟨(R u79 Z742 79),(R (R Z5037 u42 42) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2121,Z5950,Z2121,Z2121⟩,⟨Z3082,(R (R Z7261 u18 18) u82 82),Z3082,Z3082⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4341 u42 42) u87 87) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1311 u28 28),(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2364,Z6315,Z2364,Z2364⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z447 65),Z4636,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5655 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R (R Z6749 u18 18) u68 68) u82 82),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3467⟩,⟨⟨(R u79 Z646 79),(R (R Z4849 u72 72) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1906 102),Z5788,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2932 49),(R Z7134 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3721⟩,⟨⟨(R u15 Z761 15),(R Z5105 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2204,(R (R Z6034 u18 18) u82 82),Z2204,Z2204⟩,⟨(R Z3118 u116 116),(R (R (R Z7287 u18 18) u82 82) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z4396 u42 42) u90 90) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u92 (R Z1443 u90 90) 92) u96 96),(R (R (R Z5525 u42 42) u90 90) u106 106),(R (R u92 (R Z1443 u90 90) 92) u96 96),(R (R u92 (R Z1443 u90 90) 92) u96 96)⟩,⟨Z2401,Z6548,Z2401,Z2401⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z506 u90 90),(R (R Z4666 u42 42) u106 106),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u102 Z1757 102),Z5707,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2670 u20 20),(R Z6838 u68 68),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3563⟩,⟨⟨Z692,(R (R (R Z4887 u42 42) u72 72) u106 106),Z692,Z692⟩,⟨(R u102 Z1968 102),(R (R Z5839 u42 42) u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2980,(R (R Z7192 u18 18) u82 82),Z2980,Z2980⟩,Z3760⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5146 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2248,Z6151,Z2248,Z2248⟩,⟨(R u127 Z3163 127),Z7696,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z3994 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4094 u42 42) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5419 u87 87) u90 90),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2288,(R (R Z6200 u18 18) u82 82),Z2288,Z2288⟩,Z3220⟩,⟨⟨Z300,Z4510,Z300,Z300⟩,⟨Z1500,(R Z5560 u90 90),Z1500,Z1500⟩,⟨(R u49 Z2509 49),Z6628,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3359⟩,⟨⟨(R u79 Z555 79),(R Z4726 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1817,(R Z5742 u96 96),Z1817,Z1817⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6915 u18 18) u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3632⟩,⟨⟨Z722,(R (R Z4984 u42 42) u106 106),Z722,Z722⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5864,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z3049 127),(R (R Z7243 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4158,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1274,(R (R (R Z5466 u42 42) u87 87) u106 106),Z1274,Z1274⟩,⟨Z2338,(R (R (R Z6224 u18 18) u82 82) u116 116),Z2338,Z2338⟩,(R u63 Z3242 63)⟩,⟨⟨(R u1 Z411 1),(R (R Z4561 u42 42) u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5601 u42 42) u96 96) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),(R (R (R Z6714 u18 18) u68 68) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3434⟩,⟨⟨Z604,(R Z4767 u72 72),Z604,Z604⟩,⟨(R (R Z1868 u68 68) u116 116),(R (R (R Z5771 u42 42) u106 106) u120 120),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z7047 u18 18) u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3668⟩,⟨⟨(R u79 Z746 79),(R (R Z5041 u42 42) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2130 u106 106),(R (R (R Z5963 u18 18) u68 68) u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3093 u28 28),(R (R Z7267 u18 18) u82 82),(R Z3093 u28 28),(R Z3093 u28 28)⟩,Z3861⟩⟩,⟨⟨⟨Z154,(R Z4352 u87 87),Z154,Z154⟩,⟨Z1355,(R Z5498 u87 87),Z1355,Z1355⟩,⟨(R (R Z2374 u38 38) u42 42),Z6428,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,(R u127 Z3263 127)⟩,⟨⟨Z455,(R (R Z4652 u42 42) u106 106),Z455,Z455⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5660 u96 96) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2608 49),(R (R (R Z6755 u18 18) u68 68) u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3505⟩,⟨⟨(R u79 Z657 79),(R (R Z4858 u72 72) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R (R Z5820 u42 42) u106 106) u120 120),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2946 113),(R (R (R Z7173 u18 18) u82 82) u83 83),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3730⟩,⟨⟨(R u15 Z765 15),(R Z5114 u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2223,Z6071,Z2223,Z2223⟩,⟨(R u63 Z3127 63),(R (R Z7292 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z3903⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4418 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1465,(R Z5531 u90 90),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6563,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3317⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4676,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1783,(R (R Z5714 u96 96) u120 120),Z1783,Z1783⟩,⟨(R u49 Z2707 49),(R Z6877 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3575⟩,⟨⟨Z703,(R Z4892 u72 72),Z703,Z703⟩,⟨Z1990,(R (R Z5843 u42 42) u106 106),Z1990,Z1990⟩,⟨(R Z2990 u42 42),(R (R Z7198 u18 18) u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3764⟩,⟨⟨(R Z941 u20 20),Z5153,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2252,Z6163,Z2252,Z2252⟩,⟨Z3175,(R Z7727 u116 116),Z3175,Z3175⟩,(R (R Z4006 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4108,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1153 u24 24),(R (R (R (R Z5424 u42 42) u87 87) u90 90) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2292 u106 106),(R (R Z6210 u18 18) u82 82),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3225⟩,⟨⟨(R u79 Z341 79),(R Z4522 u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1506,(R (R (R Z5567 u42 42) u90 90) u106 106),Z1506,Z1506⟩,⟨(R u49 Z2518 49),Z6668,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3376⟩,⟨⟨Z565,(R (R Z4740 u72 72) u96 96),Z565,Z565⟩,⟨Z1822,(R Z5749 u96 96),Z1822,Z1822⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6982,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3639⟩,⟨⟨(R u15 Z730 15),(R (R Z5009 u96 96) u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2083,Z5871,Z2083,Z2083⟩,⟨(R u127 Z3057 127),(R (R Z7247 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3828⟩⟩,⟨⟨⟨Z88,(R (R Z4164 u42 42) u106 106),Z88,Z88⟩,⟨(R Z1286 u90 90),(R Z5472 u87 87),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2343,(R (R Z6230 u18 18) u82 82),Z2343,Z2343⟩,(R u127 Z3249 127)⟩,⟨⟨(R u1 Z423 1),Z4574,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5616,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),(R Z6727 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3455⟩,⟨⟨Z618,(R (R (R Z4815 u72 72) u90 90) u96 96),Z618,Z618⟩,⟨(R Z1892 u38 38),(R Z5776 u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7051 u18 18) u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3683⟩,⟨⟨(R u79 Z750 79),Z5047,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2135,(R Z5999 u68 68),Z2135,Z2135⟩,⟨(R Z3097 u28 28),(R (R Z7279 u18 18) u82 82),(R Z3097 u28 28),(R Z3097 u28 28)⟩,Z3868⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4378 u90 90) u96 96),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1366 u28 28),(R Z5508 u87 87),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u102 Z2382 102),Z6499,(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u63 Z3267 63)⟩,⟨⟨Z471,(R (R Z4657 u42 42) u106 106),Z471,Z471⟩,⟨Z1712,Z5671,Z1712,Z1712⟩,⟨(R u113 Z2634 113),(R (R (R (R Z6761 u18 18) u68 68) u82 82) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3521⟩,⟨⟨Z669,(R (R Z4865 u72 72) u120 120),Z669,Z669⟩,⟨(R u102 Z1958 102),Z5824,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2955 113),(R (R (R Z7179 u18 18) u82 82) u83 83),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3742⟩,⟨⟨(R u79 Z785 79),(R (R Z5131 u42 42) u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2235,(R (R Z6102 u18 18) u82 82),Z2235,Z2235⟩,⟨(R u63 Z3138 63),(R Z7368 u83 83),(R u63 Z3138 63),(R u63 Z3138 63)⟩,Z3943⟩⟩,⟨⟨⟨Z244,Z4446,Z244,Z244⟩,⟨Z1478,(R (R Z5536 u90 90) u96 96),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6580,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3321⟩,⟨⟨(R u15 Z517 15),Z4694,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1789,(R Z5726 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2727 113),Z6890,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3591⟩,⟨⟨Z708,(R Z4900 u72 72),Z708,Z708⟩,⟨(R Z2002 u40 40),(R (R (R Z5847 u42 42) u106 106) u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z7217 u18 18) u82 82),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z3771⟩,⟨⟨Z1039,(R (R Z5172 u42 42) u106 106),Z1039,Z1039⟩,⟨Z2262,(R (R Z6175 u18 18) u82 82),Z2262,Z2262⟩,⟨Z3195,Z7782,Z3195,Z3195⟩,(R Z4026 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4042 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z5177 u42 42) u106 106),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2275,(R (R Z6191 u18 18) u82 82),Z2275,Z2275⟩,⟨Z3208,(R Z7794 u116 116),Z3208,Z3208⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4466,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1491,(R (R (R Z5544 u42 42) u90 90) u106 106),Z1491,Z1491⟩,⟨(R Z2479 u40 40),Z6596,(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3327⟩,⟨⟨(R u15 Z531 15),(R Z4710 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1800,(R (R (R Z5732 u42 42) u96 96) u106 106),Z1800,Z1800⟩,⟨(R u113 Z2739 113),(R (R Z6907 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3614⟩,⟨⟨Z714,(R (R (R Z4959 u42 42) u87 87) u106 106),Z714,Z714⟩,⟨(R u104 Z2010 104),(R (R Z5852 u42 42) u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3019 63),(R (R (R Z7224 u18 18) u82 82) u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3795⟩⟩,⟨⟨⟨Z35,Z4120,Z35,Z35⟩,⟨Z1239,(R (R Z5454 u87 87) u96 96),Z1239,Z1239⟩,⟨Z2303,(R (R Z6215 u18 18) u82 82),Z2303,Z2303⟩,(R u63 Z3232 63)⟩,⟨⟨(R Z375 u40 40),(R Z4530 u96 96),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1516,(R Z5573 u90 90),Z1516,Z1516⟩,⟨(R u113 Z2527 113),Z6683,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3395⟩,⟨⟨(R Z588 u28 28),(R (R Z4753 u72 72) u87 87),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1833,Z5762,Z1833,Z1833⟩,⟨Z2806,(R (R (R Z7037 u18 18) u82 82) u83 83),Z2806,Z2806⟩,Z3647⟩,⟨⟨(R u15 Z737 15),(R (R Z5029 u42 42) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z2107 u42 42),Z5922,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3071,(R (R Z7255 u18 18) u82 82),Z3071,Z3071⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4184,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1307,(R (R (R Z5488 u42 42) u87 87) u106 106),Z1307,Z1307⟩,⟨Z2351,(R Z6272 u83 83),Z2351,Z2351⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z440 65),Z4628,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1630 u24 24),(R (R Z5637 u42 42) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2572 113),(R Z6744 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3463⟩,⟨⟨(R u15 Z631 15),(R (R Z4825 u72 72) u90 90),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u102 Z1899 102),Z5785,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2926 49),Z7118,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3703⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5095 u42 42) u87 87) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2197,(R Z6016 u68 68),Z2197,Z2197⟩,⟨(R u92 Z3110 92),(R (R (R Z7284 u18 18) u82 82) u116 116),(R u92 Z3110 92),(R u92 Z3110 92)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R Z4393 u42 42) u90 90) u106 106),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5518 u90 90) u120 120),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2390,Z6535,Z2390,Z2390⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z484 u42 42),(R (R (R Z4662 u42 42) u106 106) u120 120),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5692 u42 42) u106 106),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2661,(R Z6834 u68 68),Z2661,Z2661⟩,Z3543⟩,⟨⟨Z689,(R (R (R Z4884 u42 42) u72 72) u106 106),Z689,Z689⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5836 u120 120),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2969,(R (R (R Z7187 u18 18) u82 82) u83 83),Z2969,Z2969⟩,Z3756⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5141 u42 42) u96 96) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2241,Z6131,Z2241,Z2241⟩,⟨(R u127 Z3153 127),Z7692,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z3974 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4078 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1111 86),Z5189,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2285,(R (R Z6196 u18 18) u82 82),Z2285,Z2285⟩,⟨Z3215,(R Z7846 u116 116),Z3215,Z3215⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4488 u42 42) u106 106),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1496,(R (R Z5548 u90 90) u120 120),Z1496,Z1496⟩,⟨(R u104 Z2497 104),Z6615,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3353⟩,⟨⟨(R u79 Z545 79),Z4720,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1813,(R (R (R Z5736 u42 42) u96 96) u106 106),Z1813,Z1813⟩,⟨Z2753,(R (R Z6912 u18 18) u82 82),Z2753,Z2753⟩,Z3618⟩,⟨⟨Z719,(R (R (R Z4972 u42 42) u90 90) u106 106),Z719,Z719⟩,⟨Z2022,(R Z5860 u120 120),Z2022,Z2022⟩,⟨(R u63 Z3031 63),(R (R Z7239 u18 18) u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4146 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1259,(R (R Z5460 u87 87) u96 96),Z1259,Z1259⟩,⟨Z2319,(R (R Z6220 u18 18) u82 82),Z2319,Z2319⟩,(R u63 Z3238 63)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4546 u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1536,(R Z5583 u90 90),Z1536,Z1536⟩,⟨(R u113 Z2533 113),Z6696,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3417⟩,⟨⟨(R u92 Z594 92),(R (R (R Z4761 u42 42) u72 72) u106 106),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1846,(R (R Z5768 u42 42) u106 106),Z1846,Z1846⟩,⟨(R u63 Z2826 63),(R (R Z7043 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3663⟩,⟨⟨(R u79 Z743 79),(R (R Z5038 u42 42) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2122,(R Z5956 u68 68),Z2122,Z2122⟩,⟨Z3085,(R (R (R Z7262 u18 18) u82 82) u116 116),Z3085,Z3085⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R (R (R Z4342 u42 42) u87 87) u106 106),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R (R Z1312 u18 18) u28 28),(R (R (R Z5492 u42 42) u87 87) u106 106),(R (R Z1312 u18 18) u28 28),(R (R Z1312 u18 18) u28 28)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6335,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z449 65),(R Z4638 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5656 u42 42) u96 96) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,(R (R (R Z6751 u18 18) u68 68) u82 82),Z2594,Z2594⟩,Z3498⟩,⟨⟨(R u79 Z647 79),(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1911,(R (R Z5817 u42 42) u106 106),Z1911,Z1911⟩,⟨Z2935,Z7135,Z2935,Z2935⟩,Z3722⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5108 u42 42) u90 90) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2212,(R (R Z6035 u18 18) u82 82),Z2212,Z2212⟩,⟨Z3124,(R (R Z7289 u18 18) u82 82),Z3124,Z3124⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4402 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1447,(R Z5526 u90 90),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6551,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z507 u106 106),(R (R Z4668 u42 42) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1762 u106 106),(R (R (R Z5710 u42 42) u96 96) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2671 u20 20),(R Z6869 u68 68),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3566⟩,⟨⟨Z694,(R (R (R Z4888 u42 42) u72 72) u106 106),Z694,Z694⟩,⟨(R u102 Z1975 102),(R (R (R Z5840 u42 42) u106 106) u120 120),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2983,(R (R Z7193 u18 18) u82 82),Z2983,Z2983⟩,Z3761⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5147 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2249,Z6152,Z2249,Z2249⟩,⟨(R u127 Z3164 127),(R Z7702 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z3996 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4096 u42 42) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1122 86),(R (R (R Z5420 u87 87) u90 90) u96 96),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2289 u106 106),(R (R Z6202 u18 18) u82 82),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3221⟩,⟨⟨(R u15 Z308 15),(R Z4513 u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1501,(R (R Z5563 u90 90) u120 120),Z1501,Z1501⟩,⟨(R u49 Z2510 49),Z6656,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3372⟩,⟨⟨(R u79 Z556 79),Z4730,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1818,(R Z5743 u96 96),Z1818,Z1818⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6916 u18 18) u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3633⟩,⟨⟨Z723,(R (R Z4995 u42 42) u106 106),Z723,Z723⟩,⟨(R u104 Z2061 104),Z5868,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z3050 127),(R (R Z7244 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4161 u42 42) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1282 u90 90),(R Z5467 u87 87),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2339,(R (R Z6226 u18 18) u82 82),Z2339,Z2339⟩,(R u63 Z3244 63)⟩,⟨⟨(R u1 Z414 1),(R (R Z4563 u42 42) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5602 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2540 113),(R Z6720 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3436⟩,⟨⟨(R u92 Z607 92),(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1871,(R (R Z5772 u42 42) u106 106),Z1871,Z1871⟩,⟨Z2860,(R (R Z7048 u18 18) u82 82),Z2860,Z2860⟩,Z3670⟩,⟨⟨(R u79 Z747 79),Z5043,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2131 u106 106),(R (R (R Z5964 u18 18) u68 68) u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3094 u28 28),(R (R (R Z7269 u18 18) u82 82) u116 116),(R Z3094 u28 28),(R Z3094 u28 28)⟩,Z3863⟩⟩,⟨⟨⟨Z159,(R Z4356 u87 87),Z159,Z159⟩,⟨Z1356,(R (R Z5503 u87 87) u120 120),Z1356,Z1356⟩,⟨(R u102 Z2376 102),Z6432,(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3264⟩,⟨⟨Z459,(R (R Z4653 u42 42) u106 106),Z459,Z459⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5661 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2609 49),(R (R (R Z6758 u18 18) u68 68) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3506⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4861 u42 42) u72 72) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5821 u42 42) u106 106),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2947 113),(R (R (R Z7175 u18 18) u82 82) u83 83),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3733⟩,⟨⟨(R u15 Z766 15),(R (R Z5120 u42 42) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2224,Z6084,Z2224,Z2224⟩,⟨(R u63 Z3128 63),(R Z7352 u83 83),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z3923⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4426 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1469,(R (R Z5532 u90 90) u96 96),Z1469,Z1469⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6568,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3318⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4682 u120 120),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1786,(R Z5715 u96 96),Z1786,Z1786⟩,⟨(R u49 Z2712 49),(R (R Z6881 u68 68) u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3578⟩,⟨⟨Z704,(R Z4893 u72 72),Z704,Z704⟩,⟨(R Z1998 u40 40),(R (R (R Z5844 u42 42) u106 106) u120 120),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2992,(R (R (R Z7199 u18 18) u82 82) u116 116),Z2992,Z2992⟩,Z3765⟩,⟨⟨Z1023,Z5156,Z1023,Z1023⟩,⟨Z2259,(R (R (R Z6170 u18 18) u82 82) u83 83),Z2259,Z2259⟩,⟨Z3177,(R Z7731 u116 116),Z3177,Z3177⟩,(R Z4018 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4110 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1154 u24 24),(R (R Z5427 u87 87) u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2294 u106 106),(R (R Z6211 u18 18) u82 82),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3226⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4525 u42 42) u96 96) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1507,(R (R (R Z5568 u42 42) u90 90) u106 106),Z1507,Z1507⟩,⟨(R u49 Z2522 49),Z6672,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3378⟩,⟨⟨Z576,(R (R (R Z4744 u42 42) u72 72) u106 106),Z576,Z576⟩,⟨Z1826,(R (R Z5750 u96 96) u120 120),Z1826,Z1826⟩,⟨(R u102 Z2796 102),(R Z6989 u116 116),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3641⟩,⟨⟨(R u15 Z731 15),(R (R Z5014 u42 42) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2099,(R Z5872 u120 120),Z2099,Z2099⟩,⟨(R u127 Z3061 127),(R (R Z7248 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4170,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1287,(R (R (R Z5481 u42 42) u87 87) u106 106),Z1287,Z1287⟩,⟨Z2344,(R (R Z6231 u18 18) u82 82),Z2344,Z2344⟩,(R u127 Z3250 127)⟩,⟨⟨(R u1 Z424 1),(R Z4578 u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5633 u42 42) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),(R (R (R Z6731 u18 18) u68 68) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3456⟩,⟨⟨(R u15 Z619 15),(R (R Z4816 u72 72) u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1893 u38 38),Z5777,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2912,(R (R Z7052 u18 18) u82 82),Z2912,Z2912⟩,Z3684⟩,⟨⟨(R u79 Z751 79),(R Z5051 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2189,(R Z6000 u68 68),Z2189,Z2189⟩,⟨Z3100,(R (R (R Z7280 u18 18) u82 82) u116 116),Z3100,Z3100⟩,Z3874⟩⟩,⟨⟨⟨Z194,(R Z4381 u90 90),Z194,Z194⟩,⟨(R u92 Z1370 92),(R Z5509 u90 90),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u102 Z2383 102),Z6512,(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u63 Z3268 63)⟩,⟨⟨Z473,(R (R Z4658 u42 42) u106 106),Z473,Z473⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5680 u42 42) u106 106),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R (R Z2645 u83 83) u116 116),(R (R (R Z6762 u18 18) u68 68) u82 82),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3524⟩,⟨⟨Z671,(R Z4866 u72 72),Z671,Z671⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5828,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2956 113),(R (R (R Z7183 u18 18) u82 82) u83 83),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3745⟩,⟨⟨(R u79 Z788 79),Z5134,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2236,(R (R Z6103 u18 18) u82 82),Z2236,Z2236⟩,⟨(R u63 Z3139 63),(R (R Z7389 u83 83) u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩,Z3954⟩⟩,⟨⟨⟨Z247,Z4450,Z247,Z247⟩,⟨Z1479,(R (R Z5538 u90 90) u96 96),Z1479,Z1479⟩,⟨Z2454,Z6584,Z2454,Z2454⟩,Z3323⟩,⟨⟨(R u15 Z518 15),Z4696,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1791,(R Z5727 u96 96),Z1791,Z1791⟩,⟨(R u113 Z2731 113),Z6892,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3593⟩,⟨⟨Z709,(R Z4903 u72 72),Z709,Z709⟩,⟨(R u104 Z2004 104),(R (R Z5848 u42 42) u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z7218 u18 18) u82 82),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z3773⟩,⟨⟨(R Z1048 u22 22),(R (R Z5173 u42 42) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2264 u42 42),(R (R Z6176 u18 18) u82 82),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3196,Z7787,Z3196,Z3196⟩,(R Z4030 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25030 ok25030)
