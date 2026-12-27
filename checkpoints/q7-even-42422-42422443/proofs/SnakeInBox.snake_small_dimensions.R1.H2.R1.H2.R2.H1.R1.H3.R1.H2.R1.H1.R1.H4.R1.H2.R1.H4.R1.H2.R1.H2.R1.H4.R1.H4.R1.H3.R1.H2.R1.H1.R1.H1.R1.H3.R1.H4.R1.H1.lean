import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s19871 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9297996768450533867548) (lf 57349) (lf 57349)) (node (lf 11953940565910645915652) (lf 1008923970718318644) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 110016824881924623630630956) (lf 9002812838871671652388) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3539297)) (node (node (lf 6510092321) (lf 8264979106917989695528) (lf 6510092321) (lf 6510092321)) (node (lf 51133264076883) (lf 1008922878186094676) (lf 51133264076883) (lf 51133264076883)) (node (lf 1135041812513980628) (lf 9003001991155533185062) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 109962438402088)) (node (node (lf 33538124849165) (lf 819749695416352812) (lf 33538124849165) (lf 33538124849165)) (node (lf 123709890978005) (lf 1044926379994693640) (lf 123709890978005) (lf 123709890978005)) (node (lf 139104127525053) (lf 7453376421863937851452) (lf 139104127525053) (lf 139104127525053)) (lf 119859854393396)) (node (node (lf 94905178124558541550665754) (lf 136347495333934) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906676933) (lf 846774590507466764) (lf 15906676933) (lf 15906676933)) (node (lf 3227941) (lf 1044956066809086040) (lf 3227941) (lf 3227941)) (lf 963886879429279828))) (node (node (node (lf 4630814725) (lf 8043735265026314502172) (lf 4630814725) (lf 4630814725)) (node (lf 13490512069) (lf 8855301948771138011194) (lf 13490512069) (lf 13490512069)) (node (lf 7584211023) (lf 7453376408669798318116) (lf 7584211023) (lf 7584211023)) (lf 3408249)) (node (node (lf 8412490009117514285188) (lf 954855485617045544) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1098999269653364932) (lf 1008922871206674508) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2039929) (lf 1062942977796276266) (lf 2039929) (lf 2039929)) (lf 107213926858796)) (node (node (lf 7583686701) (lf 864785691555921964) (lf 7583686701) (lf 7583686701)) (node (lf 778331) (lf 1062952873400696840) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 7453376426261984362564) (lf 2056431) (lf 2056431)) (lf 963877535123947578)) (node (node (lf 33539064504349) (lf 116561655005230) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577781927) (lf 107758045659148) (lf 16577781927) (lf 16577781927)) (lf 3424565) (lf 1117012567442522202))) (node (node (node (lf 9887797121270128132100) (lf 774711500119310376) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 59928551710733) (lf 981894682815184960) (lf 59928551710733) (lf 59928551710733)) (node (lf 1990771) (lf 1098968476817227812) (lf 1990771) (lf 1990771)) (lf 3506559)) (node (node (lf 57727112241161) (lf 9150666016837537234984) (lf 57727112241161) (lf 57727112241161)) (node (lf 66526963769429) (lf 9298167936022699835476) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389615707) (lf 8707746006181656166450) (lf 8389615707) (lf 8389615707)) (lf 981879287706239020)) (node (node (lf 1089971177395601554) (lf 1117002670294368300) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 106994141370981130044981282) (lf 127550328864776) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050849) (lf 990899676335767620) (lf 17249050849) (lf 17249050849)) (lf 1008913531800387648)) (node (node (lf 106115557187741) (lf 1080983764853276718) (lf 106115557187741) (lf 106115557187741)) (node (lf 128108474212521) (lf 115454627168268) (lf 128108474212521) (lf 128108474212521)) (lf 3522881) (lf 8264898035527627112476))) (node (node (node (lf 6107389979) (lf 1080956277062221864) (lf 6107389979) (lf 6107389979)) (node (lf 47834460741651) (lf 8855401031261475225664) (lf 47834460741651) (lf 47834460741651)) (node (lf 66528306044981) (lf 8560136018197622521894) (lf 66528306044981) (lf 66528306044981)) (lf 107212853313564)) (node (node (lf 128655344099490) (lf 819749693805723692) (lf 128655344099490) (lf 128655344099490)) (node (lf 68725987057755) (lf 129749619933192) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 8560235103986494619698) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 117660831105070)) (node (node (lf 16577388711) (lf 8265105209906579554348) (lf 16577388711) (lf 16577388711)) (node (lf 1876069) (lf 1062939679260966924) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 1098987168514900038) (lf 3326217) (lf 3326217)) (lf 138551888470140)) (node (node (lf 516143) (lf 1135012667535654964) (lf 516143) (lf 516143)) (node (lf 16040960235) (lf 747687704002871332) (lf 16040960235) (lf 16040960235)) (lf 3539279) (lf 109961632137244)))) (node (node (node (node (lf 1204357) (lf 8855301932278463594524) (lf 1204357) (lf 1204357)) (node (lf 954873085387358340) (lf 864791189114060854) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 139104127639725) (lf 8117414159328276348964) (lf 139104127639725) (lf 139104127639725)) (lf 3178857)) (node (node (lf 1351843) (lf 7822284270745919422504) (lf 1351843) (lf 1351843)) (node (lf 64327672045651) (lf 1008923977697722454) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147447) (lf 7231925411090868355114) (lf 8121147447) (lf 8121147447)) (lf 954870334661230632)) (node (node (lf 130304812884139) (lf 8855256905078282829868) (lf 130304812884139) (lf 130304812884139)) (node (lf 121510733455517) (lf 1062942977795899400) (lf 121510733455517) (lf 121510733455517)) (node (lf 9335178535360133824700) (lf 909830484728037436) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 109964250497078)) (node (node (lf 138001394393259) (lf 109963645501486) (lf 138001394393259) (lf 138001394393259)) (node (lf 15369543845) (lf 1098976173398310924) (lf 15369543845) (lf 15369543845)) (node (lf 3162407) (lf 1099008059235991640) (lf 3162407) (lf 3162407)) (lf 1008922877850550356))) (node (node (node (lf 2617319431) (lf 9298113862040845713436) (lf 2617319431) (lf 2617319431)) (node (lf 50033081294923) (lf 1008916280176803898) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194343) (lf 9002902910864219226148) (lf 16175194343) (lf 16175194343)) (lf 3539321)) (node (node (lf 30239724216359) (lf 1134999473396219944) (lf 30239724216359) (lf 30239724216359)) (node (lf 48934106587159) (lf 1008923970718318668) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872528070710259515480) (lf 9003074050948594499626) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 878304193461829676)) (node (node (lf 4362444841) (lf 8043645201829859950636) (lf 4362444841) (lf 4362444841)) (node (lf 12987084341976450695256) (lf 107758045659144) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8658067577) (lf 9002902928456405270596) (lf 8658067577) (lf 8658067577)) (lf 109964049014848)) (node (node (lf 68723570860061) (lf 131954818023470) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528037642281) (lf 1098986069003108364) (lf 66528037642281) (lf 66528037642281)) (lf 3506487) (lf 1117015865977405536))) (node (node (node (lf 1466515) (lf 8264916056523206393896) (lf 1466515) (lf 1466515)) (node (lf 59929625468941) (lf 1135017070146060352) (lf 59929625468941) (lf 59929625468941)) (node (lf 16443662547) (lf 9003074047650059616292) (lf 16443662547) (lf 16443662547)) (lf 878294296783290396)) (node (node (lf 7046766601) (lf 819749693805674540) (lf 7046766601) (lf 7046766601)) (node (lf 104576584825608357357961242) (lf 891816085010505788) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 891810588660383794) (lf 16980599027) (lf 16980599027)) (lf 1080958479508570156)) (node (node (lf 64324987412517) (lf 1008900880974053420) (lf 64324987412517) (lf 64324987412517)) (node (lf 1876163) (lf 1062970465587003400) (lf 1876163) (lf 1876163)) (node (lf 17249018049) (lf 8560280149878373056580) (lf 17249018049) (lf 17249018049)) (lf 1135014321366990912)) (node (node (lf 139100906021021) (lf 1135043453861691438) (lf 139100906021021) (lf 139100906021021)) (node (lf 136904835670185) (lf 127550328864780) (lf 136904835670185) (lf 136904835670185)) (lf 3227973) (lf 774704901304713244))) (node (node (node (lf 10478164998020239958042) (lf 864783491727261736) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 102158438020455122562727954) (lf 9298239982621621616704) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434528969722038816768052) (lf 7748515307749944885286) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 981891931620196380)) (node (node (lf 3020251149) (lf 94563100688428) (lf 3020251149) (lf 3020251149)) (node (lf 51133398294557) (lf 801730896981164040) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067180253) (lf 1098976173398622258) (lf 139105067180253) (lf 139105067180253)) (lf 131952334995502)) (node (node (lf 1499305) (lf 9150566939844758159404) (lf 1499305) (lf 1499305)) (node (lf 7047258149) (lf 882796790993436684) (lf 7047258149) (lf 7047258149)) (node (lf 3391763) (lf 9002956974950468698186) (lf 3391763) (lf 3391763)) (lf 119859854393420)) (node (node (lf 17181450428) (lf 131954818023476) (lf 17181450428) (lf 17181450428)) (node (lf 16040943819) (lf 6936741473815424745508) (lf 16040943819) (lf 16040943819)) (lf 3424599) (lf 837755296490618908)))) (node (node (node (node (lf 1597587) (lf 1080973872201596956) (lf 1597587) (lf 1597587)) (node (lf 1630279) (lf 109963377213494) (lf 1630279) (lf 1630279)) (node (lf 139104127590573) (lf 7305793448880598712356) (lf 139104127590573) (lf 139104127590573)) (lf 3285391)) (node (node (lf 1351717) (lf 109962437705768) (lf 1351717) (lf 1351717)) (node (lf 64327403610181) (lf 1117012567778066522) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712130775) (lf 8117414162626811232298) (lf 16712130775) (lf 16712130775)) (lf 1008913530189774888)) (node (node (lf 129753983303844) (lf 900822191598682156) (lf 129753983303844) (lf 129753983303844)) (node (lf 139103322218653) (lf 945853783786012680) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056863) (lf 9002956967253887303740) (lf 1056863) (lf 1056863)) (lf 981891933365026870)) (node (node (lf 137451571470514) (lf 105558217064494) (lf 137451571470514) (lf 137451571470514)) (node (lf 6912794663) (lf 945859281344233484) (lf 6912794663) (lf 6912794663)) (lf 3195179) (lf 1135023667417153620))) (node (node (node (lf 1188972292462395396) (lf 9150666010240467468316) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 14631395522) (lf 1116994970222952506) (lf 14631395522) (lf 14631395522)) (node (lf 13577380161132323242088) (lf 8707773020082839044132) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3375485)) (node (node (lf 1035927981128999074) (lf 9150539916047970631720) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 135254360342726) (lf 1117015860944044108) (lf 135254360342726) (lf 135254360342726)) (node (lf 136905775554793) (lf 8117414167024857743410) (lf 136905775554793) (lf 136905775554793)) (lf 878307491996762156)) (node (node (lf 1369155862459154472) (lf 9298023798844391161900) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 17248821469) (lf 1098986069003108360) (lf 17248821469) (lf 17248821469)) (node (lf 8658034801) (lf 8560199085085080240196) (lf 8658034801) (lf 8658034801)) (lf 105564055650368)) (node (node (lf 35738221912093) (lf 123151745384494) (lf 35738221912093) (lf 35738221912093)) (node (lf 13282196226605860028456) (lf 1062958370958917644) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3440955) (lf 1135043458626453624))) (node (node (node (lf 1745043) (lf 92362466770984) (lf 1745043) (lf 1745043)) (node (lf 1504262754990153798) (lf 1080969471202000960) (lf 1504262754990153798) (lf 1504262754990153798)) (node (lf 16846315731) (lf 7231925408891845099558) (lf 16846315731) (lf 16846315731)) (lf 89620667072540)) (node (node (lf 15637749925) (lf 94563100639276) (lf 15637749925) (lf 15637749925)) (node (lf 1126020867820241098) (lf 91262015340552) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 16846315739) (lf 7748542335944778924082) (lf 16846315739) (lf 16846315739)) (lf 10939170862)) (node (node (lf 1387172460931489842) (lf 1008900880974069804) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 1892547) (lf 846766893925957644) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 9003056050843736145988) (lf 3162371) (lf 3162371)) (lf 117661167280214)) (node (node (lf 139100905906333) (lf 1080966172666970164) (lf 139100905906333) (lf 139100905906333)) (node (lf 9150634525732254580904) (lf 1062970465587003404) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3162439) (lf 900814493943431196))) (node (node (node (lf 14832607389) (lf 1080956277062271016) (lf 14832607389) (lf 14832607389)) (node (lf 120410819158163) (lf 131954818023500) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028069) (lf 8707745999584586399782) (lf 139104933028069) (lf 139104933028069)) (lf 1116999920441557020)) (node (node (lf 59926403964965) (lf 981879282806980652) (lf 59926403964965) (lf 59926403964965)) (node (lf 68725987057749) (lf 990882084149297160) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719069) (lf 7305793462074738245692) (lf 141304224719069) (lf 141304224719069)) (lf 105564055535668)) (node (node (lf 16711688361) (lf 9150666019036560490540) (lf 16711688361) (lf 16711688361)) (node (lf 7852564549) (lf 846770192460890124) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 8707854105766852788298) (lf 3490077) (lf 3490077)) (lf 136352529055820)) (node (node (lf 614467) (lf 117653516156980) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 8707628904894762926116) (lf 15772246187) (lf 15772246187)) (lf 3490139) (lf 1080949679992504348)))) (node (node (node (node (lf 2483101701) (lf 1008892084881031196) (lf 2483101701) (lf 2483101701)) (node (lf 1035945575462789314) (lf 9150666024534118629430) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1135039063399415980) (lf 8117450188125295378468) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3277173)) (node (node (lf 95119098552453) (lf 1008916278968844328) (lf 95119098552453) (lf 95119098552453)) (node (lf 16443416787) (lf 1117024662405972080) (lf 16443416787) (lf 16443416787)) (node (lf 16577781975) (lf 882798991359115306) (lf 16577781975) (lf 16577781975)) (lf 1134999476013858856)) (node (node (lf 7449468971) (lf 8855274919476792344620) (lf 7449468971) (lf 7449468971)) (node (lf 1135030266232520860) (lf 1098976173398310920) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105595) (lf 8560280145480326545468) (lf 2105595) (lf 2105595)) (lf 878307492936286266)) (node (node (lf 35738222026805) (lf 1080969471201902638) (lf 35738222026805) (lf 35738222026805)) (node (lf 15638257831) (lf 1098981670956531724) (lf 15638257831) (lf 15638257831)) (lf 3211569) (lf 1117010368419266646))) (node (node (node (lf 2885787659) (lf 6862963506918730334248) (lf 2885787659) (lf 2885787659)) (node (lf 59928551710789) (lf 109964048302144) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175177961) (lf 9002956954059747770404) (lf 16175177961) (lf 16175177961)) (lf 3539325)) (node (node (lf 22542605918217) (lf 8265123222106065813544) (lf 22542605918217) (lf 22542605918217)) (node (lf 135254360342726) (lf 1008923970718318670) (lf 135254360342726) (lf 135254360342726)) (node (lf 17249018101) (lf 7748515314347014651954) (lf 17249018101) (lf 17249018101)) (lf 107213927055404)) (node (node (lf 133603213631667) (lf 963880282963492908) (lf 133603213631667) (lf 133603213631667)) (node (lf 876647) (lf 990907372917112840) (lf 876647) (lf 876647)) (node (lf 8657969217) (lf 8117513256112264724548) (lf 8657969217) (lf 8657969217)) (lf 963877535526600768)) (node (node (lf 68723570810925) (lf 1008922871206674478) (lf 68723570810925) (lf 68723570810925)) (node (lf 128108608430249) (lf 990902974870536204) (lf 128108608430249) (lf 128108608430249)) (lf 3375425) (lf 900812294920142876))) (node (node (node (lf 116558702723204) (lf 109962437443624) (lf 116558702723204) (lf 116558702723204)) (node (lf 1974497) (lf 8043735284817523802176) (lf 1974497) (lf 1974497)) (node (lf 2007157) (lf 9002812839971183280166) (lf 2007157) (lf 2007157)) (lf 878304192388087836)) (node (node (lf 129205167038635) (lf 1008900880973807660) (lf 129205167038635) (lf 129205167038635)) (node (lf 137453652033738) (lf 111055640559624) (lf 137453652033738) (lf 137453652033738)) (node (lf 16846119099) (lf 8707773027779420438578) (lf 16846119099) (lf 16846119099)) (lf 107215269134382)) (node (node (lf 11437512784544503578646) (lf 8265096202707324796972) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1925283) (lf 945846087204503564) (lf 1925283) (lf 1925283)) (node (lf 3211529) (lf 9002920943954426413126) (lf 3211529) (lf 3211529)) (lf 123158725681248)) (node (node (lf 1135012671898615964) (lf 954868679756480564) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 7315742795) (lf 1099008059235991564) (lf 7315742795) (lf 7315742795)) (lf 3162443) (lf 8855211860285916020764))) (node (node (node (lf 221207) (lf 8264961092519480180776) (lf 221207) (lf 221207)) (node (lf 8929188018558074372242) (lf 123158724870222) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040563618513108) (lf 990883183661350950) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 92369915854888)) (node (node (lf 7315234853) (lf 6863008545114027376684) (lf 7315234853) (lf 7315234853)) (node (lf 68725987057693) (lf 846767993437601800) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224522429) (lf 8117450201319434911804) (lf 141304224522429) (lf 141304224522429)) (lf 13086867508)) (node (node (lf 1531963) (lf 13422198830) (lf 1531963) (lf 1531963)) (node (lf 16443580645) (lf 990885382684229644) (lf 16443580645) (lf 16443580645)) (node (lf 3490079) (lf 1062964968028831826) (lf 3490079) (lf 3490079)) (lf 123158389325902)) (node (node (lf 1663171) (lf 138546787221556) (lf 1663171) (lf 1663171)) (node (lf 68727060930637) (lf 7748434241857140441124) (lf 68727060930637) (lf 68727060930637)) (lf 3440993) (lf 837755297698627612))))) (node (node (node (node (node (lf 155655) (lf 900825489059872796) (lf 155655) (lf 155655)) (node (lf 97926681115943859833552900) (lf 1117024657037197364) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 110016382146554406048989228) (lf 7231970443788607258660) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3162467)) (node (node (lf 303139) (lf 9150422822457658785832) (lf 303139) (lf 303139)) (node (lf 48933972369477) (lf 1080980472224153684) (lf 48933972369477) (lf 48933972369477)) (node (lf 1135043461982748884) (lf 9003056034351061729318) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 109964250382376)) (node (node (lf 59926403915789) (lf 7896026213243641315372) (lf 59926403915789) (lf 59926403915789)) (node (lf 139103322218715) (lf 1062940778772611080) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513900345131228) (lf 7748524327043827548220) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 123156241842228)) (node (node (lf 94905178124558541550600218) (lf 138546787024942) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906676901) (lf 891810587452260364) (lf 15906676901) (lf 15906676901)) (node (lf 3260709) (lf 1098999263142838360) (lf 3260709) (lf 3260709)) (lf 963886881576763476))) (node (node (node (lf 1351813) (lf 8265096193911231774748) (lf 1351813) (lf 1351813)) (node (lf 15638012103) (lf 9298023806540972556346) (lf 15638012103) (lf 15638012103)) (node (lf 7584210991) (lf 7748524313849688014884) (lf 7584210991) (lf 7584210991)) (lf 3424633)) (node (node (lf 1026913085091496068) (lf 1008898681950797864) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1761367) (lf 1080980466318344268) (lf 1761367) (lf 1761367)) (node (lf 66528306077785) (lf 1098971775352111146) (lf 66528306077785) (lf 66528306077785)) (lf 819749701120606252)) (node (node (lf 4362461225) (lf 864785691690139692) (lf 4362461225) (lf 4362461225)) (node (lf 778327) (lf 1098981670956531720) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 7748524331441874059332) (lf 2023663) (lf 2023663)) (lf 1008913531397734458)) (node (node (lf 68723570860085) (lf 117661166649390) (lf 68723570860085) (lf 68723570860085)) (node (lf 15503777959) (lf 990899676335603724) (lf 15503777959) (lf 15503777959)) (lf 3359031) (lf 1135026965952036954))) (node (node (node (lf 1204243) (lf 7822194198753371848744) (lf 1204243) (lf 1204243)) (node (lf 59929625468997) (lf 1008916280579457088) (lf 59929625468997) (lf 59929625468997)) (node (lf 7852679251) (lf 8560280132286187012132) (lf 7852679251) (lf 7852679251)) (lf 3539327)) (node (node (lf 2751766537) (lf 9298239969427482083368) (lf 2751766537) (lf 2751766537)) (node (lf 1549304248486510676) (lf 8265123247394833252438) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 8389615675) (lf 9002893911361545863218) (lf 8389615675) (lf 8389615675)) (lf 981891932693938220)) (node (node (lf 1089973376418857106) (lf 1135017068803883052) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1892581) (lf 129749620555784) (lf 1892581) (lf 1892581)) (node (lf 17249050817) (lf 1044942872669519940) (lf 17249050817) (lf 17249050817)) (lf 1080969474624847936)) (node (node (lf 139101174472891) (lf 1080987063388209198) (lf 139101174472891) (lf 139101174472891)) (node (lf 136905372803273) (lf 1062964968028782604) (lf 136905372803273) (lf 136905372803273)) (lf 3547567) (lf 8855193845887406506012))) (node (node (node (lf 1286173) (lf 1116985074618056744) (lf 1286173) (lf 1286173)) (node (lf 102158438020456222141603906) (lf 8855446067257749012544) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528305913909) (lf 8707709970787567370278) (lf 66528305913909) (lf 66528305913909)) (lf 107212853329948)) (node (node (lf 1417261) (lf 837764092583641132) (lf 1417261) (lf 1417261)) (node (lf 53332555816989) (lf 134148203315208) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852565098911132447113276) (lf 9002956961756329164850) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 119857706909742)) (node (node (lf 135252212596902) (lf 8855401020266358947884) (lf 135252212596902) (lf 135252212596902)) (node (lf 7315726437) (lf 1098968476816801804) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 9003002008747719229510) (lf 3178765) (lf 3178765)) (lf 13086867532)) (node (node (lf 1581121) (lf 13422395444) (lf 1581121) (lf 1581121)) (node (lf 16846266603) (lf 8117315080136474017828) (lf 16846266603) (lf 16846266603)) (lf 3162451) (lf 954848888547033116)))) (node (node (node (node (lf 1335429) (lf 9298023790048298139676) (lf 1335429) (lf 1335429)) (node (lf 1026930679425286276) (lf 7822284278442500816950) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139104396091621) (lf 8560136017098110894116) (lf 139104396091621) (lf 139104396091621)) (lf 3211625)) (node (node (lf 1368227) (lf 8855301938875533361192) (lf 1368227) (lf 1368227)) (node (lf 64327135158341) (lf 1080981571735781462) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986667575) (lf 8707664936990316838954) (lf 7986667575) (lf 7986667575)) (lf 963877533915988008)) (node (node (lf 130304812884133) (lf 9150404810258172526636) (lf 130304812884133) (lf 130304812884133)) (node (lf 139103053766813) (lf 882803388063301640) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872510601273245884) (lf 8560199080687033729084) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 107214598144054)) (node (node (lf 138001260109995) (lf 102259682132014) (lf 138001260109995) (lf 138001260109995)) (node (lf 9003074085041038983332) (lf 882808885621522444) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211559) (lf 9003056064037875679324) (lf 3211559) (lf 3211559)) (lf 1080980471888609364))) (node (node (node (lf 4764803079) (lf 8265105201110486532124) (lf 4764803079) (lf 4764803079)) (node (lf 99739700883462732043010058) (lf 1117002671233892410) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957436268774) (lf 7748542328248197529636) (lf 131957436268774) (lf 131957436268774)) (lf 3187075)) (node (node (lf 88859811084653856798556166) (lf 7896161319033439420456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 65426915254343) (lf 1008926169741606988) (lf 65426915254343) (lf 65426915254343)) (node (lf 13872496543863466164312) (lf 7231970451485188653106) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 864785690750451747)) (node (node (lf 7583670313) (lf 8265006130714777223212) (lf 7583670313) (lf 7583670313)) (node (lf 106390194929471084095537184) (lf 990899676335603720) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067569) (lf 7748542345840383574084) (lf 8658067569) (lf 8658067569)) (lf 109964250579008)) (node (node (lf 35738221977645) (lf 136352864600110) (lf 35738221977645) (lf 35738221977645)) (node (lf 13282196226605860044900) (lf 909835981346619404) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3522871) (lf 1135030264486920288))) (node (node (node (lf 1728659) (lf 8855211866882985787432) (lf 1728659) (lf 1728659)) (node (lf 61028197556295) (lf 954868679756578880) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 6936741474914936373286) (lf 16443662515) (lf 16443662515)) (lf 774708756574732316)) (node (node (lf 11342766245) (lf 837764092583591980) (lf 11342766245) (lf 11342766245)) (node (lf 104576584825608357357895706) (lf 945863679390810175) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 8117459203021131530290) (lf 16980599019) (lf 16980599019)) (lf 1080971124496269356)) (node (node (lf 64325524299813) (lf 1080958476085723180) (lf 64325524299813) (lf 64325524299813)) (node (lf 1876131) (lf 1098999263142838280) (lf 1876131) (lf 1876131)) (node (lf 17248952513) (lf 8707854102468317904964) (lf 17248952513) (lf 17248952513)) (lf 13423370316)) (node (node (lf 106115557073053) (lf 864791188308672564) (lf 106115557073053) (lf 106115557073053)) (node (lf 9150666052579048063176) (lf 129749620555788) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260741) (lf 6715389547731715719196))) (node (node (node (lf 85837127663781805736280076) (lf 109962437492776) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 120410953392339) (lf 116561655005260) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187076642734132) (lf 882796792335859750) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 1008913529384468508)) (node (node (lf 7315234859) (lf 94563234906156) (lf 7315234859) (lf 7315234859)) (node (lf 51133398229021) (lf 846766893925957640) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067180221) (lf 8560280139982768406578) (lf 139105067180221) (lf 139105067180221)) (lf 136350381572142)) (node (node (lf 16711606441) (lf 8855446056262632734764) (lf 16711606441) (lf 16711606441)) (node (lf 7852630117) (lf 1062940778772611084) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 990902974870650954) (lf 3375389) (lf 3375389)) (lf 123158389325900)) (node (node (lf 1597507) (lf 136352864600116) (lf 1597507) (lf 1597507)) (node (lf 16040943787) (lf 7231889378995314442276) (lf 16040943787) (lf 16040943787)) (lf 3277145) (lf 864776894657495068)))) (node (node (node (node (lf 106663500726404) (lf 1135017067730141212) (lf 106663500726404) (lf 106663500726404)) (node (lf 47834057990151) (lf 1008916279908368438) (lf 47834057990151) (lf 47834057990151)) (node (lf 1135039063399416036) (lf 7453367401470543560740) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3457393)) (node (node (lf 29140078370853) (lf 954873083440300072) (lf 29140078370853) (lf 29140078370853)) (node (lf 64327672045637) (lf 1080987069293920352) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130743) (lf 8707709972986590625834) (lf 16712130743) (lf 16712130743)) (lf 1080956280485314600)) (node (node (lf 129754989961386) (lf 837764093791649836) (lf 129754989961386) (lf 129754989961386)) (node (lf 139103053717661) (lf 97862440861704) (lf 139103053717661) (lf 139103053717661)) (node (lf 1007735) (lf 990895278289256508) (lf 1007735) (lf 1007735)) (lf 1008913531129298998)) (node (node (lf 137451571470506) (lf 954868679756480558) (lf 137451571470506) (lf 137451571470506)) (node (lf 16040927463) (lf 103359999082508) (lf 16040927463) (lf 16040927463)) (lf 3309867) (lf 981902379597906006))) (node (node (node (lf 1188972292462395396) (lf 774711497971826728) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 15705137346) (lf 1135009369000869946) (lf 15705137346) (lf 15705137346)) (node (lf 132507192107241) (lf 9002920925262728740900) (lf 132507192107241) (lf 132507192107241)) (lf 3391869)) (node (node (lf 126456052375714) (lf 9298113868637915480104) (lf 126456052375714) (lf 126456052375714)) (node (lf 14430126278) (lf 1117024657037197388) (lf 14430126278) (lf 14430126278)) (node (lf 16712130805) (lf 8560136024794692288562) (lf 16712130805) (lf 16712130805)) (lf 109962706837548)) (node (node (lf 1466419) (lf 109962706124844) (lf 1466419) (lf 1466419)) (node (lf 17181712604) (lf 111056580591624) (lf 17181712604) (lf 17181712604)) (node (lf 8658034785) (lf 8707773037675025088580) (lf 8658034785) (lf 8658034785)) (lf 107215269249088)) (node (node (lf 68723839311917) (lf 131948912148526) (lf 68723839311917) (lf 68723839311917)) (node (lf 136905372803303) (lf 1098987168514752524) (lf 136905372803303) (lf 136905372803303)) (lf 3506491) (lf 6346436651858344083484))) (node (node (node (lf 1286277) (lf 819747494782418984) (lf 1286277) (lf 1286277)) (node (lf 16175079625) (lf 1116998268757835840) (lf 16175079625) (lf 16175079625)) (node (lf 16846315699) (lf 7305712385186817523750) (lf 16846315699) (lf 16846315699)) (lf 107212853116956)) (node (node (lf 127554691580068) (lf 94563234857004) (lf 127554691580068) (lf 127554691580068)) (node (lf 120960977617098) (lf 93461307031560) (lf 120960977617098) (lf 120960977617098)) (node (lf 16846315707) (lf 909824987169898546) (lf 16846315707) (lf 16846315707)) (lf 100066497314862)) (node (node (lf 1387172460931489828) (lf 1080958476085739564) (lf 1387172460931489828) (lf 1387172460931489828)) (node (lf 1892515) (lf 882795691481792524) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 9003074065242245660740) (lf 3187075) (lf 3187075)) (lf 117661167542358)) (node (node (lf 864795044787617948) (lf 1135009369000722484) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9150666052579047833768) (lf 1098999263142838284) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3211591) (lf 774704902915325980))) (node (node (node (lf 14765490333) (lf 1116985074618105896) (lf 14765490333) (lf 14765490333)) (node (lf 133605361377491) (lf 136352864600140) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028053) (lf 9002893904764476096550) (lf 139104933028053) (lf 139104933028053)) (lf 1135014318951071772)) (node (node (lf 59926403964941) (lf 1008900880973856812) (lf 59926403964941) (lf 59926403964941)) (node (lf 53332555767837) (lf 1044925280483049480) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719037) (lf 7453367414664683094076) (lf 141304224719037) (lf 141304224719037)) (lf 107215269134388)) (node (node (lf 2040001) (lf 9298239971626505338924) (lf 2040001) (lf 2040001)) (node (lf 7852564517) (lf 882798990016725004) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 8707908148962381332554) (lf 3522845) (lf 3522845)) (lf 138551552344140)) (node (node (lf 680003) (lf 119852807847988) (lf 680003) (lf 680003)) (node (lf 1941613) (lf 7231925407792333471780) (lf 1941613) (lf 1941613)) (lf 3318163) (lf 1134992876326256668)))) (node (node (node (node (lf 4630585349) (lf 1116978477548535836) (lf 4630585349) (lf 4630585349)) (node (lf 117661167575234) (lf 900825491073138746) (lf 117661167575234) (lf 117661167575234)) (node (lf 1135037413930598572) (lf 8560172045895129923620) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3309941)) (node (node (lf 125905692598437) (lf 1080973873006903336) (lf 125905692598437) (lf 125905692598437)) (node (lf 14832804037) (lf 1135039060915486832) (lf 14832804037) (lf 14832804037)) (node (lf 16577781943) (lf 8117450191423830261802) (lf 16577781943) (lf 16577781943)) (lf 1135014319756378152)) (node (node (lf 11142328850567594852390) (lf 9150422824656682041388) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1135028616763703452) (lf 103359999082504) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105591) (lf 9003002003250161090620) (lf 2105591) (lf 2105591)) (lf 109964250529850)) (node (node (lf 35738222026797) (lf 1116998268757737518) (lf 35738222026797) (lf 35738222026797)) (node (lf 16040911047) (lf 891820483057057804) (lf 16040911047) (lf 16040911047)) (lf 3244337) (lf 1135024766928781398))) (node (node (node (lf 5033271307) (lf 7084324435803647606824) (lf 5033271307) (lf 5033271307)) (node (lf 42336231399437) (lf 109964048318528) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248952557) (lf 990882084149723172) (lf 17248952557) (lf 17248952557)) (lf 3359103)) (node (node (lf 57727112241189) (lf 8855446054063609479208) (lf 57727112241189) (lf 57727112241189)) (node (lf 53332287348821) (lf 8265105231896812109908) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249018089) (lf 882803389405626418) (lf 17249018089) (lf 17249018089)) (lf 94568939372588)) (node (node (lf 133603213598867) (lf 981894681473007660) (lf 133603213598867) (lf 133603213598867)) (node (lf 942183) (lf 1062964968028782600) (lf 942183) (lf 942183)) (node (lf 8657838145) (lf 8560235113882099269700) (lf 8657838145) (lf 8657838145)) (lf 981890282822516800)) (node (node (lf 68723570810909) (lf 1080980466318344238) (lf 68723570810909) (lf 68723570810909)) (node (lf 136905372803301) (lf 1044946171204288524) (lf 136905372803301) (lf 136905372803301)) (lf 3408193) (lf 756690504405811228))) (node (node (node (lf 5838921751) (lf 92364077383720) (lf 5838921751) (lf 5838921751)) (node (lf 16107962568) (lf 8265096213702441074752) (lf 16107962568) (lf 16107962568)) (node (lf 66528306159669) (lf 7453331373773036159014) (lf 66528306159669) (lf 66528306159669)) (lf 864780749122306076)) (node (node (lf 102266125508770) (lf 1080958476085477420) (lf 102266125508770) (lf 102266125508770)) (node (lf 1810525) (lf 5905678344) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 9002920932959310135346) (lf 2072701) (lf 2072701)) (lf 13423370286)) (node (node (lf 11437512784544503480342) (lf 8855392013067104190508) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1990851) (lf 90165859352588) (lf 1990851) (lf 1990851)) (node (lf 3227913) (lf 9002956972751445442630) (lf 3227913) (lf 3227913)) (lf 131954818703472)) (node (node (lf 532543) (lf 963875879145439284) (lf 532543) (lf 532543)) (node (lf 7315742763) (lf 6567788577942053109796) (lf 7315742763) (lf 7315742763)) (lf 3359055) (lf 9297933718055750565916))) (node (node (node (lf 10551960982613844508694) (lf 9150404808059149271080) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 8929206032956583854226) (lf 136352864600142) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982863588) (lf 1062940778773020710) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 878301994170105896)) (node (node (lf 4094009357) (lf 7084369473998944649260) (lf 4094009357) (lf 4094009357)) (node (lf 51132995575837) (lf 882796790993436680) (lf 51132995575837) (lf 51132995575837)) (node (lf 139104664527069) (lf 8560172059089269456956) (lf 139104664527069) (lf 139104664527069)) (lf 116561319460916)) (node (node (lf 67624059232307) (lf 5100699694) (lf 67624059232307) (lf 67624059232307)) (node (lf 15638241477) (lf 1044928579017981964) (lf 15638241477) (lf 15638241477)) (node (lf 3522847) (lf 1098993765584666706) (lf 3522847) (lf 3522847)) (lf 131954482479182)) (node (node (lf 1728707) (lf 963886874261880884) (lf 1728707) (lf 1728707)) (node (lf 68727060930605) (lf 801730899531415588) (lf 68727060930605) (lf 68727060930605)) (lf 3473761) (lf 8264979100320919928860))))) (node (node (node (node (node (lf 286739) (lf 864776895462899740) (lf 286739) (lf 286739)) (node (lf 125908377215173) (lf 1135039055815114804) (lf 125908377215173) (lf 125908377215173)) (node (lf 110016824868412175078228012) (lf 7453331372673524531236) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3195235)) (node (node (lf 319523) (lf 900825489865179176) (lf 319523) (lf 319523)) (node (lf 64327403610195) (lf 1117009269243183188) (lf 64327403610195) (lf 64327403610195)) (node (lf 2023543) (lf 9003074048749571244070) (lf 2023543) (lf 2023543)) (lf 92369916100648)) (node (node (lf 103915460059301) (lf 8043600165833586163756) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709890977949) (lf 882798990016725000) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513900345131196) (lf 9002902924058358759484) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 123158389325876)) (node (node (lf 103916399648939) (lf 109963377033262) (lf 103916399648939) (lf 103916399648939)) (node (lf 16443547845) (lf 945853783786012684) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 1062977062656868440) (lf 3309861) (lf 3309861)) (lf 981901280086278228))) (node (node (node (lf 1613957) (lf 8855392004271011168284) (lf 1613957) (lf 1613957)) (node (lf 15638012101) (lf 109963645648954) (lf 15638012101) (lf 15638012101)) (node (lf 7449731119) (lf 891802892078989348) (lf 7449731119) (lf 7449731119)) (lf 3449251)) (node (node (lf 1026915284114751620) (lf 1080956277062467624) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48934106587207) (lf 1117009263874179148) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950943320) (lf 8707908131370195288106) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 878301994438541356)) (node (node (lf 7583686697) (lf 7822284272944942678060) (lf 7583686697) (lf 7583686697)) (node (lf 778319) (lf 909834881834975240) (lf 778319) (lf 778319)) (node (lf 140754267586798) (lf 891820484265033796) (lf 140754267586798) (lf 140754267586798)) (lf 1080966176089964602)) (node (node (lf 33539064438813) (lf 119860189937710) (lf 33539064438813) (lf 33539064438813)) (node (lf 1908841) (lf 1044942872669356044) (lf 1908841) (lf 1908841)) (lf 3408183) (lf 1080987066810892384))) (node (node (node (lf 5570256915) (lf 7895981175048344272936) (lf 5570256915) (lf 5570256915)) (node (lf 51132458639373) (lf 1080973874617516096) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577896691) (lf 9003001990056021557284) (lf 16577896691) (lf 16577896691)) (lf 13423370275)) (node (node (lf 7046766629) (lf 9298275998224501112872) (lf 7046766629) (lf 7046766629)) (node (lf 1794139) (lf 9150666042126304673878) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 7453376416366379712562) (lf 8255135803) (lf 8255135803)) (lf 1008900885470511148)) (node (node (lf 33538661834789) (lf 954857684640301100) (lf 33538661834789) (lf 33538661834789)) (node (lf 1925349) (lf 134148203937800) (lf 1925349) (lf 1925349)) (node (lf 17249018097) (lf 1062957271447437380) (lf 17249018097) (lf 17249018097)) (lf 1080971125838446656)) (node (node (lf 103916399599773) (lf 1117015860944044078) (lf 103916399599773) (lf 103916399599773)) (node (lf 136905372803241) (lf 1098993765584617484) (lf 136905372803241) (lf 136905372803241)) (lf 3178821) (lf 9297915703657241051164))) (node (node (node (lf 33537051025421) (lf 1134999473395974184) (lf 33537051025421) (lf 33537051025421)) (node (lf 102157552558725185994768402) (lf 9150593972437638709312) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727329169461) (lf 9002857875967457067046) (lf 68727329169461) (lf 68727329169461)) (lf 954870333855924252)) (node (node (lf 3020251173) (lf 864785690750517292) (lf 3020251173) (lf 3020251173)) (node (lf 51133398294605) (lf 747687700647411720) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792886373586534460) (lf 990889780731117618) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 123156241842222)) (node (node (lf 12953510057) (lf 9150548925446248644652) (lf 12953510057) (lf 12953510057)) (node (lf 7852597349) (lf 801731996492808204) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 945866978328461386) (lf 3244301) (lf 3244301)) (lf 116561319460940)) (node (node (lf 11806492703664705601568) (lf 116561655005236) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906726091) (lf 8560036937906308562980) (lf 15906726091) (lf 15906726091)) (lf 3195219) (lf 1080949679992455196)))) (node (node (node (node (lf 1597573) (lf 109961632383004) (lf 1597573) (lf 1597573)) (node (lf 8412670170696942895236) (lf 7896071254737473241142) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132507057823917) (lf 8707709969688055742500) (lf 132507057823917) (lf 132507057823917)) (lf 3309929)) (node (node (lf 1400995) (lf 9298023796645367906344) (lf 1400995) (lf 1400995)) (node (lf 51133264076869) (lf 1117010368754810966) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130803) (lf 7453331375972059414570) (lf 16712130803) (lf 16712130803)) (lf 981877088682983464)) (node (node (lf 103365704237220) (lf 9297978762848117375020) (lf 103365704237220) (lf 103365704237220)) (node (lf 139103322218709) (lf 891810587452260360) (lf 139103322218709) (lf 139103322218709)) (node (lf 1056891) (lf 8707773033276978577468) (lf 1056891) (lf 1056891)) (lf 954870335600754742)) (node (node (lf 103366643826858) (lf 954865381221548078) (lf 103366643826858) (lf 103366643826858)) (node (lf 7047274567) (lf 891816085010481164) (lf 7047274567) (lf 7047274567)) (node (lf 3227943) (lf 9003074085033454960744) (lf 3227943) (lf 3227943)) (lf 1117009266760155220))) (node (node (node (lf 4765048839) (lf 8265123215508996046876) (lf 4765048839) (lf 4765048839)) (node (lf 99740291233316286277107722) (lf 954865381221695546) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1974385) (lf 909817290588504100) (lf 1974385) (lf 1974385)) (lf 3219847)) (node (node (lf 100066833784994) (lf 8265096200508301541416) (lf 100066833784994) (lf 100066833784994)) (node (lf 48934106488855) (lf 1135026961187029068) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872528070710259417176) (lf 7453331380370105925682) (lf 13872528070710259417176) (lf 13872528070710259417176)) (lf 864785697394393132)) (node (node (lf 7583834157) (lf 8855301941074556616748) (lf 7583834157) (lf 7583834157)) (node (lf 12987084341976450695200) (lf 1044942872669356040) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067553) (lf 909834882774548548) (lf 8658067553) (lf 8658067553)) (lf 105564055633984)) (node (node (lf 35738221977629) (lf 138551887888430) (lf 35738221977629) (lf 35738221977629)) (node (lf 13282160193960349040680) (lf 108857557303308) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3359035) (lf 1117024662070427760))) (node (node (node (lf 14161436819) (lf 9150359772062875484200) (lf 14161436819) (lf 14161436819)) (node (lf 12322920488879339946054) (lf 963875879145537600) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577880275) (lf 8707628905994274553894) (lf 16577880275) (lf 16577880275)) (lf 878296495806578716)) (node (node (lf 128104447402149) (lf 864785690750468140) (lf 128104447402149) (lf 128104447402149)) (node (lf 121510733439179) (lf 1098993765584617535) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 8560181060790966075442) (lf 16980599003) (lf 16980599003)) (lf 1116987276527599660)) (node (node (lf 1387141674136125476) (lf 1116987273641558060) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 1925351) (lf 1099008059235991560) (lf 1925351) (lf 1925351)) (node (lf 17248821441) (lf 9003002007648207601732) (lf 17248821441) (lf 17248821441)) (lf 13423370318)) (node (node (lf 139101174472877) (lf 864793387331960884) (lf 139101174472877) (lf 139101174472877)) (node (lf 9150666052579048063144) (lf 134148203937804) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3293509) (lf 6862963500321660567580))) (node (node (node (lf 10478164998020038606860) (lf 92364077432872) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 133605092925651) (lf 119860189937740) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028083) (lf 8117450189224807006246) (lf 139104933028083) (lf 139104933028083)) (lf 1080953531236483100)) (node (node (lf 33538124898341) (lf 954857684640104492) (lf 33538124898341) (lf 33538124898341)) (node (lf 68725718605853) (lf 882795691481792520) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067049149) (lf 9003001997752602951730) (lf 139105067049149) (lf 139105067049149)) (lf 136352529055790)) (node (node (lf 2039991) (lf 9150593961442522431532) (lf 2039991) (lf 2039991)) (node (lf 7315693637) (lf 1098969576328445964) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 1062960569982320714) (lf 3391773) (lf 3391773)) (lf 131952334995532)) (node (node (lf 565315) (lf 138551887888436) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 765702102512386084) (lf 16846250187) (lf 16846250187)) (lf 3359067) (lf 109961632186396)))) (node (node (node (node (lf 1089541) (lf 954848888547278876) (lf 1089541) (lf 1089541)) (node (lf 12027736550504384708614) (lf 1080963973643862070) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9298240007368016167084) (lf 7748515306650433257508) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3482023)) (node (node (lf 88255274378863047984037892) (lf 963880282695057448) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14832804051) (lf 1117015866312949856) (lf 14832804051) (lf 14832804051)) (node (lf 16577880279) (lf 9002857878166480322602) (lf 16577880279) (lf 16577880279)) (lf 1080971124227833896)) (node (node (lf 129754989961380) (lf 7822257251347178405932) (lf 129754989961380) (lf 129754989961380)) (node (lf 1135030266232520916) (lf 990889780730806280) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1007727) (lf 1044938474623008828) (lf 1007727) (lf 1007727)) (lf 1116999922186387510)) (node (node (lf 137451504287914) (lf 963875879145439278) (lf 137451504287914) (lf 137451504287914)) (node (lf 16577798375) (lf 1044938474622779404) (lf 16577798375) (lf 16577798375)) (lf 3326251) (lf 1008923977362178134))) (node (node (node (lf 145138219294726) (lf 774711498374479912) (lf 145138219294726) (lf 145138219294726)) (node (lf 128657491845314) (lf 8265105217603160948794) (lf 128657491845314) (lf 128657491845314)) (node (lf 16175194349) (lf 945846087607533604) (lf 16175194349) (lf 16175194349)) (lf 3416479)) (node (node (lf 1384489) (lf 8265105207707556298792) (lf 1384489) (lf 1384489)) (node (lf 16510542034) (lf 1135039055815114828) (lf 16510542034) (lf 16510542034)) (node (lf 16712130793) (lf 7305793456577180106802) (lf 16712130793) (lf 16712130793)) (lf 109964250415148)) (node (node (lf 32439284441139) (lf 109962706141228) (lf 32439284441139) (lf 32439284441139)) (node (lf 876645) (lf 990902974870536200) (lf 876645) (lf 876645)) (node (lf 8658034753) (lf 9002920942854914785348) (lf 8658034753) (lf 8658034753)) (lf 954868685058244672)) (node (node (lf 68723839311901) (lf 136347495530542) (lf 68723839311901) (lf 68723839311901)) (node (lf 132506789404841) (lf 945866977925742604) (lf 132506789404841) (lf 132506789404841)) (lf 3522875) (lf 756690502392545308))) (node (node (node (lf 1745053) (lf 837761893560336424) (lf 1745053) (lf 1745053)) (node (lf 1843401) (lf 954868679756595264) (lf 1843401) (lf 1843401)) (node (lf 16309182643) (lf 7453286337776762372134) (lf 16309182643) (lf 16309182643)) (lf 878301993364799516)) (node (node (lf 32438747504683) (lf 954857684640055340) (lf 32438747504683) (lf 32438747504683)) (node (lf 137453719216338) (lf 103358119641096) (lf 137453719216338) (lf 137453719216338)) (node (lf 16846250203) (lf 8117477217419641045042) (lf 16846250203) (lf 16846250203)) (lf 102265520603182)) (node (node (lf 30239992635415) (lf 1116987273641574444) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990891) (lf 891802890870751244) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 909835982286176326) (lf 3219847) (lf 3219847)) (lf 119860190797914)) (node (node (lf 1135012671898730652) (lf 109964048203828) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 9150666052578913616040) (lf 1062977062656868364) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3260743) (lf 7822194192156302082076))) (node (node (node (lf 270363) (lf 1134999473396023336) (lf 270363) (lf 270363)) (node (lf 120410953375891) (lf 138551887888460) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641205973) (lf 8117513239619590307878) (lf 136905641205973) (lf 136905641205973)) (lf 774711505823563816)) (node (node (lf 4094009381) (lf 1080958476085526572) (lf 4094009381) (lf 4094009381)) (node (lf 68725987057741) (lf 1062939679260966920) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304224653533) (lf 7748515319844572790844) (lf 141304224653533) (lf 141304224653533)) (lf 13423370292)) (node (node (lf 2039977) (lf 9298276000423524368428) (lf 2039977) (lf 2039977)) (node (lf 6778560549) (lf 891806189405683724) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 9003074068540780544074) (lf 3359007) (lf 3359007)) (lf 116561319460942)) (node (node (lf 1614019) (lf 123151745384500) (lf 1614019) (lf 1614019)) (node (lf 68727060930667) (lf 7305712384087305895972) (lf 68727060930667) (lf 68727060930667)) (lf 3375457) (lf 7084387479601361141788)))) (node (node (node (node (lf 2483134469) (lf 1134992876326453276) (lf 2483134469) (lf 2483134469)) (node (lf 126457260597442) (lf 864793388137316410) (lf 126457260597442) (lf 126457260597442)) (node (lf 1135039063399366828) (lf 8707745998485074772004) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3252619)) (node (node (lf 774711505958748292) (lf 1117002670025932840) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 16443482325) (lf 1135043458961997944) (lf 16443482325) (lf 16443482325)) (node (lf 16577650871) (lf 8707746001783609655338) (lf 16577650871) (lf 16577650871)) (lf 94568939110444)) (node (node (lf 3154485289) (lf 9297996777246626889772) (lf 3154485289) (lf 3154485289)) (node (lf 1135030266232471708) (lf 990895278289027080) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2105583) (lf 8707908141265799938108) (lf 2105583) (lf 2105583)) (lf 107214866579514)) (node (node (lf 35738222026781) (lf 1135012667535654958) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040911015) (lf 909834881834975244) (lf 16040911015) (lf 16040911015)) (lf 3375413) (lf 1008926176385433690))) (node (node (node (lf 42334217805837) (lf 900814494748737576) (lf 42334217805837) (lf 42334217805837)) (node (lf 59929625469003) (lf 954873085050912832) (lf 59929625469003) (lf 59929625469003)) (node (lf 17248952553) (lf 1044925280483475492) (lf 17248952553) (lf 17248952553)) (lf 3383707)) (node (node (lf 2751782921) (lf 9150593959243499175976) (lf 2751782921) (lf 2751782921)) (node (lf 66526426882133) (lf 8265123246295321624660) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315284712) (lf 8117450195821876772914) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 954870334929666092)) (node (node (lf 837769598262853778) (lf 1008916279237279788) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 942187) (lf 1098993765584617480) (lf 942187) (lf 942187)) (node (lf 17249050873) (lf 8707809066472044118084) (lf 17249050873) (lf 17249050873)) (lf 981891934036115520)) (node (node (lf 68723570745373) (lf 1117009263874179118) (lf 68723570745373) (lf 68723570745373)) (node (lf 132506789388489) (lf 1062960569982205964) (lf 132506789388489) (lf 132506789388489)) (lf 3440961) (lf 7822176177757792567324))) (node (node (node (lf 3959660571) (lf 954855485616799784) (lf 3959660571) (lf 3959660571)) (node (lf 1728595) (lf 8855392024062220468288) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 846767995316830246) (lf 68727597867093) (lf 68727597867093)) (lf 878307490923020316)) (node (node (lf 128654404575394) (lf 1116987273641312300) (lf 128654404575394) (lf 128654404575394)) (node (lf 53332555817045) (lf 120952453169160) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727732084797) (lf 945853784188928050) (lf 68727732084797) (lf 68727732084797)) (lf 10939367470)) (node (node (lf 12282388647) (lf 9150539918246993887276) (lf 12282388647) (lf 12282388647)) (node (lf 1990819) (lf 990882084149297164) (lf 1990819) (lf 1990819)) (node (lf 3260681) (lf 990900775847395398) (lf 3260681) (lf 3260681)) (lf 136352864952440)) (node (node (lf 516155) (lf 1080969471201902644) (lf 516155) (lf 516155)) (node (lf 7449960523) (lf 6936723459416915230756) (lf 7449960523) (lf 7449960523)) (lf 3408207) (lf 837755296490569756))) (node (node (node (lf 4362346525) (lf 900822191330246696) (lf 4362346525) (lf 4362346525)) (node (lf 8929206034056095482002) (lf 963886881912307796) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863572) (lf 1098969576328855590) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 837761900606865448)) (node (node (lf 7315365933) (lf 900819992575393836) (lf 7315365933) (lf 7315365933)) (node (lf 68725718556701) (lf 91265370996744) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664527037) (lf 8707746011679214305340) (lf 139104664527037) (lf 139104664527037)) (lf 117660831105076)) (node (node (lf 67623924949035) (lf 116553870114862) (lf 67623924949035) (lf 67623924949035)) (node (lf 15638241445) (lf 1062942977795899404) (lf 15638241445) (lf 15638241445)) (node (lf 3178789) (lf 9003002015344788996178) (lf 3178789) (lf 3178789)) (lf 136352529055822)) (node (node (lf 11953868503918561476612) (lf 1008922871206674484) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 62129722466349) (lf 8117369123332002562084) (lf 62129722466349) (lf 62129722466349)) (lf 3490145) (lf 8855274910680699322396))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7822284264148849655836) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026937276696404162) (lf 900825490804703286) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 132507057873069) (lf 846766895805202468) (lf 132507057873069) (lf 132507057873069)) (lf 3260771)) (node (node (lf 352291) (lf 864783492532666408) (lf 352291) (lf 352291)) (node (lf 51132995625029) (lf 1135023667752697940) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147479) (lf 6936777505910978658346) (lf 8121147479) (lf 8121147479)) (lf 107213658636328)) (node (node (lf 130303739125925) (lf 8264961094718503436332) (lf 130303739125925) (lf 130303739125925)) (node (lf 139103053766869) (lf 93464394285064) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445872513899808129212) (lf 7748542341442337062972) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 138551552344116)) (node (node (lf 138001394393267) (lf 100060658843694) (lf 138001394393267) (lf 138001394393267)) (node (lf 16443547813) (lf 990889780730806284) (lf 16443547813) (lf 16443547813)) (node (lf 3326245) (lf 1099005860212703320) (lf 3326245) (lf 3326245)) (lf 1008922875703066708))) (node (node (node (lf 13221798021) (lf 9150539909450900865052) (lf 13221798021) (lf 13221798021)) (node (lf 127556839325892) (lf 954873084648259642) (lf 127556839325892) (lf 127556839325892)) (node (lf 16175194347) (lf 8117459195324550135844) (lf 16175194347) (lf 16175194347)) (lf 3506553)) (node (node (lf 1368103) (lf 1116985074618302504) (lf 1368103) (lf 1368103)) (node (lf 65426915254355) (lf 1135023662652096588) (lf 65426915254355) (lf 65426915254355)) (node (lf 13872528070710259515496) (lf 9003056036550084984874) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 837764099630121004)) (node (node (lf 7583834159) (lf 7896071249239915102252) (lf 7583834159) (lf 7583834159)) (node (lf 1843297) (lf 945863679390810120) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 8707755023276515573828) (lf 2105473) (lf 2105473)) (lf 1116999922454822970)) (node (node (lf 68723570860077) (lf 123158724870190) (lf 68723570860077) (lf 68723570860077)) (node (lf 66528037642343) (lf 1062957271447273484) (lf 66528037642343) (lf 66528037642343)) (lf 3424567) (lf 1080987068958376032))) (node (node (node (lf 10109185075051814371347) (lf 8043555127638289121320) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 59928551661581) (lf 1117002671636545600) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846332147) (lf 8707908128071660404772) (lf 16846332147) (lf 16846332147)) (lf 756694358065217564)) (node (node (lf 57727112224777) (lf 94561490026540) (lf 57727112224777) (lf 57727112224777)) (node (lf 104575551798932480008470554) (lf 9150666047623862812768) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114248065300118170422165562) (lf 7748524321546269409330) (lf 114248065300118170422165562) (lf 114248065300118170422165562)) (lf 1008913530458210348)) (node (node (lf 64325524299827) (lf 981879282807177260) (lf 64325524299827) (lf 64325524299827)) (node (lf 1990885) (lf 1044956066809085960) (lf 1990885) (lf 1990885)) (node (lf 17249018081) (lf 1098986069003272260) (lf 17249018081) (lf 17249018081)) (lf 1135012670153392192)) (node (node (lf 139100906021037) (lf 1117024657037197358) (lf 139100906021037) (lf 139100906021037)) (node (lf 132506789159081) (lf 120952453791756) (lf 132506789159081) (lf 132506789159081)) (lf 3195205) (lf 774704900902060060))) (node (node (node (lf 33537319477261) (lf 837761893560385576) (lf 33537319477261) (lf 33537319477261)) (node (lf 102158438002440724053245970) (lf 9150666030031676768320) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187077582389332) (lf 7453367402570055188518) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 963877533110681628)) (node (node (lf 4094009387) (lf 109962705928236) (lf 4094009387) (lf 4094009387)) (node (lf 68725718605909) (lf 765702099425329160) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245805) (lf 1044932977064869938) (lf 139105067245805) (lf 139105067245805)) (lf 123158389325870)) (node (node (lf 1581239) (lf 8855419034664868462636) (lf 1581239) (lf 1581239)) (node (lf 7047258181) (lf 846767993437601804) (lf 7047258181) (lf 7047258181)) (node (lf 3326221) (lf 8707809069770579001418) (lf 3326221) (lf 3326221)) (lf 117660831105100)) (node (node (lf 17248559293) (lf 123158724870196) (lf 17248559293) (lf 17248559293)) (node (lf 15906726059) (lf 9002758795676143108132) (lf 15906726059) (lf 15906726059)) (lf 3408215) (lf 1116978477548290076)))) (node (node (node (node (lf 1335443) (lf 1008916278163537948) (lf 1335443) (lf 1335443)) (node (lf 1026937276495052932) (lf 8265006136212335362102) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 139104396091565) (lf 9002857874867945439268) (lf 139104396091565) (lf 139104396091565)) (lf 3244397)) (node (node (lf 1466531) (lf 109962437689384) (lf 1466531) (lf 1466531)) (node (lf 64327672078421) (lf 1008926176720978010) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712130791) (lf 846770194340085802) (lf 16712130791) (lf 16712130791)) (lf 1008898686447255592)) (node (node (lf 1062952877763674276) (lf 7084387488397454164012) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 123709890928797) (lf 909824986230177800) (lf 123709890928797) (lf 123709890928797)) (node (lf 1056887) (lf 9002920938456868274236) (lf 1056887) (lf 1056887)) (lf 963877534855512118)) (node (node (lf 1126003273486450858) (lf 109964048203822) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 7047274535) (lf 909830483788398604) (lf 7047274535) (lf 7047274535)) (lf 3309863) (lf 1117009268907638868))) (node (node (node (lf 145136138895364) (lf 9298140883638609985564) (lf 145136138895364) (lf 145136138895364)) (node (lf 99740291233317385788735498) (lf 1080966172667117626) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584194665) (lf 8117477209723059650596) (lf 7584194665) (lf 7584194665)) (lf 3277179)) (node (node (lf 126455112851618) (lf 8855392010868080934952) (lf 126455112851618) (lf 126455112851618)) (node (lf 103367511432038939215151126) (lf 1080987063388209228) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872528070710125199448) (lf 846774592386596914) (lf 13872528070710125199448) (lf 13872528070710125199448)) (lf 864785690951942188)) (node (node (lf 7583834153) (lf 9150449846254446313516) (lf 7583834153) (lf 7583834153)) (node (lf 12987084341976450662432) (lf 1062957271447273480) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658067521) (lf 8117477227315245695044) (lf 8658067521) (lf 8658067521)) (lf 107215269232704)) (node (node (lf 68723839311925) (lf 116553870311470) (lf 68723839311925) (lf 68723839311925)) (node (lf 13282196222757368004648) (lf 990900775847247884) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3391803) (lf 1135039060579942512))) (node (node (node (lf 1286291) (lf 9297933724652820332584) (lf 1286291) (lf 1286291)) (node (lf 1504262754990153802) (lf 1008911876090331200) (lf 1504262754990153802) (lf 1504262754990153802)) (node (lf 16577880243) (lf 6936777503711955402790) (lf 16577880243) (lf 16577880243)) (lf 89620667023388)) (node (node (lf 15637749927) (lf 109962705879084) (lf 15637749927) (lf 15637749927)) (node (lf 138003542139083) (lf 90162369495048) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980598971) (lf 9002902918560800620594) (lf 16980598971) (lf 16980598971)) (lf 1135001675037114412)) (node (node (lf 11363716799950764785700) (lf 1135001672419475500) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1990887) (lf 765702099425329164) (lf 1990887) (lf 1990887)) (node (lf 9482761497348356702400) (lf 8707908145663846449220) (lf 9482761497348356702400) (lf 9482761497348356702400)) (lf 116561655914580)) (node (node (lf 139101174472861) (lf 1008908577555300404) (lf 139101174472861) (lf 139101174472861)) (node (lf 8855486620552901755048) (lf 1044956066809085964) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342661) (lf 7084324429206577840156))) (node (node (node (lf 10478164998020239958028) (lf 1008898681950601256) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 118211795902611) (lf 123158724870220) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641320661) (lf 8560172046994641551398) (lf 136905641320661) (lf 136905641320661)) (lf 1080971123422527516)) (node (node (lf 24741897609229) (lf 963864884029063212) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332555767885) (lf 90165859352584) (lf 53332555767885) (lf 53332555767885)) (node (lf 141304224719085) (lf 9003056040948131495986) (lf 141304224719085) (lf 141304224719085)) (lf 138549404860462)) (node (node (lf 1581225) (lf 9298167914032467279916) (lf 1581225) (lf 1581225)) (node (lf 7315693605) (lf 801734195516096524) (lf 7315693605) (lf 7315693605)) (node (lf 3440925) (lf 1098989367538155594) (lf 3440925) (lf 3440925)) (lf 131954482479180)) (node (node (lf 581699) (lf 116553870311476) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 8560054952304818077732) (lf 16846250155) (lf 16846250155)) (lf 3391835) (lf 1008892084880834588)))) (node (node (node (node (lf 872488965) (lf 981870486714155036) (lf 872488965) (lf 872488965)) (node (lf 127008023060679) (lf 8265105215404137693238) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080994218402152620) (lf 882795692824231972) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3178869)) (node (node (lf 88255274414894044026257412) (lf 981894681204572200) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14295916741) (lf 1135030264822464608) (lf 14295916741) (lf 14295916741)) (node (lf 16577880247) (lf 7748515309948968140842) (lf 16577880247) (lf 16577880247)) (lf 1116999921246863400)) (node (node (lf 3154468903) (lf 8264979109117012951084) (lf 3154468903) (lf 3154468903)) (node (lf 1008927827197329564) (lf 1044932977064558600) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 115457138689183988937637950) (lf 1098981670956761148) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 864793393975787578)) (node (node (lf 1548349) (lf 1008911876090232878) (lf 1548349) (lf 1548349)) (node (lf 15638257863) (lf 1062952873400696844) (lf 15638257863) (lf 15638257863)) (lf 3359023) (lf 1080981571400237142))) (node (node (node (lf 145138219294724) (lf 6715389554328785485864) (lf 145138219294724) (lf 145138219294724)) (node (lf 51132458688581) (lf 9150566947541339553850) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194345) (lf 8117513238520078680100) (lf 16175194345) (lf 16175194345)) (lf 3506557)) (node (node (lf 2751782949) (lf 9150548923247225389096) (lf 2751782949) (lf 2751782949)) (node (lf 16510542022) (lf 1135043453861691468) (lf 16510542022) (lf 16510542022)) (node (lf 141303956283625) (lf 7453367409167124955186) (lf 141303956283625) (lf 141303956283625)) (lf 94568939356204)) (node (node (lf 102816619585683) (lf 954873083708735532) (lf 102816619585683) (lf 102816619585683)) (node (lf 942181) (lf 1062960569982205960) (lf 942181) (lf 942181)) (node (lf 8657969249) (lf 945863679793578052) (lf 8657969249) (lf 8657969249)) (lf 954870336271843392)) (node (node (lf 33538661785629) (lf 138546787221550) (lf 33538661785629) (lf 33538661785629)) (node (lf 136904835915977) (lf 111056580591628) (lf 136904835915977) (lf 136904835915977)) (lf 3350935) (lf 756690502795198492))) (node (node (node (lf 1745029) (lf 864783491727212584) (lf 1745029) (lf 1745029)) (node (lf 1974473) (lf 7896161332227578953792) (lf 1974473) (lf 1974473)) (node (lf 9224480056519836713138) (lf 8707664934791293583398) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 837759151358033948)) (node (node (lf 90068884478223274941366282) (lf 963864884029014060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 137453719216330) (lf 107756703023112) (lf 137453719216330) (lf 137453719216330)) (node (lf 16846250171) (lf 8560199075189475590194) (lf 16846250171) (lf 16846250171)) (lf 105564055535662)) (node (node (lf 11437512784544503578662) (lf 7896161321232462676012) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1925315) (lf 909817289648668684) (lf 1925315) (lf 1925315)) (node (lf 3178761) (lf 8707773038774536716358) (lf 3178761) (lf 3178761)) (lf 123158725419104)) (node (node (lf 1135011022429847708) (lf 105558217064500) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1925227) (lf 1099005860212703244) (lf 1925227) (lf 1925227)) (lf 3342663) (lf 8264916049926136627228))) (node (node (node (lf 270359) (lf 900819992306958376) (lf 270359) (lf 270359)) (node (lf 8043744303020015894674) (lf 116561655005262) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664461525) (lf 9002956955159259398182) (lf 139104664461525) (lf 139104664461525)) (lf 878296496611885096)) (node (node (lf 3020201997) (lf 1135001672419278892) (lf 3020201997) (lf 3020201997)) (node (lf 53332555702301) (lf 801731996492808200) (lf 53332555702301) (lf 53332555702301)) (node (lf 141304224653501) (lf 882808886963765308) (lf 141304224653501) (lf 141304224653501)) (lf 13086851124)) (node (node (lf 136352328237224) (lf 105557411659822) (lf 136352328237224) (lf 136352328237224)) (node (lf 15906709733) (lf 945849385739436044) (lf 15906709733) (lf 15906709733)) (node (lf 3408159) (lf 990907372917162066) (lf 3408159) (lf 3408159)) (lf 117660831105102)) (node (node (lf 1630403) (lf 131948912148532) (lf 1630403) (lf 1630403)) (node (lf 62129722662989) (lf 7453286336677250744356) (lf 62129722662989) (lf 62129722662989)) (lf 3408225) (lf 900822190524940316)))) (node (node (node (node (lf 4630618117) (lf 7896161312436369653788) (lf 4630618117) (lf 4630618117)) (node (lf 126458200121538) (lf 7822284280641524072506) (lf 126458200121538) (lf 126458200121538)) (node (lf 1957999) (lf 9002893903664964468772) (lf 1957999) (lf 1957999)) (lf 3375481)) (node (node (lf 1026915284316102818) (lf 1135017068535447592) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 16443416773) (lf 981901273039798348) (lf 16443416773) (lf 16443416773)) (node (lf 9150697582724241866934) (lf 9002893906963499352106) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 94568939159596)) (node (node (lf 4362461229) (lf 900825490133614636) (lf 4362461229) (lf 4362461229)) (node (lf 794719) (lf 1044938474622779400) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 9003074060844199149628) (lf 2056439) (lf 2056439)) (lf 954870335869190202)) (node (node (lf 68723839311931) (lf 13422395438) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577781959) (lf 945863679390810124) (lf 16577781959) (lf 16577781959)) (lf 3391797) (lf 1080983770423492698))) (node (node (node (lf 9887652997285959254020) (lf 774711499985092648) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 51132458688525) (lf 963880284305670208) (lf 51132458688525) (lf 51132458688525)) (node (lf 1153054011731837160) (lf 1062939679261392932) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3408255)) (node (node (lf 7046766631) (lf 9298167911833444024360) (lf 7046766631) (lf 7046766631)) (node (lf 66526963769431) (lf 8855446078252865290324) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056315) (lf 8560172053591711318066) (lf 2056315) (lf 2056315)) (lf 963877534184423468)) (node (node (lf 1089973376620322978) (lf 1080973873275338796) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 876579) (lf 120952453791752) (lf 876579) (lf 876579)) (node (lf 17249050865) (lf 9002956971651933814852) (lf 17249050865) (lf 17249050865)) (lf 1008911880586788928)) (node (node (lf 106115557187757) (lf 1080981565829988398) (lf 106115557187757) (lf 106115557187757)) (node (lf 132506789388457) (lf 1098989367538040844) (lf 132506789388457) (lf 132506789388457)) (lf 3506497) (lf 8043537106642709839900))) (node (node (node (lf 6107144219) (lf 1008898681950552104) (lf 6107144219) (lf 6107144219)) (node (lf 50033618231379) (lf 8265105220901695832128) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867061) (lf 8117414160427787976742) (lf 68727597867061) (lf 68727597867061)) (lf 109964250284060)) (node (node (lf 1053944578930204834) (lf 1135001672419229740) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 53332555817037) (lf 127550328242184) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792889672658288700) (lf 8117513246216660074546) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 116559171977262)) (node (node (lf 16577388723) (lf 9298113870836938735660) (lf 16577388723) (lf 16577388723)) (node (lf 8929278100447367282850) (lf 1044925280483049484) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 1062958370959065158) (lf 3293449) (lf 3293449)) (lf 136352865214584)) (node (node (lf 516151) (lf 1116998268757737524) (lf 516151) (lf 516151)) (node (lf 8255266891) (lf 7231871364596804927524) (lf 8255266891) (lf 8255266891)) (lf 3490127) (lf 864776894657445916))) (node (node (node (lf 6509830173) (lf 837761894768394280) (lf 6509830173) (lf 6509830173)) (node (lf 1744981) (lf 981901280421822548) (lf 1744981) (lf 1744981)) (node (lf 1117027414004498644) (lf 8560280133385698639910) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 864783498371137576)) (node (node (lf 7315234829) (lf 819749695282135084) (lf 7315234829) (lf 7315234829)) (node (lf 68725718491165) (lf 990883183660941320) (lf 68725718491165) (lf 68725718491165)) (node (lf 139104664395965) (lf 9002893916859104002108) (lf 139104664395965) (lf 139104664395965)) (lf 119857706909748)) (node (node (lf 94902964506261946789871642) (lf 131948911951918) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16443613413) (lf 1098971775351734284) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 9003074072938827055186) (lf 3195173) (lf 3195173)) (lf 138551552344142)) (node (node (lf 11953940561512599404548) (lf 1080980466318344244) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 68726792233005) (lf 8560090981101837107236) (lf 68726792233005) (lf 68726792233005)) (lf 3514795) (lf 9150422815860589019164))))))
set_option maxRecDepth 524288 in
private def p19871 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8661d182188b6f16dc31b4db989b20b5a6ccc523056d364618883329b1f375c03546439b92056a320c4cd05ad18fe1bd82068c7b138431dc6110bed18d6011863386fa182a317c377079918b603d86028c370dc430d404d809a11540a1462b81163662202c1f91b9907b60f6840486770d9419d40b1811602c2312c1ed1bb9187600c8db88c3314cc6f64615811e3642164c321059117fe1208df08be3076c6f3432d83da3762117c3211b9d08560fc8dd281af021c06b41f183e208ba0adc31f0659055e0f782148157077c0ad4085810a02aa08dc1df02ad025e0f0811a8107020c04b45c383b6363a0f2c1db03c907fe0f681fe840707b4101426783e6099a131c1f304c509960f98264858f0c8416342cb86420b2a127c325049d15a62e185688b83170c2e045b58b8616d22d5c5c30b5501ee2ff807a8ae317fc2b845df8bfe177a2dbc5ff0be1161e2db85868acf16dc2b345618b6e1582309c6150c25168631285a08bd318942f440478c6a011a308c6350c6517be31a85ee8b5f18d42d7459f8c6a167a2bdc63d0af5154631e85508bdb18f42f645db8c7a176a2d6c63d0b59168e31e85a2898f184426346078c2218622f5c6110bd5166e30e859a8acb18742b245998c5a16622bac62b0ae9001e31580068bc718ac2f145178c86145a302c63f0a2d180e32085168af718ec28b44c78c5e131a1a0c607068115e630283408aeb180c1a0407b8af201ea2b4c57b00f515462ba807a808f15a402340078aa2001a2b6c07f063e0cb42fb86350ada3842711c0250536083a0bfc1dd02fd06060ee8180830707740c142af86460aba126c325049909461928250845707c4115422d83e208b2134c1f304d10cae18f832a86530c7c194438183ea0e0270bc0811c2d37e60fa8df89bfb02346fe4df783f637da13ec45504f9371e0ee8dc69b5b02246d64dbb83de36ea105c1f50415387e1858da2813b022404e409f8112027a06dc08d01b5037604680dc841b07d4106420983ea0822107c1f5041d081e0fa8206846307e41184483811e120a059c08b0165037e04680de827b023c09e4141811e050213bc1fb04ed02b604580ac827f023c09f4143811e050a070c08d01c1087e0fb821e843b07dc10e421983ee086210dc1f7043508ce0fc8232846b07e411a427b83f609ea70dc1f71c35028e04480a29b7b023c6de429f804a0a7a058cdef01620e64113487390e627ac12b8e1e8aef15dc03d4e21870e378270fc981024a280a2d3c6250b4d186e23482010b9a186a70ec1e902ed0e061c0820e9c370e8c10f420183da080270cc351015d385e18f853b06553856186833284f307ec13c4e1380fa0674708c05d00d1383e29982c105e63814706c07f0c0201a42b9c5c30ae50b2603084c504be0b220c7c4cf031d0cbe18f832e916b0b0415e88b49c170e641e84e098852109c1af4e078bf2188e31286229c0b0c7c03f82f306552efe11c8247177d02861c480a09c07146c28f850284f3115413c4e018a7e103c2824dff8932085c15b4279809a09e26ccc53f1b3237d41af4dfd83f20fc41af4dfb8a820cca2cac5b70b2937e6013820e9bef012c13d4c35986a0a1c1408c16986b30d41468c149beb0e841ce85249b8707ec02582789463133c0c8481b94a6206c0ce8a309b3314fc6e14bd183f609e25dec38d00560ebc306c0330be718342afc5f30abd2ee62678192974714a422f84de814b02241c380a496fb2df45b880eb172d2df607e80e716f92e7607d8d9883fb07b40fe4243843e089a11ec243047a2e8c11c8bd0847b090c11e8237174d08f611e8243977a2ee41218b9c9be714ac26f4df1847e08ec6a545cd8be61732051c389004e028a050c02701412cae59c8b4b05162caa6f7c3a31ba937b6160832a9bd715340f44de9839e150e2a181e89bcf14bc0f24de5899214f42924de3896a12ec2924de18112008c0514ddf9bbe0dcc1b78d529bbf30741b58c1e97bf030c05e8bde84fb013413e415983be05626eec01b03fe00bc2e3c5590b8d376e1be80a09bb3006c0ff45978c7a165a6ebc5f7099718d42b644c9899613241af40a181120282057c08b015d375604580b09ba70fb41194dd1899a0c2c2834dcf80be0b2a6e6c53d0a4a13241f6835e9b970ddc1f284169b9316fc2fec5ff0bf9371e26280610301371626b8dc3884e14926e0c30f066536fe26c8524841700941054dbd88aa01340a04dbb872200b410a4db9817236de04a8db5806215fc2acc62d0ab136ce26785249b63031c04a440583fe10142e4c5c90c1f18743074daf893a0ad225bc4b1096e14926d6c37d013d36ae0fc83f10465142e26b818e8a13142428c850a9b2f023c6cb45d98c120eba2e8c62b0bb1154e2a985d08c170224051429f83ea0a7a2aac5550c150cee1d7833b08cd36961bd8da48ba715542e94da9871210722c5c62d0b15369e1be83890706353a6d2c1f5044a082a14fc385053e083a2c4c62b0b11107604480a4883310741a284189b47133416a4da1838207a2241c049028111f6241834708f9367e07c80f701ca2df26cecc3f01fe2d6a6cdcc4901fe2d8a6ccc0ff01d2324a6cbc049089605026cac24719e50256041809497032e045a881491731364e0fd81f51a222e6467f8d1f048e1d943b4825f0ecd3646024801306b6050a6c7c08103c9) (ReplayFast.packedGroup 6 0x29747928abe81af35bc06b8d890472351a06bcb451b0e351c06b8c7c9387298c08f89c29e6716842b74f3193ba047c4bf4f2f825204744cc4f2d85b6140a2c9c55f0b253cae11c832c9e5320d409288c69e4f045c4194f25810238aa790cf21125d3c8e490812711a13c8609388dc9e3f3c7c093812f10653c7e41d812511993c7624484a89b93385c6e485c29c5714ec71585c29e37247c09388ce9e3323b44af845f12b93c5e28e852309793c5676d832e9e270d141a1842a9e231224256490d89122432750c01b1d413c3e49f894307f224ca786c5fb0c2610c2785ca6914ce117c4ee4f099e12299c08f89c69e1304b4090899a923b3c240d7819912393c2648781a312612e3e5c7823917153c1e7838c1304822d4a783c24704722d5a780c23b172d05761a18f0102ba02ca6d8c8f51b62246274ec7c7024e1f3a6bacd531aea08ec5ec4e9b822e163a6d8c1991d39163e00d80291b623a6c2c74f05909622941ff88c2981b303407e80fb16c130365a880ff18193c0e011809c9d3b07a449640d78036035c0148e9c9e0314840c84ef3824a24fa745c0c31d1518662948618840708e41014e6385c2398a732c52b1cc915b60d1856c9d670e4c77949eb803a3aca030c06113d507fe1ba81fe807303cc01c4569803215a273ac1a91ce93bfe2a08e148b8714ec2e14e8985323a220ffc02103fd0f6e1ed811f024619d21edc67f023a1ab206bc367065900e601c83db01ad3bf60118efb80e2016277cc49d056d3bde1c983950a491866160861882b312240ac4ef58a6e0fe47338e509de70f841bb835e9de30e6c10e4085871e0212777ce3102853b8615f8ee08fdf06640ce87ee9ddb04d40a84eeb839a150a774c51d0a42140a773c53d09793b9603f80689dc7070c0e6813d00120272770c5331ae122ae45582bf11593ae631184a88aeb012402c4087810e0d8c2ba43f585163a921d5c3f507552ef600b8bbc8b1b045c2c6461d805218726fcc3891bf136c61c78029018202122b4c3691b61112e225829d1d71159e2b381fe849f15a41274381804a0e0276fc0490285166e1ba859a9dbb0cf41164edb9c0e12b2755c3431d5518b622581428497092c31640a5804602926e3ce07065116be26285af1b8d3b66313861f014e17f42d180ab00ee0cba76bc0810a76130417081af1d0e37c426f4e8b802e03dc7454ed58706378213bc04b04ed09f60fd827c9b9f042c6e74ed382163b461c18e2e9d9f13640c9420387b20db41014619863e0bc422e86191d9b381c2544db38a7e36ca765c02d0109010601d80409d930e5c10e4083829604040414ec7899a0b42762c3e7082d0f961f282329d87119c1fc83aa9d8303741a680ae9d7f0fc411a4ebd800600c21d7c38d075d3a2e74580949d770d0c10e459b8042020a2c6c0850262166c2c64e69859a37da2e6c5850b9a00847344eb989f60dfc24045c98b8218a2201c2950a05080e10185c908053ade280841a9d6b0d5409f4eb3820602522f9c031075b17cc1d64eb1871a0eb2757c5c704013a9600d8ea49d5b045408683e701c13aae1a6841a9d530d342094ea793d22752752ce9d040100ce01580329d4700e40204ea19d3a07fa74fc02b1b693a762e7856100653a6e2af80328aeb0f6c2ba4e99869a08ca74bc3a30165390672080829d2b183c20049d3833a274a0f6c36d03d93a4e2248e9186f211fa3f4c7eb0fd2067c3f94e8f871a00ac0ab49e992f2049c4f44469810611a4746c6070b053a2e2c2855f006d3a262248df69d0f06bc2f84e8583ba130c2bd4e83833e016c245813502b217c42d185b89bcf379c04a4e3188a638c2740c489026a046a73fc4c309c139f6199851b056d393628d8523087d260617084c10a5a01fc4c081bb1c9939ee26c82d49cf30c3c73bc547066539d602e84c3030139ce0e38bb89ce3126c0b14e6f839607a2736c48b00b602aa2d7c5af0c0939ae17c88b29cd30dd41004e678c7613926c7cd8f065536766ce80f901ee2f2a732c3fb09c9398e2608dd69ae3121c2544d2f847a17fc69782471ae135b66b68bcb04763512417c2f505ee0b7c417482985ea0bdc17788289cc308f41fc85ff1ae1178602d85e09cbf0f9c06e43d59462112c23f43d387a60d0c1ea4e5d80a2396e02b80129cb30dfc23d4e5782ce120a72ac54d0665394e1f780de9ca301fc4c045b38b6601a26e3c1351b8d393e024813c9c9b18ec26f4e4b8b56145a6ebc52d1bad39260fd81f905a5178624581588ad315a42f045b38ae216ca2b6c2f90ad9159e2b385ce9c8f03741f882d69c8b17bc2fb4e438ae216fa720cde7040136462a08d909c7f17bc2ee4e3d8bb6093a71dc0cd1c4138e624a85249c6f08a471ac425049d38ce26981911c63113c2924e2f80461072716c5550afd38ae2df8e298bfa0cba713c4d703253896222847e9c23152c0f4498185f214b40ad4873930221ca6f8c6110b7537b6029804f0025180e2ef860284d709ac15a4de78b0e173a501c303066527ae26282290595277e26c82d89303095c4f5413b89a604ec0ca4873940621cc4ef8127130116de1fc852b05fe017c260822909c216dc165487382de21ca2b9c5730c71377629d8dd982b618042e085c29baf18f40ad418389c218dc31885fd0b5a056c03a81829ba70e640574dcf8706027a6e6c421049d)) (q (ReplayFast.packedGroup 6 0x2474485c0dd032521ee7898257040a247a310c45f0a663dc22d7c53308c60bbc766459f840a3c4c2cf82570b5e102c29985210a3a263c04081ab0b86371c2df82c10bfa26840ad84771e5916be2918257131e26b47b3845f05820afc76b89a1134609ac4d2459f9e26095c46743ff810206b450742059e260d1c1a2851d02de05cc0f48167040a0ffc20581c301be04fc2d786210b3e21ec08e890a8c43095c3108883823a25e2310c16f12a9167e2d7851d07fe3c4c10289751105053e09a8489029e167c2ce80791275167e0a7859d0b3e16b431081810a1a129a441c34702ce07a40e1813f068a037c6f4840b02de065c12b8b6f02de217c42a88530f6a385442e885b08c600f417d8eed1e6601b22d7c51d068e059c0f483ff038604fc789834501be102c102817302de16bc12b8f5d10f721cc431887b1312220a2d7c2051e2605bc2d7811d18aa095c4354c55840a16bc28e834702ce07a41ff81c3027e3c4c1a280df081605bc12b8b6f823a21dc43e898981aa04d464580ff16dd16be78985af130b095c4bc45af840a3c4c28e816707fe07a40e18c550a660c7c20581970126095c20f89851312122409a85af134a39440a7859d0b3e168c3108e81017e129a728c5210a3a11642318503060e268262ac16f04ae2162485c25913890ffe78983ff121608144bac11d12d3095c12c89a692ab0964437490b9e260ffc12b816f04b222621ffc20502e63ddc1ff8f5d02de05cc1ff8f7711390ffe7bb820507fe04744bc820507fe04747bb890b135924ee2d18158921714744858da107fe081408e8f7702ce107c299831f133e26144c48f511e95242e10283ff023a3ddc4d6820507fe04747bb87e11216267a1ffcf7702de0ffc435491b85ea0ca21ffc20502de14740b38f7710b2107c1ff8da11ec214cc18f88770912223c7a586311d0a21f21ffc16f1eee21641028f61111e0ffc7a387b892170ffc7a348b388c6117c45942059e260814423c25704b224f21dec4631e310816789834302de14740b38dd503d2065c0b98347068a148420f89751ca2102c0e18477027e140c1838235040a0ef446e884d10e625344858955123625a40548135045231521dec8e70a660c7c1de4841908220fc71b8846877b23f44888f4d127508161de82051e060e2a728c1731eee25047bb88e70a3a07a40cb8f77119e25d40b7852300aa3d847bc87d108be14cc72889810a260afc49d826b12713de617c82f50fa53dde12b8f12974720dc41c848909863a143188ba292eb14740f4819702ce05cc789816f1ede25d46f48257126e3dcc4a0853305820ca42fc86231eea118c4734f758952122447e4f7385de0bcc3e94975864e0d0c6ea834708fa095c49b894f1ee625d44268873121611940548f751902368418e4f75921621cc09f891b026a31627b9c53305820ca4473890d8bf2188c23184a90a2624324a7c2ef05e2253a7b8c3290a2717e42fb86230c2212a42898ba29edf0c7c28e841f11aa237446488c70582118c29981df091212a4313861f0bfa15ec70287c71b4237a446584c311bd3db651c8a3b1c6e290254ec1231b922122446ca9d1eda047c08e888c9edb26740948864953b237c427812312612a1e54e8a8708c627b255bcab708c627e271fc0611c7e38da475c8eb1c6e23c27b0c943023a227a5f6cf6117d93ae62448eb89ed7130402f84df0ae715cc0344f6988ca21ca7a8cf510c613d9e0d98f249ecb2644094885a9ec73d8c094811d131d3d8e42c811f11093d8607280f919413d7e44e8f5d823a26aa7adc1af1b913d66426892f024623725a0caef018a2d027abcf5510792c0606280b716013b3676683289eab247c09188ce9ea7117c22e88ec9b3f231c0918834987b030c61e4be5819202f40618be497e3367c5f8430b86160b5a645c0d519153d462448e849e9f0c842d74f4d891216ba7a5c53303720ffc22f82f509c93d2623884bc9e8f14cc22f8e669e8b016c157463b836e18ea733c2f91ca206ec733463b88be18ea2d7c1df0b5d3836706815a9e87230408e89c69e533ca4095812110a12bce579883d024a233a7a0c9730fb23cfe17c81b51b91371e0d58f24941f0bdc6ec4a0d8a6e0cba504c5370651272e4e58a0f1412282c506846305de371c6b8417b86060b5a0aec1db014e107c18f80811e4a0cbc0cb85f90bea05742d3862302f623840cc88f882f712242bd811b0952051c0bd88e29e6b23840d687ca9e3f06b4792407580ea215c78f892d0246236a306c60d1d613b2e29b8f0d065d257e4af82f512893a560d68dc8925724ac09388d89b0b006474f85689793188c252406f804201ba2c0ce950b010e461c88eca8be301f40da85f083ff36145e482471a8501d642b8f1f109501be6f381fe80db01b403a806e9c97392c7404e6584220ada645c135191518ee17c8e510c7639922b6c52d0ad92fc679a8bf09e7b294408f89b29e7701340b14c319e7630725b0cc1d16c208ec6184f3b81fe2d4a79cc16f15372a6c0968121131d21861fd83fd14e9215e430812d024204ac42b4f3795e63cbe44d811d13512bce090812b10b12a6e4d4811f1489222e54d83ff14e12186797888b023e2182572cae5017e2bca2e3c5c7006d2f8657780bd17c12fb661f80eb17d92fc65f880e916c116962cf85a49e6b03fc0758b4e94c7) (q (ReplayFast.packedGroup 6 0x2bf203bc51d02ce0f540b7841f0c0a01dc6f48da102360b0446c89511092241c479896f122e07841928489015214a4422411b80ee0f5428e84271b42037c6f4847d077a05bc21481671baa04a404f83a680ef0f54302816f0a3a10a40b38dd503d2107c03b80ab8582025e12b893c80ef059c04b87d70f8e1ecc3e587c90a6602a424484630952187c2d18e8101561f3403b81c30c321f6a04bc1670b4a23cc463883511c20c7c2998e0500fe078405484890bf217d430c85a70b2e15ec195811b012e05f447145a5832e059c23188470386213c46c8849120e245c0548eed0b4a3a02427c4630a66381470785f900ba188c78e88f8908f118c23e884711b2212448380a918f9211e2998e0505e62432422c4c31c95181612b893687ab05fc094851d11b625c44b5895b0c0a24b44b8895b0582148428e88f5107225cc4a5887b07a920e61788f5a8c0b0b04299816f02ce212c48488f50152122423184a90c4e187c2fe85a31c0a3a043ec8da1123113161a78355085501861928061098a18121eac95b05de37240cb8db107aa1412139c2731c3d1abe464890111fe38dc482464d8c9a1abc3e4819d11c519360cb8429084e148428984ff107206b432648398a42148c704862b011e058a357c1ad03321f32355c1970342144c48746a5824620e2289c1390321131e7a0892c88b71a943518e08874f328c6208c7d016e3c9a1a0c4270a42242a195c1c311ed05fe0bf832b04aa3c6a195c17f085a01d40ba851300aa05fc48d817f1d3a3c84422832b0a2605fc495842d0a460afc4ba8f1b056a37fc215829505320f84774432b82fe10b403a8169134a12240ef8e9d108a136c495807f0a6e0c7c094841f1e3e283446686ab0d5e17e42fa86230bb615ec19584ad08b2116c23083a711ae074c0bc88d31c6a0f7c1a084c71c6e3c8a422c17f123605fc495895505f2117c4e445138a2605fc21686c782ea01d2289c17f1256246c0bf88d51e420b0429b84630a26189c0bf832b1e41144e2fe8a0b14110cae216807502d212a424489a482ff05bc363817f00aa0caa0bfc16f065614740b981e9032e04a42908523108e26b449a88df02ce26247948845109e070c0bf82bf0a262bcc12882b51bfe12bc14a829907c2140a0bfc07f0a620cbc29885f90bea169c31185ad1e220ea4419883900ba04d4740811702fd211622f82f91dea2112195c16f06561b1e12a8af2865705bc28e81e9065636846f48173032e107c42386c7126a213c79481670a620c7c1788f6f024a2e8a195c16f0a3a07a40b9832b0386065c42386c7126a237c0b38f6f1c1e049402e8838865705bc42386c7126a237c4278531058201fc1958f2891a7234c4914a0f86ae10aa505c2ef1e4527260dd8ef51e4526f602e81a100d126b634e81250ce92696464812711f50ef67a983bd11ed26264648125106d26161f0841491a7049c46948dd9c0e081246bc5210a3a2372195c1bb0655211641f812511a1144e46b812510890cae17c845f0a260caa46fc7b3024a1f1a427c84f024a237a302c5ef0c0925d646b8127124d25a61c983cc92ab24c409388de8b6739d40d4805d0b6524ee1c983ca926b212409288d8925f00646da856891ab235409389249237239409388c691bb141443dc3e1082d211e46e812510991b1e46a812510851a86040853b057e09b6197826d0bf1190e6868f0119f917a60dd87ce8a1f10bc6a2426d8c4609b422c8d7089ff1a8434f835e895f0d7c255c1fb03ee0ac223bc1631b5e115604781fb08aa0d7a201c6c50d8e0d7a136c48b00b6148429185e90b4e09b2157cc3d168109b615785e104ba04cc22b425184da0ad2102c4af0a1e12aa0aec4ff08f904a60ae81291e26081408f8968840b04a44238f1282bb3c4c12b8129040a09645214129840a3c4c128815d0252100a0aec25102ba3c4c43d853b0102047c48d843502ea21cc4da81ab0c8627246ec82db05de3ba423b89bc8c87190c439491b9e26094443d811f02ba081428e852310c63d941dd88510c863d24446487b82ba0814789825710f605d4523487b9e26081412882571ec509460ae82051e261474291825110f602d40918f590776234446386431e92237a321c0810a760bd43218e8690f70574789825710f605d44a0487b9e26167e12b883c84a305741028f13125e05d4128883a881714b448d4403823a095c4c7415d88060574789840b023e2612205c15d040a3c4c12b89d488070574789825711cd0576789820502ba02d412b8f631e2608140ae825184ae3d520aec59f02ba047c7898257040a148428e852304a2102c43d82c1057e28f42018a3e90f73c4c0ae82510816167c08f8257040a3d8c1df85330a4214740b48a3910f60ca42fa85db126a28f423b8503060e3db249ac5af0912281a43dc2db05de3ba423b8a0b091214cc22c838709523b6406942518b3e057408f8f1304ae08141a1852304a20afc51f8841843a0ada128c59f02ba047c7898257040a292451c81b905ea18820aecf1304ae167c290851d0a460944205887b02ba0b0415f89371272100e23b840305690576040840b0a66148428e8f25065e065c0d685f50a0a176c1bc83871082034c0b4815c90831ecc6e8884084a33c4c12b8205068a148420f852310f624ec2e18f25126a16fc15f85df12723994128493b832e) (ReplayFast.packedGroup 6 0x2aec41582fb0779024621b86190046022404d81690a42109c35287d7020a04ec0cb809104ae09b428e816f010214ec3ec85c310e616f42df85a10bfa054c0ad845905b6140c0ea875f1bd91f6612b8427085205a42908523043a10dc15b86190046022435287d7032e3c9416082bf14fa1d4c72e47d782261f3e0c880e08d4b0124352426d84ae0964213842902d205bc291821d086e0adc30c80890136291c521872b06be39742638ded04d9131e15f8a3e84db14cc4e58489098e09b440147cd824e26aa3e5c7e7024e20c23e3c05f00ba28da365c5d70ac200d209dc52102760654352c6a500251b1e0d688128d630db475046af891212a2355c1ad03321ffa314cd710c52170435587ef139e06b43fd46ab8a6a079403e880e8d4b0d6c0a046a1835a06643ee464d8c9a1fc40ce89d08c9b06b40cc87fc8c3f0d4450746198a42147429446058a4214741354603832a07522efc4651ae916be1fc8d748b4b0fa41194597958e299409389c48a53034c0b4826a8a27269c5218127152513fe395865f035a1bd21fdc7591e4a1caa1deca5f15522b0c55c8a17146a14d4244806084e704a404f417f84e609540bf807704b23cda139c273025205fc21683bc84e705fc139825702520ef604f8077025221ec2578bf086570bdc450427384e601dc0bf8f2e84e705fc03b8f5f04e604a404f842700ee037419583bd057e01dc21a8bec877b226408e89a684db14cc03f826c8657225408e89a282ff05fc1de82551e7201da135cdf50165081615b8a99057e2a2a0bfc07702fe04b41de816f138601dc096811f077a271c291897f0356170c2df85fd010214ec6e3815b13660b0415f82df137626fc13589c082ff04a41de8205130a05fc0b78077095e26644cd8977133a117c1fd832b098a11ea102c17f02de08144cd44c793b629342548a56840b05fc1de816f0252148c4cb820505820afc4c98995056a21ec14c82951dd108161de820508560f840948077095e144a102c12907260e74102417f82de0ef403b8121138614a40bf44af87d603720bfc3bd00ee04840b78a691e6206e47858129130a12bc263835507d613fc23d8055065638bc0ec817e8a5301dc09083bd02de270c0b783bd00ee048479884af098e148428e852307c213fc15a826b052a3a2428145139c5e2fb2263c52308560e6c15b44af82de0ef403b812114ce298415f874502522a6c257842b07d60f8426344ff87c20fac1aa816f077a299c03b812914ba11fc231832b01fe03ac5bf44c780ee04a45f6841d01a2009c12144af87260e6c1ce80d3083a009c11344a9858216ba1dec1291c5e10d421380dd0779116e07c8c9287ab050c0b143bd97e201da1d3c1fb03ea0a8209dc011001e04ec704432b865601da1a0c0eb16f50cae65480e917b10abe255879684df0c9c12d417f81f203ac5f440ab973a2df203bc07702ea05fc03b8173015509460548e6c82ff01dc0b986c6814f177c2df409787260f3a03bc07702fe0cac4b8407780ee05fc28e841f012e029c70a83330602096446d8075125a25cc4b3894b03c214d419084c102d224244a984890c0638da053c0970252029c128826f04e605a449e8939123e1ad435988fd0d423822139c4290a462102137c257014d094605380970157095c7ab40a7812e01dc0bf812912d601d449f86cb0d92148c05382bf12c60ad41378e5a814f24b4055896302d2242404085330a42147447a80a7074a0e4c788842b0c4e18a41f085fd0b82385c2e18e8705b6065c2838972814f029c102ce2f01a5029e0538e6d1c5216a2055c6c90a42147429182511bfe0ad413584af00aa3a2414a83e10a06131a04bc0ab04b2025a055c0770252148c1028427085202ac12b893d0d6a1acc15f835f04a224e2055c205085205bc094809f04ae0f44055883c840b05bc094809f02ce01dc0bf852311b625ac4b4884b121202a410282bf127e258c6ff82b500aa09ac6ea82950fb2259c5f282e315fd08160bf816f109604a44b4809f01570abc0648b4080ef01dc12c80aa818b01f40d681e4815701dc04bc17f04aa24fa03bc3d506560f5430280ab07aa025c1ea80770c0a031410288e5118e0204091883502d2238424482730c3223da139c8e10252109c21484ff118e14cc47482ef06521a842fa88ef0bb609cc4754205840a0f5403b860508c6031429981290682020441c8169074e0cbc2fc85f50c46176c2548ee10912116c48182730d5d0e9e12b8942868305a41a0420587aa01dc3028463018a14cc102834101020cbc2fc862304ae3dd21a0c8fb091216bc49042058c0a08140408e2b032e06641a086a5119508162998429084e04a429088cd0d5a1ac4491835f040a248417785af0652121c2fa89270bb609cc71b8928840b22341788621032e144c48e40c58a660f5403b86050252031410288e50f920bcc70285f90c461f2429985210a3a3cfc6e488f7032e193479a84890952116421a8504840b118c2998169040a1f2c3e784890952189c2fe8f731c2d0816231853305e60ef470240c5818a367c47240c58a66118c1d3820505e6381406283bd9d2a17e475c88fa840b1f1c09187ce818b118c29981290a420bcc7028e950bf21ab435885a10c46382410286ab018a054a1d3c7b3107620cc17981ad153901de1ea80770657095c4a0411b8186)))) (q (q (ReplayFast.packedGroup 6 0x3c464e8c1d01de2e9a2f3c815154e0be4550436986d218722cec2a51d1d0ebe1b480c70ad238b41d74079826a130c22f80790b3a3bb22a5c54b087d01e62d185ad00f111d62f785e688df11d4237835e924301fc6c7491d8396384248cc3550901245e26f8df1098d172618e8e7a894f13640c844498b92129a1c2c4490569081e1c28206922b009410749119c86079226ac4cd05b1134626884d506bd243e1a68416921b124415a490b820e397a1ecc3d90459161e2eb85530b0e18242b483fd1d61009e0138da8921314dc0ad490781023772482c4930a49240e1dd83b306bd24065ae8149170d0e8e1d1821c91f7126415b48f98312394a479c34d068a0f42475ca8711b6279422f8a8488d30dcc23448df91be1e443d884630e0d237e46d878f08be1bea46dc45d1ed11146228844d0a490ae624a852508a20ae246ccaa713de117c552444781a236b2222c447088a149246bc4cf032923561bb83ca891f123c246835e8b2f10242cb48c7893a231a0e7c1cf1c2100de2368ee6806b124415b4001806e000401a48d3873e1492462cef7079515362a68e6e916722cc43988b108ca2312173c2e704be35f2359c6b30d6a004a466c343069a1052104c0250411232e1f682348a43148428c843e9193148428c88a1087d231e77c8daf10963cea45cc5190a3e12f2457c3bb07661322450c3b5077e132244ac377069a0f8c6f183cc911b030c444460d805610bc1b180c90c1921760fb885c8f8322e445f82ed0f811efe17987be8fdf0dd43f747cb87e61f2a0bdc4cd02f522261b789ea86171334185484b874602ba192c1c91461093e192824e848715cc12147d990961f6454a82bb151921ee097812710b521761cd835e909f35045e3823b1ad51f6642582c10fb1212e5408a85057e29f2078c0f1020603cc5f540f196e603c45a948478f2e1e7c12f878a8bff24842ff87d2908b0ddc20b478d8f1a21144d4812314892116092812f131d210609189b288d73a3423542eb85d60bdc55e4839931a264c0ce87e2900320045a84833804239023fec123025e26ea05dc0bb0ffa031c05c8c7e873b0e746ea48318a6e3c340ad482b873610aa408c9250faa067448a4801980608ec60247ff85260a1c59e40bb95fe2bc405d8b468f7f0b743df47fd988603045f147fb822e163a3fbcbe516022b922e6c85d1112049c457459b8b9a166a2c9c59300611fc6092812f0dad1fbe1b68367188d1f9e1b4836f06ea353a2c7c0c10b1d1f862b0802e8fbb1f7458f8aeb01762be23eec7dd181603045ee47dd8172031c63047d9857a2a223c6c859110a049c44d4787913a226415f88948f031e343c382bf0f01171e141829116790cb6196801b0b8d1f363e68d451aa60a1469e47cd8f9a0a0c1488d7e8f9b36241458d788f970db46ef464d8c9a200c48f81a514351f1e1f5842a8d570b8c54f464d8c9a06c40ce89108c9b1f440cd87f68bff06740d889128b6b069450e45ab80be0b8c772406f86ea01ba2b9c1f703ea089a270c57309c1145e1f4823483030fac070415983ba122409a85170b5616d403cc15900f2060211ec23d1a5e17fc12482451a6518a604680890219187e1fc8e7e8c3306840d1880a8b4b0f84209432f81020cba2cbc41106bd0ffe29d83fe8aa314cc24382bf1e29144e28083328a230dfc20944c78a6a079222bc457103a067c3fc44579e7e0674519441f972634241fdc23b19ed0ef622b8a3887270fe4731427184e20b621c5c64d13ba28840d0880884e30b5c138831c841b00646db42059a8e052465d4203885e080a0a9c199035a06bc40040d781360e2a048c08d0112044202dc09107c210d402d861f08560d0c1a9839307360e7411380d3004e3974107405b82fe024421a83e102d214740b780b50a42148c789893b0c0a3bc4262861f0856186424182b706a6026408581071bda39740c8820d01ae054c0ef833303b60fec20982db10e61f2c355830300fa1f1c034856b099616ec02d80c481af08144f480d7035a33dc62e8d15191e3a6c58d42059006281c50d89d5034204d4657415382a6165c10287cd148d054e2898205098e049c0a9426f8ebe09b63ac82bf0ea5035e40881270fc10246048817f0a46187c1de861901120264009804b056a09b429180910c3e05fc1de861901320224009804b056a3c4c2628e5d08fe37b40b4860502de02d4137820d01ae077c1fd87cb10e606b403e81db0a4214742d2825b05b20ccc18d82db0a0a071c3e380690ad6132c2dd81e500b7144429c8551158a016c50c43fb87f60af454181271341077e51f8a47057a28f206bcf13098a11fc0bf85210a3a107c28983330b4a0b6c16c831b0a0a071c0ef89e908ae07fc6b680d7085e2a6222bca71024e267a06bc1ff1ada10bc06b846315050fee54581271345077e5238a45140e14c40ef84891472290450d806114750ef6290851d1dee034421583eb022109b630c80891cba37e4121c2430736089a0a9c2bf13450246048817e82771d6454482bd0eae3974540409184da095c12c8427085205a40b785210a46087421b82b70c32008c044809b0d4a1f5c0cb81050276024454a81db077a1d646f685a50a42107c0098e5d00960b640a982bd15010ef629a86a50b4a076c290841f0a460fec6f680131cba0d7c02582d908ae116431481539552) (ReplayFast.packedGroup 6 0x6d43f441538fd2054c4e944058476342a1f4c7bf0f810f3e27a84e90a4909ee228827a876313ac75543ab97e219d21cfc7b90ada21f21ccc07f05c638321c6c19f1cfd0e2616f82f705de20821b7c8d1107e04944a5433b85f201fc6eb418987de062407042cf859e21a219bc6930cf2049c33f42cf90e2049c42842cd87c20f8c292429586863aa2138c3750491085e10b849d08ed099e47c81e70a49098e3f387ef183a0d8c60d425d88da11c41af42498042379c10042358376288a10cc2c1057622da10acbcb05062f0a108c93f17820a2c5e6420f873e124410f41f38ffa264c0928a5c82af09c418c41318212397a081ca4f0582292a079ca4f057e2932043c40f021d021603f82e302b5011e24e8162800b135c0ca40038006091c0028bf306de000c1238e8b161500160028003048e03440658047197d00161238003000a2c2a023c08518a100161238003049232f41208cb7000a32e41668230800b091c0018005197e011c0018247010e330c12e8005197e090465b8dab191204c40798c51018200a4710892f17e5021e0f9825d048e000c0028cbf06c6090465b8443020632d46d58cbb1912128c0988c51071e030404385d88263249c70d4103848e000c002802d197d00161238003048232dc6d58003048e32240018247000a2c2c1118cb50056040c6e98c508207005c05e8593130903be0b48e96818f16442cc8130808f00b465a40058006091c0238c51000a02161208cb7161600a40428dab1911021605f8985022e16442c58084808f00141238003074632d4585802d802e1832002c247000632fc00281030006091c0ab8c510492091c0018cbd1976090465b8047066200b428b80ef19720a9475f8c891b76031c2eb402d8006091c1248cbd048232dc1668247000632e465d8ec9196a00b41528b0b002e1f846dd41578006091c1248cbd048232dc0ab82cf0422378c1238003049232f41208cb718a2055c167820f1dee091c0018241196e36ac12d8c89085a03cc08b89850b22166409880b5016e0f441be8bf2842310dc12d415782ae083e21e825a83df0d3c1a383ca82af07bc0018247048232dc1248cbd008e0c5c03883150a2e055c02383f30a3e14141bc8e2483df09241238003197a011c18b8071062a0fcc29e81ef0a3e12c428241ef848e000c1208cb7049232f40238517062a14f40abc8cb0a4903be2288e68800b091c0018cbf008e092465e8241196e022c1cc800519720b347348517068e1144226843d06620f2c2028314800b091c0018cbf01de055c00282a3043232d41528cba82af000c1238241196e0e64067820f02ae091c00181ee841f091c00183d103df26241428cba81df091c0018cbf0732022c0238241196e07e41f9833d066e1104221898d19860d7c6fe8e3b07d20fb40778bf3096e0f441e58479016a10b426d85811111001600182471616005c00280b5019a2fcc446857d0b0a178c2af8ebd04cd00161cc82470006090465b80051c16055e1e7843d086e055c1f689051ba9055e21b843d011607e424782150a4900160018247000a2c2a023c24700062c2c1238003008e040e7648cb4818f16544c240478492091c0018cbd052a001465c8cbb054a00ac0638bf31bc202d40668c510d9636ea002c24700060df475d8bf3018e32d2001c249000a000c0238208818f030c063404784160a6c1bd8cea80070924002833b06c60a7c104829b052e33b4672800319bd001619d8241049208940028cd519ae2c3c6698e23053e0e2466d8bf70946040c1d7402f808e15da002c225067608441208249053e00940028ced162a33ac672836b0006337c14b804b1bf2083c1a3898e800b009414f82250676388c14d8361068a0d1c1c48e69000a266c5ff8b1719ce33bc00e802b054a0a1422181570aae00ba0abc5e304c60b1411a40c7803a3a7c4444005867609041d889990006300458c80c70b0e1672001c2a5071a07bc251828508861794002800302ae17542a985d30c0e18242bc83ab08cd0ec65fc8b1102060ebc67184a319b90cee1208249134626741b18221161a332c6628cc91c460a7c14d83470712333c5fa84a30206031c2b485830afe181c2aa83b107f20cec1428e69198d268e4d489a3134a332a4d4ccd5134b0a6c10449a39d3208724cec2250442333230bc44308d11796221838d06d60a9425182670bca178c2aa86171d85266e6d28ce08fc31f842eb463f844a18fa4c7c36317a20a8c4cd898f133a2ff24cdc36317ee266c662499d9996266e06385871d1d26661198cd2931f0b3413d498d931233bc14f8cbe93130de41bd8cc280d701740d4806a92330d1448c47f5818e36123f4c7e902a618643fa4985822e00e24bac34f068e0f424b9c1cd1c2125c617d89bc92df0d1c209408386e6020a4b5c2df0452056c72282ca919b06fc6f5461f919a18ba295c52b0c3d232627588c892cf00a41b38ea480f3068c03c48d991b2236c55b49638e5e1cb4009487b86b20d2c20d48419082221c4c8812514a1210643d88411149256e0468bf10d6d2556496809092a712ac15a804b002525461b6836706e2363249fc28305222f1249dc34d068a0f3249cc35106920f3249ac35306960f32496c3590696104a495c3570692104a494c34d068a0f2a493cdaf1bdd248e0d7845f02a103c6704843e81df)) (q (ReplayFast.packedGroup 6 0x34b45d082411a8a010408dc2290e9901060fc81fb0b2a1d5416c84d5097e1d8449581a904b20cec3ac403f8032038c32281f500622ca40fb8d25005607ec69b81f91a5a07ac0318ba1002e08fc01d82b30e9a350401f87530452158c3aa8007061209843a740318062010400c811b00d607d40fc8eeb0ec208bc3ad892b07f235b2117ceeb0ec2247412c8e110cbe1d640df86f50ada1c6a018c0410032046c36d806b006200441a48357001a1acc06e812117da1d6c20d82591c2214040e185810eb21d3438d80850ea9046e00c874b00320044006811b0d66047c36d411b845e046c01880190db6049c3ad840f022908be00c8761023608bc0d786f4845f07d40fc841e8237010400c822f0b2a0b1438d811b016a00c40fa81f90492213c14586b5038a071c18c831b04fe0abc1388442855f0964495428b86920d5c0718eb71b3908be00c874b03ea07e4124822f109d092611b8245176d08be00c822f00e2197a117c0190e9601740cb80190db6049c3ad82590eb21d3429d82f7065e109449085f5047638f208dc03100321a0c70c80cc8063006401882490692003420e860b016a1bd408d81f503f20104145802b045e35b4083849100d606bc0cc87611ce61c6a145cb3304762b6a020c0190e9500c61248349001a1074071860b016a046c0fa81f91636342400d802b0062156c2b28b9307f60102124c349001a1074071860b016a046c082810b03f209245998adb160e2d0c11c801f1d460db42b3424983ea07e400d802b0062156c2b2822f1ada2f2c7518ca0845f006c01885610b9e0db43588f2b041b091c5db411b83ee07e46aa8019045e2eb200cc019016a0d240068e190c1603365f080b70235006600c806b03ee07d41138517078e0abc21884a5019a09541ad834906ae07d41a881f90dce04842018eeb125635b2066c1f703ea089c28b82af086212941e481f907ee033404acd2d04822e8200cc1f703ea089c28b83c7055e10c42528019125602541fc82550f55006615781f703ea089c28b8431094a04b41e48019012a0fdc0668d25165200ac10680d1182d03361ad834903ee07e40fd8239166635946aa802b1d4a09fc145847f1add025615781f703ea089c28b812d024e2d0c6af8d450056006c01885570ab216242bf839118f6033461f83750129006615781f703ea089c28b812704923494594802b01a2305c00c80310aae16241c880cf18d509260fb81f5044e145c12480d103ee10c425281f9185a2bbc6128237005630ec27d83f506523102124c2af03ee10c4252812d00420dd404a82490b0a157c1fa84ab167e00cc6ae44ab83f207ec11b82871ac90fd621884a503f207ec27d821104760fd46b744a584aa1daa218c2af03ee07d4113851707920e9429b84310ee212ac2528edb0a6e0cbc506806b00fe37a433044a5855e10c40fb81f5044e145c1e487710a6e0e942c38773095617e431184a508be1bda255c485090e12ac3b34431855e14dc0fb81f5044e145c1e483a5095a175450485fb0c26176421885d707f21ec22ebc1f703ea089c28b83c9095a0abc2ea8a090bee132c0fc81fb0bae177c3d089df060e387c393878f0ce201fc4b888728bbf175450485f50bb61bb471b877c8bb310843be45d783f235ac2c087a104521df22eac2db05ea0b7c3d885810f4112b615785370a2e12b431385fd0b0f0cbc0b7806a895b145c25684850912121c25581690e1d12b6157853703ee07d411383a509590fee1fd8b9287eb07d40fc81fb1a5a0a2c6b2432986e23a92157c1f703ea089c28b83c707920e940fc81fb0ede1eb415782550ef6162c3d385870f3e0b7c1148329166634b46b28d550bf200ac31183f50949161e0fb81f5044e145c1e383a5079209543d3858b0f5a0abc3b781f90b0e19bc1858e490f5e0c24205878b0bf211745e4458783ee07d41138517078e0e941e482550f4e162c3d682af00fe3c521fac37107e91556775806a855f121424382ae8a2f07dc0fa822706920d5c00685170cee376c12b84171b39145e1a4800d0c1607dc0fa822704ae0e9449c81730d2a01ac12a86870d2210847928081032e3b2c1f98114845f08ec3a5408585be38fa035c011001a1cac4b180850e7a01ac26a8748810b1754399874100d61d2436c81f703f60b7c1148e371c7e17742ed87190bde17d4042865d039201cc189873704ae1d1450482bb0aa90216117850d010913560fc81fb09a901ae035872f07f2145a035c06b0a2f1d1412b872a80d71cbc26d842d125601ac32e835b069207d40fc86f300aa1cdc24085de80d717543a0807f0a5a1cbc17f86d903f207ec399815b0bea17dc2ed84cb0c2238dc71a873d13be1c6403582410a2d15a62b485870ce5175612a872a86070c0c2c045d382c237522cec1670e2516660fc81fb00be017436189df0d5116560fc81fb0e36277c3aa459380c60c622c8c1cd1bd5162e2c587a90a6e1eb22c5c5310a661e9a2c3c7ab05c61e8a2c1c90117a516060fc81fb1d8d15e6261833a8ad315a417682f90f3915a633582e10cd115561598738860b0c147244553879215ca28bc1a91cfd0e9e23983a689d335dc6a0828b1b0512de0fb81fb056512c60398664893b24ac0fa81f9047a1d92248ce111dd624aa23bc23b0ec911b60a58bfa889b0d0c1a783b301e1110e7838b608883) (q (ReplayFast.packedGroup 6 0x19e12a802f800e084c15f82bd00c6008416d8789049a0b14116831900da00cc020802e8067017c03380330ef101b6036824f0476076a116c2bf0ed5084e00384b7004200ac1368795058214cc3c187670f2a01fc03182db03f207ec041879b0632277c2d98720810701fc16d83070f26017c3bb857312d60e9412b85150f2e20c41f983fd022a1afa015c2550ea5001e25b80070056020c3c1830d06021d9c3cd8793042608ae3bb85b704b21e5a109c1bb0df9020e03180828057018c008800d005601620fec1f503f207ec6b4823b1a7d07c60fa81f705060a141528d2883d707d40fd893f173e0a145d4414d80c603b6008800d00b100ae076800700420c34124802a81db001c010806d049e076c11d80ed0ee20c04186820d02031da402f877309820b6c03e852f09c203fc1f981150d7103b603181db010611dc03640838022003413f8058800f018c008800d000e0162022c06303f207ec041878f02e601ac0ce80450e3d020e03181f903f60aec3d4817300d60674391804593be0c5a01dc05f0731001e25b82db03f207ec0a680070f2a1e4c03f89df060e1c842d9879a800f053413f802103ee07ec1268007049e00bc01d82a516aa052c14e8bb280772d640a5829d178900be1ab81f503f600bc1528b59173e166c07180ed01ba2dda017c35703ea07dc5cd8b550b3603b407180dd16e9001e13f81f503ee07e40fd8045000e007401d802f00cb34ac1528d20807707dc0fc81fb18420a94615401d83f207ec00e82a51856052c14e8d68803b07dc0fc8c2102960a746ac4007800e0a74152827f03ea07dc01d8c111a52052c080801d0c2d00ee01d835b002207dc00f823b03fa17142e585d10c0e08b419a833d00ca0cbc6148101106606b40a0816700d5019630d81bb08cd001e13f81f503ee07ec14e80071ab6308c691814b005f04042cd40078076019403f832303f60aac15680070a5a06ec0de802f003e08ec2cd81fd1872171430d85d11db900be01d81f503f630545658d3f003a137404184690afa0cf42e8824b03e1001e0fa81fb000e305469f814b003a0dcc2358082800f00ec19181eb03f6007c11d81fd0b8a172c2e88607045a08ac19a833d067e084c2338007159a00ba022c07f04fe0b6c0fb81fb00da00ec0ed801f047607f42e285cb0ba2178c303822d07b20cd419e83dd07be01146eb84671a221dc42398772808b01fc191827f05b60a94153826915920114034856b053a15ec682852d08cd076e0fa81f703f6076a126c1f503ee07e40fd879d13be0c1c391876b0f5606a4036824f0476076e67a82a519e105360a68779029a12dc3bb8021029a09340ed81ad0df1093e0fb81fb171a0a945c841db849e076c03f805f064215dc26585aa849f07dc0fd82a9055a340a126c06b02e61df2124c1b5035a1c1a0a6c4b705b600fc3d487950ed6083402f807d006700cc373406d83ee07e40fd8d01054a341a01fc05f00fe00fc3b8817300d614ec37b81ad1c1900fe03f805f007e01ac036817300661e6201fc22900fe017c29d815b0bea17b40a685db007d053629d807f1c1a06b4130406d80d605cc376403f85960b1c28a82a5049900ce11481e11c6e10942ee824f0bde0aa4163402b9bd601aa010c4b7007e01b401581f503f20a7403880210cce0afc335865f061a094c3308673125619bc22f85ae804300ac008829d00da0d6c1a8814d02ce02cc0a0816f03ce00841978c0118b202dc345402186b600ac008814106a202cc036824903ee118422f836d057e0a2c15780210402173c2b08033016e1a6c70a869080672bdc62980c300650db61a880b30e1e1b843cd868b039a02a43b386bf007a2d920a6c071032e0b6c035853500fa07942de85bf0b4215c449183f508060afc1fb83090f4501b6015819705b607e40fd8071072201ac036816d0ce205342df85711c260fd439389df0f4105362e185f1018a1ea43d885271c2901b6038839100d6065c16d835b06a2120c03681751baa0db43458667080615bc2d083fb0299100e0fc81fb1c260fd439089df0f250db61a88dd5055e0db42f083fb0cf50db61a88dd500d6065c16d85a90b4615c42dc85c307ee0db41fa864907f7030c05b8af687ef065c16d84f91c2a0c1c335879d07eb01f402f806880db065c3cc86710e2a0abc03e85e10b52168c2b885b900da01a47098e8701ee166439381c70f610e461ad835102de059c0b986971baa120c38a87990dda0abc05480c315ed0db60cb806b06121e4c3d187110bc2168c2dc85c30be21e7418786688677130429784de861307e40fd89df06120752197c1f703f6338c1528cce8653336c5c4823b19850abe0fb81fb17f20a945fa402b8056098625b86fc80570d6c008802b02821bd40fa81f702da05a4113887312720afc1298704805707e40fd828b04c20a945fc8b8519a22c441ba823b00561892130c1f703f20984662428b83ea07dc0fd8cb9054a32d2130cb8304761bda124c27f007d08be1088ba082a70dc41b58d44812b11040a940319ada00c404a420d82e601aa0bcc84f049234b411f8ba081bf0d6c1a4847b1cf21202020c1ad0a8601aa01fc011001a3bea018c2390419006600c874b0022003400c803f0d6607d40fc80311a5a0d5c3a682290b2a05e406f8c9901aa1b6a01fc019007e197c0fa803103f2) (ReplayFast.packedGroup 6 0x1b41a4800d083a1c140d685548043001c187830d0602008425b802b0cce1e6c3c9806b036a08aa010c301061a0c3c00382db0692003401081970c161074085816f00ca01ac3b987690cc21bdc03e84c100650086151830d000e019c010806d005601ac03e830d0ee60c043b484c105b60d24006860b0dee00ce29781750ee2117c48b402b869200340b7860a80430a8c03380210ee606ec37b402186920d5c03282590825007600e80210546001c015814d00cd00ae0088efc804312dc015401d803a12dc3ca401d8f120af43d4875902e615cc03583c307921e9c0978690800f001c010811b0202019400e80330f120af43d4803f09f614040f881eb00da07f40a38704807f05b438981f903f60c544ef8723026a1c12019c01d00420404032811b000e07e40fd80550e0a00cc280831913be0c2439181350b3900ce08d801d007e008438280550cd6040400382db00da09340a2814700662d8a01fc03f0042040403284fb00ca24ac1ad81f503ee076c72c403f803a046c3ac401d80420404032811b0546001c15d801d04de1d3c02a803f0a0201b40b984fe807f05b43848319058a165409a86f4803b008415f82bb0202019408d82db06920d5c0fd825708261404036803f003a0c4c06f403f82020084032834906ae095c209850100da105c15f811b05460b6c02283071dd601ac0d686f9007e1c0206fce1f01bd092e0da820c842b045408881bf01c1040608d80210546001c16d876b05760afc3b287710202136c183824b0ed200fc3b1410182da1c2c0808055063104060fc81fb13be1c7409a86f680cb07d40fb81fb020209a4032824105522e7a080c1f703f60a9c080823b17860a945d8411b84aa1d2c0108259042a09a4032875b02360fe43b0421584da008412c81fb0556046c49582a70e9e08ec10a411b8606046c3aa42ab84da008412c834906ae040420984fb06061d543a7806503f207ec12f82911ad109b60108259061a0c0449587550ec21d6c136874c85530a945cd406583ea07dc0fc81fb00c909a6123823904d10a9e0fa81f703f634f41528d2684db08a41fc810084d307dc0fc81fb17560a945da4021896e0082099c42110610086010802b0f290086010878301070b043cc8753041a15cc1e183c90f2e04bc34540218106065c099802104d209bc13680710ccd09b63ca879b05b607e40fd807f0b26277c39087670986095c6eb83f90f2d09a60cb830f0602199c3c9822b8ece08ac3cd4133832e0b6c189830d060e199c3ca879300fe017c706853b0a6601ac0b98798810700843cc81330f360c3404185330f2904ce01080550cce001c099876709b61e641ad834903ea07e437e847b0376117c5c08cff045b08ec687408380420154333830d0f2a09bc041876680430154333800705b612840b9806b00421e6c18683070f2a1e4c01f877680431bf4010816d0e1d00860da81f903f604d439085f113be16fc3c9857107e9001e01084b7000e08b4333805504d209b4153879b02e601ac0d786fc854f1e0c3cd835b069207d40fd879908f20b043a9879504a60a2e3cb892b0ece0fe43e6426d8f0609a43cd835b069207d40fd826d0f3211e422e8d11050633fa136c17300d61d9c3c1826d05160c143c982290eed09b60fa81f903f609b2145c78304d21e6c16d835b00220d240fc81fb0f2a0c5404089df05b212fc6eb84810286000c0f5426983ea07e40fd831306161e0c3b3879304d21ddc114826d9a0e0a0c679426986b636443ca82c10f3205cc03580110dfa0664390832502da0502125c66106261dca116c021000e12dc033822d04960154330424b8ed60aec3b242498f560aec3c8422d804212dc003806703f207ec036822d049209fc15d82bd062a1ea43d589df02e6092c3914249845a008400384b700ce01b400e824f04d21e44124878e84d3008400384b700ce01b402a801c84c31ea43d58705035e0832127c2bf00aa1e22125c19f00d508b60108007096e019c036801d062608b415e82bf0f1108b60fc8021000e12dc033806d003a0c2c18982db01be0aec3ce825f045a08a43bc422d83ea07e40fd8cd11a562ed412382911ace112c0fe421383ea07dc0ed40df83ea07dc3c787890f0a1d3c0b980df03b70f0c11340df80d602043c589090bea176c06f8dcd0ee9037e1148774803b19ac15d82bf0cca19c40178673060e19a4329801d0452198a033c0df1b22019a06fc1db03ea07e40fd80df0ce61e4418287a30ee61d8412f825312561dfc1148d2b176a091c08040df83b6037c15e86650e9e0c14129878504261d9206fc1db045a1dc4330817300d61d943a582531256092c18280df0dee06bc6c9424b88ca1bda116c1db06b60d24116878f08f207ac0f888db03f908b603681db03f207ec116831b02e6277c035819f0cb108b612c822c849305cc03581af0df508b618282490eaa084e495822d0425092618281f503f6094c4958213045a1e143cf83f901be1f32116c1f503f608a43ba877b04be0fe45e1823b1a79084e0fa81f903f604041fc8847176a091c695410183ee07e40fd810083b70c3c03341019ace0a946ab406784aa197a017c17300d606bc3294007800e084c15e802f00ce1d3c18681010ec206ec37a4101800e084c010824f00da00bc1ad830d06021dcc14e81010dee01ac22f8e57065d))))) (q (q (q (ReplayFast.packedGroup 6 0x1bba076c11b0daa01a400686d70c52065c0e886ef0a5e02441f9838d0c7217042e180df84b21b92034c0690c9e037c4aa80bb0daa074407686d1001a1b5c0cc81510622241c3724151811e02240a6cd1b1812052465840ed92aa01a432781d105b601ca034c955017601a436a40bb811e02340e3818e80d3003436b86d1035a01f4374853903ca16fc2b88e1301761b9400686d70da206b403e86e90a7207942df857112aa1b744b88eff0dbd017e00686d700fa05342df8571036a017c176806881bf1ba406f86ef08b2003436b835d06961b4423d8481035e03b437285471cf2193c03e814d0b7618440a886e306020cca0a8c2ed067503b600686d70dde1b440d78459010203b4327811b0daa130c0a685bb0c2237cc0a7c2f50db905360068e870dad046e047808d038a0632076c00d0dae1bbc36881af05f23bd436e40df8dd2003406f87f10cf1037e06f864f0dba003436b80890696022c1a980d302ea0f2c368825507fe1b9206fc1d10c5102fe044808d010d003600681670da500360b986eb01da037c00686d5011e0224045816f0da219e409a80790dde046c37489730d3a024c0a780bf17b5046e00686d50dd601e437781350cf203b406f808f085a0ea449a814f1966024c0e6869c81bf037c076c00d0daa1b440d081a301da1bba080c089011a3bac708892d021d03b66f4864e81bf037c37786d102e6003436a80890116059c0b786d30cf204d407680930d3a07344b989350fb903b6047808901162f6c05e8ae881770bdc36e400d811e023400680bb031e1bbc06f864f0da206ec1ae80890696022c0b9816f08f619e46328c0f01722c8a06fc6d108be05cc37540bb838606fc34e8089011a21ec5f8408382e611f2036c4e50a1a138a035c0eb0b19019e45a88aa80cb001c26984d71205018e328870305c61bfa030c291050a34e2022c28f051a0a0469f40418352278201fc08f011a00ce26c8194805f0b6416984cd063900ae1bb84128023122c0084021899e071c700401d9aea2efc69a8241175100660ee853108420182008c25f1e8900360e0818c800f006425b800703ea07ec00e802f001a39dc33580650542018c22c87050f5606ec00885690f3a00842b8863706760832010c3f5041900460178007001a39dc03280630f5600743358705037607ec0fa82a108b207e44ef872302da1c4c09a8e750b621684776400d805e008400682bd00221c1401f86fa8023008400682bd005e00440158021001a121c017801d000e07d40fd82a1007e1164335826f0ae60e941e3858b02de01ac03e81ad0892131a015c00d005e00ac01f86910dce00cc09287a68067095c137402b80420af40178011806600aa006c02f003a004400687a9007e0162017c021003a001c1ad834903ea07ec15d82bf005e1e3c33882a110e611ec2c087a1008a065c020404580be16ac022853b073101162b785a700d605bc03586ed0d2e09440b38714805f008415d801d000e07d40fd80450cca0a8403184590ca619cc017820d03f207ec0408e870b7a3b5c2d0866902a2277c32c816d026a1952022c02105760114125817300d606b438380630df5011600381f503f60114033806d054211640418761008a001c0fd81f500da0a8422c808305c6017c77284cb0bee019c03f890904ae1eba041c2e300fe14b47b5406d808a019c03f802105760c9c3a7824904261e2c1c9876480cf018c032c01d01d9018e00383a6808b01fc03180450a760832031c02105760c9c00381f503f207ec150878513be160438f824902e605b403586fb1d061c32022c0210576001c022858108e61e12022c459000e392401087a30e02399c1f980650ed1008600e800703ea07e40fd866700421e0c15084590dfa00fc3ca807f008a11cc3cd82f90a5a06ec7b5879313be1c842d9816d026a1c3a022c01d0cce00843c1803f0f2a01fc0fd800703ea1bf4150835b06921e6423d85330b021e4c02f82e31c1a06b40db806b1dd61afa01fc1fb000e07d4150835b069239dc77f847a80430074333800703f207ec04187951caa0ccc0358e770a4e14642a0807d0f320b443cd8793036a0bf422e8f6a803b007402a80071cee00843a9855306a21e5472487930f060b740b68dd50d160d24006860b02e601ac05d83c3025e1e5a010c0071cee392401f816d004100fe1a4800d05761e743ac825f0aa6182c0b68691000e0d440fd8dd5007e30dc63a80b9167100fe0fa81fb051a30d463480b9164d0086003805500c60d6c0088349001a12c4386874f0aa61a2401081c903a21c7c0a186fb0c161af409a8093055d008602a874f042601543b280071c921e1473b878904920b840fa81f90f1624ac730401d80aa008400e403384aa1e22010c055004200ac0038e4906b60d240fd847f00660af43d487a11bf61ec446f82e680671e246fd825309390076003835b069207d40fd801d0f061e543a98dfb04a61e6c23c828a80571d7c15e874e80430aec15f878e803b1e0c1608798800f001c1a4800d0c1605d40038349001a182c00e8327000e12dc13780d10ae5007600e80210ed600ac00e8021096e1e5413f800706920d5c032841b021601b4019866b049e0982019c01d004212dc3ca8065000e0d5c1a4802b0836042c031824d058a0c62015c01d004212dc3ca800706261dac33580650a02) (ReplayFast.packedGroup 6 0x2ac07381f7059603ee07e80fb05c72b845ea8b6b174e03de2c7812101ed0b7e0718ed101bd0b765b380ff18c50b461d085d28593038c12b82d10592150c20c8ec101550b4606580de8597190c07f8b8e81db0b2c0768802859706cc0d8881281f313bc22240e79e7a04b4090899081bf037c0738c0c81db06f452440e781be039c0718e5e81cf03b407380fb169d03de014838f0192006c1b385f281eb02bc1d08db31d55037e07b80f901ea038c06f8e5f172d0b2612b8856858f00a41c785f2834713140d142af9472047c4cf42ad8092004a155c91b11e90aa62758ef6854f0d3407041419c620502152c18b0225019603285248533239c441886a851736cc0ec404d830a0132140c541140509be7788524806b0adc01a8e2484db3c3c430888a84d308cc11883ed05a908660c981911b5611544ef419d843222c203ec07d033a244470940859122223c42c889910fa021444b424f905e093a130c2c1057a280212fc9fd057e27ea12ec3470799094e1a7847e8073045c21780388433086445e4251903e0afc413424f849e20741708816849f0b8c17c8aac849b093417986aa849b205c16e881484970d541a384168493049c350422b85823812109c2f5120d08364258ef883eb0df40fa41fd89b23b3c0c881f71b7a277a0fdc3730c3901a611e806883f3002c0e8895483ef0fc406e41f581a23782063c2991d2500e607480c7007107c61a9834b07a1017e1cd88d28023017c0084007800e09720f5c0070b2d0796003844c83c7001c46441e1800e11ba0eec00709a103c600380f0839f001c45041c9800e22ba0d3c007091d069600389028347001c759419f800e37b20ccc0071cb9063e0038e0882fb001c3154159800e37920aac0070991004e003801282a3001c1af406d836a17c46f8806c829f36b46e7843e823304646cd411b81ee03e45d3411981ee03e45ec410f8482091c63341019b460752072c75d0eae0afc3a84061851e018204ac1e301290206040833680d302240344037891a00da05fc07f1c1902a604786a4810f0bec175407b83321862005c00d0202021c072800b01520d6408f8de900f61cfc39682330e620c2c087408781ca02a4044808d010e02a4005835904660c2c05f800d0116023435b86bb0d8208a4646811718b5039608c862901ca1b2208cc0bf011a003408080d501122fa4314834b06b2105c22d4101801a023c04680a9031e0404392819f024e1c5a080c08f011a02a40c7800b001a18a40e781010d4d039600580a9001a049c6f486ac817f18a4047808d0152063c05f86a7001637a407240bf83ba18a4047808d0152063c05f81190a86053a08cc00b011e0234054818f001a0d6412c81cf04660c2c080800d03361cb439f8731021f021439d40bf8c52002c047808d0152063c00683590d4e1b2412c86c50d7608cc35b830b010a02fa072c1c90d5902fe05f86c080f702a429f800b001a0d6439682330e620c2c39d8e3f05ca370439a400b815201ec007800b1dfe0162040c081001901ee314807a8103048c04040bf817e02a203dc07b021e039c07281f0821f003403d8119011e0234054818f0d4e1b1418f85430d5a0f6c0d3853b034605f40b481750d461a7c0ac86cc80f702a42a1807b001a18a41ed40818fe21d0a03dc11b01520034044808d00f61b1439f810f081e049c3d2407b8c52046c0a8831f011e0234054818f001a078404586ad0c96069c040853b00ba312c643815500f616fc0f2415582aa05a435141518236023c04680a9031e1a9c047808d0152063c38b808f011a02a40c7800d0112043c20781270e49046e047808d0152063c0a8819f02350546046808902a2069406f8be8833f150c0544151801a0544090866c82a30034708811f0cb5046e0068101823e1c5a054c0a902360402054c19f0202038c054808f011a06cc0c68150833f040400680a9023e1d1a080c0a9011e023431486cf020206340cf4101820218a40ba835d06961a7c23d81f503d507c60068089011602340f841eb801a022c04681ea83eb068c0068089011602340a481f197d2045c5ee41eb98ca045c64a41a3801a023c045808d190e045c6274101815204040f587470e2e07c40d186f083e302a433f8089011607c45ee80c315f107c60068089011a045c05b8be883d7003409186290ce9067e0cf86ac8203023c046818c815304040b781eb015219d20f5c1dd02de3844080800d0d26047436441dd82420032054c00d06ba023c044834b01161b3c0b986cd08f61a7c0b3845f0d4602a462c8c65028a2f9a0edc08901161fda0e4c1990d3d06a646b81d2833f067c35341a7834e192c0ce86a6834f066c0d8865682a31ab43a381a70e2d053e364874303361c92034c09112b5017e23a82c8801b003402f869d00d21ba409686d680d31b740a7805f0d3a02240468bf110f6140412c86e500d2193c01e82f716f203945ae406980be1a7400686d7011202345f8887b04b21b9436e806906b208cc185890705be1b8a0a7c06900be1a7408dc089011a037c076cb5101d22fa206fc0e501ee2dc2034c05f0d3a003436b81ab0da1017e044808d021a01a402f86ef081e024202fc0df09b61bbc327800d0da2075402f803f0dc5037e03480df01da0b6c034811b0dba0bd416f86ef0dc614fc20784cd0a0d046e07681d1029e)) (q (ReplayFast.packedGroup 6 0x36c273852481eb03d457f80b715e104fe09f89588357061c77741a98a66118c46e822a833b24dc49e82c11281066e0da87c8831f250c0da87d082ff06bc0d687da82e305c40bf896d057a25820bfc17f057625920b8c95d02e225620c1c1a903b105fe1608171857e255a0b5c1e1040d053e25a806482830834023413f929e257a098c89f11320be43dc412d9cd61ef2095c0e70fd606cc3f94129833606c43fc412185e60bc43e2411f823a2aac55082e9103104761c4824c8237046c3dd82ef0f79046e179832a8233111423c40c1857223ec0a84017802e030416340ff93aa048c4bc40fd870e12f207dcb8f0482365207bc04707463be2075c395093d039e0d581b70372202a003c0071e2d03261d68000815728ac4d58a911c7e29ea01ec0091ddd009e01380ab01c600f406480f701ce215c2a484b501d5039e30f84f701cd03de07b80c9007a009c05580e310ae111c25a8bf1095e099a07bc0c9007a009c49d80f68193009c21c803d004e03ec1e180c881f700f4013825711e603de01e802701c603746d68bf081cf039c30f40f5818602f45f140eb859a2112073c2a90c5d03567058e70807b05bc01e409d86e20dd43e58c48807b009c07a809d033e066416480fb02ea3c24165846315360f0412a822301ce035401e80eb058200d45e640eb804e0e9403f83ff0aa203aa07ac0270156038c1e383c5076a0efc0bf821d087210f4068816917e2023447c80dd0a4a0d5424f81990416367401a811b01fa0a4408c40eb94c204844ca40e98a4a371418440db834e12f204ec00d0242027206ac9c3025a04844cb409d801a047c3a1409386b20d2c20a408581a603bc1134027813a038c049825701aa09cc049809d01c6009c2a5817102fd009e07180ab01aa021404e8093004e095c19a82ae81ab0274049825701c62fc4257854b1ec6038c0698169061d024e0558ed3012502865148a13060a279a049c0e3015602740428257026209641f9819701423d8c14c81c11bd2024c43e889f1132223c42c84c301aa14b417a8182814302ac04e843b01c6034c0b480b3076209aa04fc45f10d9021604e809f010a095c07180ab013a02840bf80c982e63d8a042c09f013a02ac071843504ae096421d8f63029e0f94064850109d6070c16b852505a21fdc04240c987e6027405580e303ae03d43fb8299113e1ee444c8f4702e6227204fc09d0156038c06480a1025205fc0b881d903a6027c0448037031d03260558ed3013a10ec07180ab01a6022c064816501663aac0f1826a819302ac07181d909d60c7c13540a1887e152c29f81d8813f027405580e301a6027c0b2816102d607640bf8db2813f02cc30283a10a960a2a04ec0e3062202746f484190156070406d8bf1033a0d0404f8343015e028407f80eb085e2b4c0648f048143038c188809d1bd210645f88027033a0b8c07482eb18990276188816706823cdc1888341015a038c055809d0386036c0f3825501422fc40ce80271dc6027c1a28129070e08cc07b812b023a0cbc292813f061a3d0a09fc4a30061047608e88a482570484095842f10aa216c4298851026a0c4a050c0ab0622070c0718dcf0496140427e87f7027e0cdc0a080a1024222ec18587c281431ed4185885e813b0d0479b8311068202b40718255013a028419e414190b60484452409d84aa0c441a080ad01c602ac0eb841903ce0cec04e809f00120d1409483870282037411980f7032a136418c823d02e60d1a08ec11d13650d1e02b88d8867709540718419062202ac5f887f7095e099c19b830d06750d060b78310867f0d0c059419d833a0d045ea419d81d203fc652406780ce067219ec7f7066e05cc19dc0e306761f0c46088c311763c147a3433b8242218c3da885f0c76219219bc851024221c218fc0ab01c60c7a188c85702d20c42197c4ed099a232c11e431f89d613dc18f43218a3e061c0b1431190ae039c18880ab01c60c8419780271da60cd6044802300e2004c0258322865f02ac07180d317e202cc20c84eb09ee37d2190c0e310ae02ac0ec831103a6235c26780a906410c8e134823c8153008c05443218156034c5f884f704d503ee07d8a5d023e26ea164c32105922022190c12d02421f7a18fc16102d605fc29243118622038c7178315868a0372188c85702d20c42181c4ed06050c4642b831101a50b2e798812d05950c4e1718cc104763362188c0e3061f03741a680b281f704b409089928127024c07d80c9159e03a4573430d841e089a185c03d05ee160a184c4d302a10c1e71c849902a10b864ea8a4314820b84310430580f22a52180c24f1b9103de18080f701fe0c146c640f797522f5c07b8ae2860b32146a980f716990c0e27c85248603321407f8b6c85fb017c10e42ed8936125c0a8411b823630c216fc4b30972149216ecdbd056503ee5f780e916bd037e27584f70a4902ae07180df01f636b405580fb01c6037c16f82dd04e73d8c139854a85bb03ec0558f3681f7037c06880fa859704844bb40fb81be032c16f80e301be009c07d42c9823e1f9207eca3d023e2682055c0df01c602ac050809f1b5a0e0c07e40ab82de02aa07ec2c901f703ec16582dd01fa03fc68e80f719f90bae58480f7193902ae07180ab088e037a165cb2101fe2b5207ecb9501ee2e2a055c0e301be009c16482df04ae) (q (ReplayFast.packedGroup 6 0x124c2a28187011e073c0ce84370a4a38c403281a507de044401e863281ff001c0478143031604dc0118012814f03fc5218a79134e203c71a80a70189062e01186148287061c0ce8185030e050c7268007039e06740c5834d06aa02bc02483d48287095c0c381cf033a10dc21e88f312ea07ec1be83d11dee18cc004814303560a920fdc1850317038408841858222061408a4187833a001c0e7840d030e10ec047840705da10d42928e3103f6062c6f0810c830f0674003840d011e101c176843b086a38c429281871dbd07ee0a180090c163ab20f2cca3168a361c6a387fb18f9078e52382e11491073e0b48006836f041430141b591463c9444341318262226448388848367093c48340eb81d63c9433f416b8016004a0abc7b9113e06d4442406b80520e3c035414f9562206c7928a528233278c5398a2514ea01e450840e985f60bfc56040a190f222fc43788bd00f22202003c0a10a7e0674207811904ae3bac12c80e90122001c0cf819903c60efc06881cf022a04440e380e106aa11fc28182db101e2a545218a29027714d403e40a18232028406883bf078e0964074819d087202440888dab033e082c0cc831d047a29ba050c119027605d412c80e9033a095c0368521022a02a40c880a080db002c0cc8259033e38441f988eb00d904ee09d85211c9a046412b817502de09640ce8091033e06640ea847d02ae034c0a783a30059055e08280a90329053e048819901a60e8c15b87d88277046412b817504b203a40ce84070216034c11980b301160e8c0cc88fb033e082418e87d902f229ba08cc19d02323bac0bb813b081e02440db413b833a079408cc13b023204ec0ce84390122053a050c0a1152d053e0cf813b0872067412b8437087a053c31a8156829f05dc0a781d482af05cc479821c827703a40ce8157027638440b58115041a05da0b5c0e904ae09640ce840d1bc207ea0abc259011203aa09dc1b304ae0964074819d040e393429082130a3a109c214839d02d605dc0df818104de08cc05182b71c42008c0098199005a055c09d823d156105ae726825704b212f40b581e1063a08343fb8233047a228a109c54b087e15140bb4207833a095c12c80e9021607ee05687f7113106ce0ce891d04b203a40cf800d0d1e048c39f406d952e203c5378a4305fe01b2075c08b0fee1a3a074c19d0366103c04880e904ae14fc0038199041203ac06881e380b610fa075c19d081e14fc77581150222065c0e381891b56060407082fd087e14941a280eb006a380c16d890703c600c451c41e3948e0b0451e4007878a001a020c041139901ee03d823481d70d541f780eb0a49070e1938298836707ec0e1800b01d2067412b81b3022a034404c8e4d12a6066410d41b381d2095c0fd81c31c22002c193819d080e103421a843b04e6081c1198199063a046c0f18e331b72120c6fb818d0366242c10982671876360c0a5822a83c70c9c0058199063a095c10582331c22067475680990026012c0d9821303c506ce0d982b485330c64127828b9b0230ec6ae87f5167d09ce005819e83c705e40f18f25147103963ec80e50331070e0ce80e90386034421c8111012210f421b83bf078e0f140cb816f033e07540cc818901b206e410982679e4a29244ea8a3905ea188452341c384ae07ec074819d03860244726819904360adc4a983a30132034a10dc47d0436084c01641c384ae07ec0cb80e9033a0fcc203840d086a042c21d80d301163a5c060816f033e09ac0ea81990a3e12fc6df82130602292451c82f5038507ee0ba80e9833a03a420780911dd605dc0fd81b7886e06da0fdc0e9033a079620780911dd605dc003c53f03ca10fc2138006823310e413340e981d207ec08c80e904ae23cc0ce84390c6a0872126c24d15b208e4570424d848e08ec59b421d822203840df81768233046404580890fee095c34041e388ae28e208cc1990231046e193882903c5046608c8e4d033e095c0748027015a093408d8de11c420d0c10e802d91d6361c5a28d89179a00b46b0411b864e0c7423e811a849b084c126895300461fda08cc19f04ae04620fdce1102ed04660ce840d064e0c740748027086a10ec05681191bc2046e3fb811b049a2cfc63c8c3b03f6360a126c89305822272109c3270fb103a60b980e904260f0c006872902461a02109c00b032e022404581730fee1a6433f82130d0903a60b98545049a0eec1d984b5033e10dc21c80e903aa099e0ce863502290936126820d8a8a083421f8e211e2d09362a2820d03ca37543fb8545087e109c72681e504ae05cc19384bd033e05ac0f0831d0236067408a8233032e08f4483888684571fb44ea81b513d908360ce8407081a10d42a280db040f11140cc8480830306740c0811083c7179c17882f3103907060e08a3883af062408841c981fa182a0e1c52d0c7a102a0e0c88f0246267a0dcc3070a4906de0e48de2833b067401381b7033a009c12b8259037220f40b48941123e239c49e88fd126612241ff84a90fa2015449b41b982ea20f20dbc16f0b3d066e47b819b11c905fe0bf85e9126106760db80b51ba606dc05a8dad004e095c0dc8259036e02d40f880cd033206720dbc1c104ae059c0db41c1838202d40564077804e01da0e0c0b51e061fda0dcc25702e606de0138f548367147c18341a7834e) (ReplayFast.packedGroup 6 0xa601480410016025427d8dfa80830104085802904aa1e340b480d30c0a035405983a101bd010601482550f1a00a4005819907ca09cc12a817500da05444758041077901b601480850132032c083838302ea0f942048eff0a8205ec5dc82551d4e002c009827300960ccc0a682db027602ac06d806d083d036e1c580db0492118c0ef81e4810b05a475680d301aa1504267852880db01042518b95080a33ea020c20d19fd00a6020808d0212041c1f3808500520664756851101ce08cc0af8db91bee00de022811a805301041f3823304b6041c0848411010a023407182270332212c01b81310fee01b409180291081048e20f81b480531fdc01481e30296048a042c25b0082041c042406d80da05da0afc273063902560738295012a060206dc839024e036a098c4ef023b062c23f4087823a080c04340ef81de034a06dc9d9143e068440340819362049c557407d83723c9408e81f31495011e14a80ae808301f44968199033e020408580231daa032c00981750092012c23e818d00820c74022804718be2c7467c8c910ff63462040c07d125a067c0cc810d010205a406980d5852a02ca040c1d5010205b40738181090622e40ca408183aa153c0bb80810fee0c840988195044e057c10940819096036a036c06d00cd01f606a817503c2020404c810b01121024208823300262ee412d819f0096089c0a6802f043e0c5c1a7847f008a06e408e807d02f207cc0e183ff04a1078604080d501120264028801281b7089c3c640d5810210446f040818812104408684fd09d613dc06a808104d6034a06ac169021a071c27b84eb118e096c113805f043d02060bb808101b5025606a8e5880f7078460f404180821fa404a807a8083025402087e8842f20045c081a7047608340a48cac84270b34415852483bb07746a0421184220a0c148823b1ad102e62e38283052231dc05c8c38841b08b45cc40299b0e31f45a28c41005224ba102cde3118907ce52c8993143e38fc52a407d902a2a8c5258aa5145a14c403e41e183e62d8a096c1e1025a00220f0c20d0409069e6018cab029233fa0a3cc0f00de33fa008c2e5002101863f18807024e2092022c04500c103f63ff8b2705122cc2022c04501fa0a4c0f040fd808a03f46a3412d828e0a3414781a7183d047e09688ac810f0474043811e841b0834146828f19fd083668b829319ed081e4868daf02ed053615a851b0299018627480611a9a0a0c6be42059a26346c1488cf88407047c17282fb105906e60dc8a5a808f011c2f341b9957e049c4dc414d8a3e148c0dc4009801205320f9c23b18650196032802a80130024622814519d907c60f8814783e6051c23641f399d2051462041f19a2e32bc0a48c0683c72d6c60b823b185907861448d3683bb166c5ad82451875073e11d82471ae506c640a89ef154e2a7c4c08aa082af077416c4129825216d4402413182ae04c209bcbbb04722e9206cce3301b204da0aac1550a0904ee51c8a73101a04ec51241379c6606c2019c03303ee277a076c0ed026d0726568811715a506be5818117161105460d7822a81b303640a841c590da21fc3dd88a90ada228a0e1c87304c206ea0e0c1b90182148c1c2885c837b14dc01d41bb84be21ca0d8ce2702a106be0d78a490376200a0d7c1af0d8d06ae1028c1681ef03dc60c4087810e208a07bcd4d029232f201bc037073603da0d2c1a50296069e0a28cc2834b307c0a38bf28347009c0d14075800e01d20d1c00d0cea0494364419d8a8e150423e412382460b3a0c7ca71111e04944cf412f803e080a091c123025e04944bb418b898a11120c3c97b024a27da091c9dd024625fa0c0c9190a2105fe013836e82b3056406f800a82fb06f40d889e082c30fbc1f582de81ab12e406a40c19b320302001cb650006315a0a1cc71021f043c5b4413998ce31b411f8b68826f063c48f4037806e07aa08dc1f30b99040e09289b481ff0d3c12e40fd850e35ea07bc53d034d03d608683e7005503ce032884481e3009c4678ef3107903ae4478a73075229c2074c343121d039e1aa896e81cb03940738c19047e2d4a073c23704762d72072cb571826091461740d589660b340f040a781ce05fa04fc433034501b610b8ef880cb0f8444a4047823603a4411403d81e6294a016c10314a5001e12c80068043229c04f88a88013052c0a38bfc800f001c0b68009000e095c01080f701c9008601e8273007a001c0ce802d080e002420681670042073c0cb810b008e058c045819e808f058417687f701d500f6016843b086a06742078007080e002420683e502ce095c01081cf004e011c28f8163011602bc1d1834f007a0adc0368de10332070c6e1802e807b065c08481d5006600f40e040478a4a0bb40468603001500b60038257004200240e7819d012239342908163015e0e8c1a1834f02fa11ec01682b703321f62016c091033200b201ec13103c60c040538a7904522a3a010c009039e001c0ce8257087207c44798975007a0d0c1bc837b06fa044408a80af1b56011c07081c5004206646e1831d13be08f408f88d901ea1e1c6c1403d81aa0f42004c00701fe061c01e81cf00ca15140478493001204e407e80f0814f2a5c29780a68013124c09b8009039104de249862d097901960c380ff0a8a00f421f819d030a060201ec00701fe)))) (q (q (ReplayFast.packedGroup 6 0x5d40b7803b044e03bc04c80fd009603d41918269010e005c02a847c802f02d401d8007008a018c07b8aa28003001c0028091032e038c0ba816f02d202d401d82db006e0c5c18e807d099a136c0e3826b1c9e00040688111013a36ac070802f002b0f5c0258013002a005c00d801f065a07b40378af4803f110c00e829104e1006e01d8007003600a4483802c8037040c0a14017813a00c402e807e800305a401d831d038e001c0ba8037062e133413584db058a01f416d80050122065c08080e302de02d4294822701ae041477e805f0086012c10f814d05460f5c00b803912a2000400f808f03da0cb43e681af135d00064a88007127e024c00d800081272b7c5708ae30946072421789c6811f007c12387cd040217142e785e30ac209940008b3a80730254049806b0072023c0008ad6812731bc6388afb085e029a01cc06b011e00045968b2f00722c12047c5570aba178c2f58265058634ec2518d3e80d71f3404782851a76325c0358b26802f07940a98017029e01fc23180ea802f001c0ff80170126091c217822f14c5024e5a18c7b0f9a259a00bcba1165231ac04980168207110c30e80d5849a035201bc4f9006d018e4a8832d15ba2d1c5a48b3500c604ba07bcd49085e352a076c3450429020e01d8eeb0105028613a802e8057276401589fe807b00f44494051814224943ea81ad11d9004613482d306460144008405780ae23ac1368d1e813b02746ef40eb902a2a8474a8a4a812f3c4c04b4055870e0152064ca6b101a29b41748072817f23640d840bd8686094a05dc03b000e02ea02ac4f3023900ee02a803a812b02546a8836b1a9d02561b18094814f00042ad860f01920ce41c7840118e102561b28d528127143c6a1408f98e63544598806b193d015e0538056811b193451880ec80f3001c3c6401b80363aba039c09f065a03da02ec1ab065a025202bc0bd03350086075802100ba015c0c3405d82062aca02bc057024a26dc4c380791315015e55a8a1500f228ba010c02110b6329c08b8c8280a301744a4403b80ae014407e808f02e605bc0288057000e00ec77f825507a605bc0b38007015a004c3fb808d12aa024c1d5403b811e014402b803b02d50176468894b0fa6253447f8913128e108c29b848903423d3a01dc17302de001c0cb8013126a076c34780730c8e14dc01d868d007e19f402e80bf05ee1a12047c05100ae03f404740e7821204dc0e782411a61023e028805701ce001c009808d011e002c0c180050221022e069808b002503ee07d86428213369c0e78bd4820f041c4354101800e096a07ace7b0201039e02a805100ae05ac07382250536095414b805100ae065c07a80fd8112004a07cc983140a049c4f040f5802609a404582d301a61fdc34780730c8e06f434640e780a2015c009834b041503966218d8b029233aa06fcccb184e05246b140db830a3ad40fd400f801e120a06cc835107e20ec3d983ff109102de5ef8aed016e2bea06acb2f164a090456b40c59df20b7205dc37f017503060d281a6817b05f409540bb849611fa050c9251e4a256204fcaf11696052458a4095968a2c4c0a48aee810321a40d9886e80ff275c48389f480d702f4035407d853a057203dc08f055901ce003869280d710bc035406d858206a2032c1290bfd00460e1802711c623bc47488ed11e20044470406381fa2caa030cbaf179e2d741d78adc808f087c24a82b48083085c03d814b028a0ca201eca8307522a1201bc1e70a9d00ae093897c80530204527400d87d2047a002c029000a00ac1f183770b4a00346f18928800b00142c88037001a1e3201bc00d0052034400285410a260ddc0058ead013e133c102400d84aa0016006802900ca05bc0068029000a0192007c13d08a6064a002c00f021200a4006802b01ce25540b48483033e00140ea400f8052034407a800d9dd60034204802906ee003c05d81c7099e39cc518803d0a3612ec27a84ef0c5e0e5c6d582b70c8209f41508036807b3bdc21580d8801f00343c6800d081200a41bb800f096a0edc2158158801f0ddc3178969072a037c0fa8eac801b00a400680bb001e010412d400f84b6003401480d1038e28c426780bb08120ddc1d280e307e60f241dc822303d6115410c842b01f2113c15880d903320f3c2938087008a01840dc807f02b618042e0800f018a29540998a5c801f06ec0ee89ee801b00a4068800d03a23ab2006c25b00520ee41e480d1019e02d4204837701c6088c0238197021213f428084eb09ee10ac01e83e505ae003c13f8063001a1cb4093876c80c7003404780e504e204e408b8c9f193632240a48062801f003c13d82b3008a1e0403e403d881210ac0f580c108a20b541508045010e01f40dc890703e600f2023c02901a23ab2020c1d1064a0ee40f5844f00e6027c1e74029805201046f5854d032e042c0e681bf04aa0a5406d80470fee226c44f886b0f7221f444782ff0a5618c42d68e75026a059c43b40418052038c1f98041032e042c0e681bf039624b40b9816702de02b43fb80d5014202540e283e503320c74459806d01ca362c64083691695041e44f839f1131036e0b280b38166034a06ac7b710de21d42bc8866810b212c3fb406d8242047a020c0291dd605bc0738ed502ce120c0f48519021a0f9c3e74029808200a427e892d0129) (ReplayFast.packedGroup 5 0x2844868207062e3bac11e8045017d000601d800104aa082400082550012002c00b817502d200ec003800f002a03a446a80b2802b05d40b7801508fa015a00ac02702de0a041188014802f05bc0b4800f1da238bc1a28233004e005604680fb1265002e004800b000209540ba81690076001c0028113022a36ac011809b0152004c0258017002a0ccc11e85190a82064408c401586620c6c08e8014802f002c25382a702ad00560058a31054e0552004c00104aa05bc00481d90a8200540b781d903a6133c0ba8169000e09ac06981ef1252120c06e8182802b05bc0b480a91c5e0c540c1400982d2001c00280090152036a004c007000a000412a8175016a00ec00481111b56062400a8333047a0b5c2a0819d11b2027400b8e7d019227c413b89f913de0b9c4f940179d9203ba00ac007000a04440c48dab01c609540ba816f02d200ec198815d0a5209ac49480e1038e005443989e3003a00ac22e80f8802b001c1de8003813a110c06a801d0c3a05240014009800e0014000817502de03440658009066614642a081b68013026407e804b020a00ec004831b03aa13640db40098076057412a8281038e08c400480150062278a004c009002b0b6c003805b0606121400a8a6b0156289c53b8a7f00322a0a00ac007077a00463e6821100d6043a004c1e5006229cc2318a6a800300040b4803b00360402000c00102ea05bc0b480b50076001c00b84470202088c1e083b9002a003c00480bb1b96211476280270a160aac06081f100220a444088217128900460208065028d002622380270556007c004400f890601241aa80dd001d0026155800908fa031c01a8a31002100262848009025a04fa00fc447062e0c740fe80291c9e007a014ce9109e2062a00fc00b02aa07c428d82b702e1005600b8101078200040b78169000e00541258ec50906060a00ac16f0002005c08083c1044605d40b4803b002a009c0ec81d3099e007c0c18d97018a09e40b8804500a1007e06e81f71c8e0d5411e8df708fe01144a24015802e033c0008447000e05d401b816f02d202d40138077002a38c424140158076057404e81d3062e00fc16d81d909b6065c0c1803301ba07dc00a4017800200ec080822701de029471780891da2008c1a183450026087c119804b01420c5c0438027047a005a000c17502d200ec00380e30202006c00280010226024408a8dab01a2026c04c82270026012c0178317010e08f400b80bd008e11fa00dc2251bf2245419f80d28003065c0ba816f0076001c002800100360e9406881111b56062411e82d7010e01fc01489071496294c03688048037001c002810101c6)) (q (ReplayFast.packedGroup 4 0x59c0b9893b046603745f8800902fe110c06180d4801b00040018074801700ec00180011e06095400a807502ce05cc0138009906a20fc421883710921abc42640038012001c00280010016000c1e980971bc6075c08a400380160024003800501c60004006800f02ce020c46680ad022236ac72787f7000e063c001886a801f00240008078801b002c0048007000a000408a807902ce3bac0df80ad0fee041a005c009000e0014000803b1bc2388431a80230aea0d0c1a28059015e012c0058105046601e40b381731dd606fc01080e70062004401e400b8fae147c28c88b902c63872004c00904aa001c00280010076044408a8dab0016059c0b98eeb042a06fc056831d127608f43fb81c48017001c0028009022a065c08881891b56024412a80010076002c0b680b101b6003c113800d041e005c773853d08e205840e04017863a08f4420400f876e1f1c6f1400d9b56089c13182430fee083c10f82df069a0d3c77380e11b860c742e48081001a08f4039400b800e001408a81970222038c01d8177001e002c00a80ff1276374c7488dc303f6038406680b7005e071c0e180b9000602fa00ac085044d002e033800a801f36bc0268140801700c40da400984aa00040448007000a00ec6f08e210c6a008c1a18345044e004c119821f0096) (q (ReplayFast.packedGroup 3 0x412a800d02ce05cc1c08915068a02b406e87f717e20022006c255001600ec0018df900020e0448a8343068a02bc06e87f717e20362005c003001600ec6fc838101da2452005c0030002028c005803b07020452005c0030002028c01d802500b2012c103800b094205b405687f7041200ec0128059009601ec0cb80a301c609541108381053e245408881d706c20d146d580e105b2071c04383170102018407280df177a027a005c003007608240718003000200ec12a82210702245408881d7068636ac16c80af010e0c5c3fb80670515000e00580030002001c078400b8006002c2238007000203cc12a803b001a) (ReplayFast.packedGroup 2 0xc000803b000e18fc029804f0012067c1ac8005108a08cc0344005800a0242004c07102d5000e00480030002013c02980070346004a001c001009e014c00140098002013c02980fd0115000e000800703f2004a000c03b000618fc01d80030412002c01d80031bf2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19871 : (runProg 6 (evenMask 217) (s19871,get4 s19871 0) p19871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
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
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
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
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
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
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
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
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h68 h70 h72 h76 h88 h90 h102 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u71 := (R (R (R u72 (R (R Z400 u68 68) u70 70) 72) u80 80) u88 88)
  have u104 := (R (R (R u72 (R (R Z405 u68 68) u70 70) 72) u80 80) u88 88)
  have u77 := (R u79 (R u71 Z748 71) 79)
  have u75 := (R u79 (R u71 Z751 71) 79)
  have u95 := (R u79 (R u71 Z754 71) 79)
  have u111 := (R u79 (R u71 Z755 71) 79)
  have u40 := (R u104 Z2030 104)
  have u7 := (R u71 Z300 71)
  have u69 := (R u79 (R u72 (R u71 Z328 71) 72) 79)
  have u67 := (R u79 (R u72 (R u71 Z331 71) 72) 79)
  have u87 := (R u79 (R u72 (R u71 Z334 71) 72) 79)
  have u103 := (R u79 (R u72 (R u71 Z335 71) 72) 79)
  have u74 := (R (R (R u76 (R (R Z613 u68 68) u75 75) 76) u80 80) u108 108)
  have u92 := (R (R (R u76 (R (R Z616 u68 68) u75 75) 76) u80 80) u108 108)
  have u28 := (R u92 Z1394 92)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s19871 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5137,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1736 u36 36),(R Z5573 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2775,Z7226,Z2775,Z2775⟩,Z3764⟩,⟨⟨(R u15 Z768 15),Z5254,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2137,(R Z5770 u36 36),Z2137,Z2137⟩,⟨(R Z3016 u90 90),Z7394,(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R Z4214 u36 36)⟩,⟨⟨Z1093,(R Z5344 u103 103),Z1093,Z1093⟩,⟨Z2375,(R Z6776 u68 68),Z2375,Z2375⟩,⟨Z3223,Z7697,Z3223,Z3223⟩,(R Z4404 u90 90)⟩,⟨⟨Z1470,(R (R Z5429 u87 87) u90 90),Z1470,Z1470⟩,⟨(R u113 Z2573 113),(R Z6960 u70 70),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3491,(R Z7843 u108 108),Z3491,Z3491⟩,Z4650⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5173,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u104 Z1845 104),Z5660,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2814 63),Z7257,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3859⟩,⟨⟨Z913,(R Z5278 u102 102),Z913,Z913⟩,⟨(R Z2183 u108 108),(R Z5798 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3071,(R Z7481 u108 108),Z3071,Z3071⟩,(R Z4260 u90 90)⟩,⟨⟨(R u24 Z1186 24),(R Z5364 u102 102),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6837 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),Z7733,(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4492⟩,⟨⟨Z1506,(R (R Z5466 u36 36) u87 87),Z1506,Z1506⟩,⟨(R u113 Z2635 113),(R (R Z6996 u70 70) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3566,Z4704⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z5200 u103 103),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1934,(R Z5712 u36 36),Z1934,Z1934⟩,⟨Z2912,(R Z7286 u108 108),Z2912,Z2912⟩,Z3885⟩,⟨⟨Z980,Z5310,Z980,Z980⟩,⟨Z2254,Z5849,Z2254,Z2254⟩,⟨(R u63 Z3127 63),Z7595,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4294⟩,⟨⟨(R Z1285 u90 90),(R Z5380 u36 36),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2524 49),(R (R Z6875 u68 68) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3293 127),(R Z7759 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩,Z4540⟩,⟨⟨Z1529,(R Z5500 u87 87),Z1529,Z1529⟩,⟨Z2689,(R (R Z7022 u70 70) u108 108),Z2689,Z2689⟩,Z3619,Z5069⟩⟩,⟨⟨⟨(R u15 Z634 15),(R Z5219 u87 87),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2087,Z5740,Z2087,Z2087⟩,⟨Z2980,Z7350,Z2980,Z2980⟩,(R Z4156 u102 102)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R Z5327 u90 90),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2351,(R (R Z6729 u68 68) u70 70),Z2351,Z2351⟩,⟨Z3201,Z7620,Z3201,Z3201⟩,(R Z4348 u87 87)⟩,⟨⟨(R u92 Z1376 92),Z5404,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2541,(R Z6915 u70 70),Z2541,Z2541⟩,⟨Z3359,(R Z7790 u108 108),Z3359,Z3359⟩,(R Z4588 u36 36)⟩,⟨⟨(R u63 (R u15 Z1573 15) 63),(R Z5541 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2727 113),(R Z7183 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3688,(R (R Z5092 u36 36) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5145,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1760 u102 102),(R Z5599 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2788,Z7244,Z2788,Z2788⟩,Z3793⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5261,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2142,(R Z5775 u36 36),Z2142,Z2142⟩,⟨(R u63 Z3025 63),Z7413,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4228⟩,⟨⟨Z1111,Z5349,Z1111,Z1111⟩,⟨Z2381,(R Z6791 u68 68),Z2381,Z2381⟩,⟨Z3228,(R Z7707 u108 108),Z3228,Z3228⟩,(R Z4432 u36 36)⟩,⟨⟨Z1482,(R (R Z5444 u36 36) u87 87),Z1482,Z1482⟩,⟨(R u113 Z2577 113),(R Z6970 u70 70),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3498,(R Z7848 u108 108),Z3498,Z3498⟩,Z4660⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5177,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1873,(R Z5668 u36 36),Z1873,Z1873⟩,⟨(R u127 Z2837 127),Z7264,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3864⟩,⟨⟨Z922,(R Z5284 u102 102),Z922,Z922⟩,⟨Z2193,(R Z5803 u102 102),Z2193,Z2193⟩,⟨(R Z3094 u28 28),Z7488,(R Z3094 u28 28),(R Z3094 u28 28)⟩,Z4268⟩,⟨⟨(R u24 Z1193 24),Z5368,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R Z2475 u40 40),(R (R Z6843 u68 68) u108 108),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3265 63),Z7740,(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R Z4514 u36 36)⟩,⟨⟨Z1510,(R (R Z5470 u36 36) u87 87),Z1510,Z1510⟩,⟨Z2665,(R Z7000 u70 70),Z2665,Z2665⟩,Z3578,Z4716⟩⟩,⟨⟨⟨(R u74 (R u65 Z440 65) 74),Z5204,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1944,(R Z5716 u36 36),Z1944,Z1944⟩,⟨(R u113 Z2946 113),Z7292,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4124⟩,⟨⟨(R u24 Z989 24),(R Z5314 u87 87),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2318,Z6497,Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R Z7600 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4302⟩,⟨⟨Z1297,(R Z5386 u102 102),Z1297,Z1297⟩,⟨(R u113 Z2528 113),(R Z6879 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3297 127),Z7763,(R u127 Z3297 127),(R u127 Z3297 127)⟩,Z4552⟩,⟨⟨Z1536,(R Z5508 u87 87),Z1536,Z1536⟩,⟨Z2693,(R (R Z7028 u70 70) u108 108),Z2693,Z2693⟩,Z3635,(R Z5074 u90 90)⟩⟩,⟨⟨⟨(R Z694 u10 10),(R Z5224 u90 90),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z2108,Z5751,Z2108,Z2108⟩,⟨Z2989,Z7356,Z2989,Z2989⟩,Z4172⟩,⟨⟨(R u24 Z1079 24),(R (R Z5331 u90 90) u102 102),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2355,(R Z6751 u68 68),Z2355,Z2355⟩,⟨Z3211,(R Z7626 u108 108),Z3211,Z3211⟩,(R Z4358 u87 87)⟩,⟨⟨(R u92 (R u76 Z1428 76) 92),Z5410,(R u92 (R u76 Z1428 76) 92),(R u92 (R u76 Z1428 76) 92)⟩,⟨(R u49 Z2545 49),(R Z6922 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3403,Z7807,Z3403,Z3403⟩,(R Z4604 u102 102)⟩,⟨⟨(R (R (R Z1656 u80 80) u88 88) u95 95),(R (R Z5548 u36 36) u90 90),(R (R (R Z1656 u80 80) u88 88) u95 95),(R (R (R Z1656 u80 80) u88 88) u95 95)⟩,⟨(R u113 Z2738 113),Z7191,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3719,(R Z5103 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5154 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1765,(R (R Z5608 u36 36) u102 102),Z1765,Z1765⟩,⟨Z2797,Z7248,Z2797,Z2797⟩,Z3823⟩,⟨⟨Z864,(R (R Z5269 u36 36) u103 103),Z864,Z864⟩,⟨Z2150,(R Z5781 u36 36),Z2150,Z2150⟩,⟨(R u127 Z3050 127),Z7440,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4240⟩,⟨⟨(R (R Z1125 u70 70) u88 88),(R Z5353 u36 36),(R (R Z1125 u70 70) u88 88),(R (R Z1125 u70 70) u88 88)⟩,⟨Z2390,(R Z6812 u68 68),Z2390,Z2390⟩,⟨(R u63 Z3235 63),Z7722,(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4452⟩,⟨⟨(R (R Z1496 u77 77) u95 95),(R (R Z5455 u87 87) u102 102),(R (R Z1496 u77 77) u95 95),(R (R Z1496 u77 77) u95 95)⟩,⟨(R u49 Z2610 49),(R Z6986 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3519,Z4672⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5190,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R Z5678 u102 102),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R Z2880 u40 40),Z7270,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3873⟩,⟨⟨(R Z967 u67 67),Z5296,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z5812 u102 102),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3099,Z7584,Z3099,Z3099⟩,Z4272⟩,⟨⟨(R u24 (R Z1205 u8 8) 24),Z5372,(R u24 (R Z1205 u8 8) 24),(R u24 (R Z1205 u8 8) 24)⟩,⟨(R u104 Z2494 104),(R Z6847 u68 68),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3269 63),Z7745,(R u63 Z3269 63),(R u63 Z3269 63)⟩,(R Z4522 u103 103)⟩,⟨⟨Z1514,(R (R Z5477 u87 87) u102 102),Z1514,Z1514⟩,⟨(R Z2673 u36 36),(R Z7007 u70 70),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3593,Z4732⟩⟩,⟨⟨⟨(R u76 (R u74 Z489 74) 76),(R (R Z5208 u87 87) u90 90),(R u76 (R u74 Z489 74) 76),(R u76 (R u74 Z489 74) 76)⟩,⟨(R (R Z2002 u7 7) u40 40),(R Z5722 u102 102),(R (R Z2002 u7 7) u40 40),(R (R Z2002 u7 7) u40 40)⟩,⟨(R u113 Z2955 113),Z7322,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4134 u90 90)⟩,⟨⟨(R u92 Z1011 92),(R (R Z5318 u87 87) u102 102),(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨(R Z2342 u111 111),(R (R Z6715 u68 68) u70 70),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3162 127),Z7606,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4314 u87 87) u90 90)⟩,⟨⟨(R (R Z1311 u10 10) u28 28),(R Z5393 u103 103),(R (R Z1311 u10 10) u28 28),(R (R Z1311 u10 10) u28 28)⟩,⟨(R u113 Z2532 113),(R Z6906 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,Z7767,Z3317,Z3317⟩,(R Z4566 u36 36)⟩,⟨⟨Z1546,(R Z5529 u90 90),Z1546,Z1546⟩,⟨Z2697,(R Z7032 u70 70),Z2697,Z2697⟩,Z3642,(R Z5078 u36 36)⟩⟩,⟨⟨⟨(R u74 Z716 74),(R Z5232 u90 90),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z2116,(R (R Z5758 u36 36) u102 102),Z2116,Z2116⟩,⟨Z3002,Z7360,Z3002,Z3002⟩,Z4184⟩,⟨⟨Z1083,(R Z5335 u90 90),Z1083,Z1083⟩,⟨Z2360,(R Z6760 u68 68),Z2360,Z2360⟩,⟨Z3215,Z7688,Z3215,Z3215⟩,(R Z4378 u90 90)⟩,⟨⟨(R u92 Z1438 92),Z5415,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u49 Z2549 49),(R Z6935 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,Z7813,Z3456,Z3456⟩,(R Z4616 u102 102)⟩,⟨⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5553 u90 90) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),Z7200,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3739,(R Z5112 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5161 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1812 u103 103),Z5650,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2803 u102 102),Z7253,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3847⟩,⟨⟨Z902,(R Z5273 u36 36),Z902,Z902⟩,⟨(R u74 Z2172 74),(R Z5786 u36 36),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u127 Z3061 127),(R Z7448 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4250⟩,⟨⟨(R u24 Z1133 24),Z5360,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R Z2398 u102 102),(R Z6817 u68 68),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3248 127),Z7727,(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4472⟩,⟨⟨Z1501,(R Z5461 u87 87),Z1501,Z1501⟩,⟨(R u113 Z2624 113),(R Z6991 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3546,Z4688⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5196,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1930,(R (R Z5708 u36 36) u102 102),Z1930,Z1930⟩,⟨(R u104 Z2897 104),Z7282,(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3879⟩,⟨⟨Z973,Z5303,Z973,Z973⟩,⟨(R (R Z2241 u75 75) u111 111),(R Z5824 u103 103),(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,⟨(R u92 Z3110 92),Z7591,(R u92 Z3110 92),(R u92 Z3110 92)⟩,(R Z4280 u102 102)⟩,⟨⟨Z1274,(R Z5376 u36 36),Z1274,Z1274⟩,⟨(R u49 Z2514 49),(R Z6870 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3273 63),Z7755,(R u63 Z3273 63),(R u63 Z3273 63)⟩,Z4532⟩,⟨⟨Z1518,(R Z5490 u87 87),Z1518,Z1518⟩,⟨Z2683,(R Z7012 u70 70),Z2683,Z2683⟩,Z3614,(R Z5063 u36 36)⟩⟩,⟨⟨⟨(R (R u74 Z510 74) u90 90),(R (R Z5212 u36 36) u87 87),(R (R u74 Z510 74) u90 90),(R (R u74 Z510 74) u90 90)⟩,⟨(R u104 (R u72 Z2076 72) 104),Z5733,(R u104 (R u72 Z2076 72) 104),(R u104 (R u72 Z2076 72) 104)⟩,⟨Z2965,Z7331,Z2965,Z2965⟩,Z4144⟩,⟨⟨Z1058,(R Z5323 u87 87),Z1058,Z1058⟩,⟨(R (R Z2347 u77 77) u111 111),(R (R Z6723 u68 68) u70 70),(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨(R u127 Z3166 127),Z7610,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4328 u87 87)⟩,⟨⟨(R Z1364 u28 28),Z5399,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2536 113),(R Z6911 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3352,Z7775,Z3352,Z3352⟩,(R Z4576 u36 36)⟩,⟨⟨(R Z1552 u90 90),(R Z5535 u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2706 49),(R Z7036 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3661,Z5085⟩⟩,⟨⟨⟨(R u15 Z731 15),Z5243,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2133,(R (R Z5764 u36 36) u103 103),Z2133,Z2133⟩,⟨Z3012,(R Z7388 u108 108),Z3012,Z3012⟩,(R Z4194 u87 87)⟩,⟨⟨(R u24 Z1089 24),Z5340,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2364,(R Z6768 u68 68),Z2364,Z2364⟩,⟨Z3219,Z7693,Z3219,Z3219⟩,(R (R Z4392 u90 90) u103 103)⟩,⟨⟨Z1447,(R (R (R Z5421 u36 36) u87 87) u90 90),Z1447,Z1447⟩,⟨(R u113 Z2569 113),(R Z6942 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3465,(R Z7835 u108 108),Z3465,Z3465⟩,(R Z4636 u103 103)⟩,⟨⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5558 u90 90) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2767,Z7221,Z2767,Z2767⟩,Z3760,(R Z5129 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5138 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1737,(R Z5584 u90 90),Z1737,Z1737⟩,⟨Z2776,Z7238,Z2776,Z2776⟩,Z3765⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5256,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2138,(R Z5771 u36 36),Z2138,Z2138⟩,⟨(R Z3017 u90 90),Z7396,(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R Z4216 u36 36)⟩,⟨⟨Z1095,Z5346,Z1095,Z1095⟩,⟨Z2377,(R Z6777 u68 68),Z2377,Z2377⟩,⟨Z3224,Z7699,Z3224,Z3224⟩,(R Z4406 u90 90)⟩,⟨⟨Z1471,(R (R Z5430 u87 87) u90 90),Z1471,Z1471⟩,⟨(R u113 Z2574 113),(R Z6962 u70 70),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3493,(R Z7845 u108 108),Z3493,Z3493⟩,Z4652⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5174,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u104 Z1850 104),Z5662,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u63 Z2815 63),Z7259,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3860⟩,⟨⟨(R Z914 u90 90),(R Z5281 u102 102),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2189,(R Z5799 u102 102),Z2189,Z2189⟩,⟨Z3085,(R Z7482 u108 108),Z3085,Z3085⟩,Z4262⟩,⟨⟨(R u24 Z1187 24),(R Z5365 u103 103),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6838 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),Z7735,(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4500⟩,⟨⟨Z1507,(R (R Z5467 u36 36) u87 87),Z1507,Z1507⟩,⟨(R u113 Z2636 113),(R Z6997 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3572,Z4708⟩⟩,⟨⟨⟨Z406,Z5201,Z406,Z406⟩,⟨Z1941,(R Z5713 u36 36),Z1941,Z1941⟩,⟨(R u49 Z2920 49),Z7287,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3886⟩,⟨⟨(R u24 Z982 24),Z5311,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R (R Z2266 u12 12) u36 36),Z5853,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u63 Z3128 63),Z7596,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4296⟩,⟨⟨(R Z1286 u90 90),(R Z5381 u36 36),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2525 113),(R (R Z6876 u68 68) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3294 127),(R Z7760 u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩,Z4542⟩,⟨⟨Z1530,(R Z5503 u87 87),Z1530,Z1530⟩,⟨Z2690,(R Z7025 u70 70),Z2690,Z2690⟩,Z3620,Z5070⟩⟩,⟨⟨⟨Z671,(R Z5220 u87 87),Z671,Z671⟩,⟨Z2104,Z5747,Z2104,Z2104⟩,⟨Z2981,Z7351,Z2981,Z2981⟩,(R Z4160 u103 103)⟩,⟨⟨Z1076,(R Z5328 u90 90),Z1076,Z1076⟩,⟨Z2352,(R (R Z6730 u68 68) u70 70),Z2352,Z2352⟩,⟨Z3202,Z7622,Z3202,Z3202⟩,(R Z4350 u87 87)⟩,⟨⟨(R (R Z1393 u75 75) u95 95),Z5405,(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨(R u49 Z2542 49),(R Z6916 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3372,Z7793,Z3372,Z3372⟩,(R (R Z4592 u102 102) u103 103)⟩,⟨⟨Z1606,(R (R (R Z5542 u36 36) u90 90) u102 102),Z1606,Z1606⟩,⟨(R u113 Z2731 113),Z7184,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3697,(R Z5095 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5147,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1761 u102 102),Z5601,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2790,Z7245,Z2790,Z2790⟩,Z3794⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5265,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2144,(R Z5776 u36 36),Z2144,Z2144⟩,⟨(R u63 Z3037 63),Z7421,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4232⟩,⟨⟨Z1120,Z5350,Z1120,Z1120⟩,⟨Z2384,(R Z6808 u68 68),Z2384,Z2384⟩,⟨Z3229,Z7709,Z3229,Z3229⟩,(R Z4436 u102 102)⟩,⟨⟨Z1491,(R (R Z5445 u87 87) u102 102),Z1491,Z1491⟩,⟨Z2593,(R Z6982 u70 70),Z2593,Z2593⟩,⟨Z3500,Z7850,Z3500,Z3500⟩,Z4664⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5179,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1893,(R Z5670 u36 36),Z1893,Z1893⟩,⟨(R (R Z2855 u87 87) u103 103),Z7266,(R (R Z2855 u87 87) u103 103),(R (R Z2855 u87 87) u103 103)⟩,Z3866⟩,⟨⟨Z940,Z5292,Z940,Z940⟩,⟨Z2197,(R Z5807 u102 102),Z2197,Z2197⟩,⟨(R Z3095 u28 28),Z7578,(R Z3095 u28 28),(R Z3095 u28 28)⟩,Z4269⟩,⟨⟨(R u24 Z1195 24),Z5369,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2477,(R Z6844 u68 68),Z2477,Z2477⟩,⟨(R u63 Z3266 63),Z7742,(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R Z4516 u36 36)⟩,⟨⟨Z1511,(R (R Z5471 u36 36) u87 87),Z1511,Z1511⟩,⟨(R Z2668 u36 36),(R Z7001 u70 70),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3579,Z4720⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),Z5205,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1989,(R Z5718 u102 102),Z1989,Z1989⟩,⟨(R u113 Z2947 113),Z7296,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4126⟩,⟨⟨(R u92 Z998 92),(R Z5315 u87 87),(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z2319,Z6545,Z2319,Z2319⟩,⟨(R u127 Z3152 127),Z7601,(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4304⟩,⟨⟨Z1306,(R Z5387 u102 102),Z1306,Z1306⟩,⟨(R u113 Z2529 113),(R Z6880 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3299 127),Z7764,(R u127 Z3299 127),(R u127 Z3299 127)⟩,(R (R Z4556 u36 36) u102 102)⟩,⟨⟨Z1540,(R Z5510 u90 90),Z1540,Z1540⟩,⟨Z2694,(R (R Z7029 u70 70) u108 108),Z2694,Z2694⟩,Z3637,Z5075⟩⟩,⟨⟨⟨Z695,(R (R Z5225 u36 36) u90 90),Z695,Z695⟩,⟨Z2110,(R (R Z5754 u36 36) u102 102),Z2110,Z2110⟩,⟨Z2991,(R Z7357 u108 108),Z2991,Z2991⟩,Z4176⟩,⟨⟨(R u24 Z1080 24),(R (R Z5332 u90 90) u103 103),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2357,(R Z6753 u68 68),Z2357,Z2357⟩,⟨Z3212,Z7627,Z3212,Z3212⟩,(R Z4362 u87 87)⟩,⟨⟨(R u92 Z1429 92),Z5412,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u49 Z2546 49),(R Z6930 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3451,(R Z7808 u108 108),Z3451,Z3451⟩,(R Z4608 u102 102)⟩,⟨⟨Z1659,(R (R Z5549 u36 36) u90 90),Z1659,Z1659⟩,⟨(R u113 Z2739 113),Z7192,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3729,(R Z5104 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5156 u36 36),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1783,(R Z5613 u36 36),Z1783,Z1783⟩,⟨(R Z2800 u102 102),Z7249,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3829⟩,⟨⟨Z875,(R Z5270 u36 36),Z875,Z875⟩,⟨Z2153,(R Z5783 u36 36),Z2153,Z2153⟩,⟨(R u127 Z3051 127),Z7442,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4242⟩,⟨⟨(R (R Z1126 u70 70) u88 88),(R Z5354 u102 102),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2393,(R (R Z6813 u68 68) u108 108),Z2393,Z2393⟩,⟨(R u63 Z3237 63),(R Z7723 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4456⟩,⟨⟨(R (R Z1497 u77 77) u95 95),(R Z5457 u87 87),(R (R Z1497 u77 77) u95 95),(R (R Z1497 u77 77) u95 95)⟩,⟨(R u113 Z2621 113),(R (R Z6987 u70 70) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3524,Z4676⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z5193 u87 87),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u103 103),(R Z5679 u102 102),(R (R (R Z1920 u69 69) u102 102) u103 103),(R (R (R Z1920 u69 69) u102 102) u103 103)⟩,⟨Z2886,Z7271,Z2886,Z2886⟩,Z3874⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5297,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R (R Z2237 u75 75) u108 108) u111 111),(R Z5814 u102 102),(R (R (R Z2237 u75 75) u108 108) u111 111),(R (R (R Z2237 u75 75) u108 108) u111 111)⟩,⟨(R u92 Z3101 92),Z7585,(R u92 Z3101 92),(R u92 Z3101 92)⟩,(R Z4274 u36 36)⟩,⟨⟨Z1235,(R (R Z5373 u36 36) u102 102),Z1235,Z1235⟩,⟨(R (R (R Z2503 u80 80) u108 108) u111 111),(R (R Z6858 u68 68) u108 108),(R (R (R Z2503 u80 80) u108 108) u111 111),(R (R (R Z2503 u80 80) u108 108) u111 111)⟩,⟨(R u63 Z3270 63),Z7746,(R u63 Z3270 63),(R u63 Z3270 63)⟩,(R Z4524 u103 103)⟩,⟨⟨Z1515,(R (R Z5478 u87 87) u102 102),Z1515,Z1515⟩,⟨Z2678,(R Z7008 u70 70),Z2678,Z2678⟩,Z3595,Z5057⟩⟩,⟨⟨⟨(R u76 (R u74 Z496 74) 76),(R Z5209 u87 87),(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,⟨(R u104 Z2073 104),(R Z5723 u102 102),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2956 113),Z7323,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4136 u90 90)⟩,⟨⟨(R (R Z1019 u68 68) u88 88),(R (R Z5319 u87 87) u103 103),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨(R (R Z2343 u77 77) u111 111),(R (R Z6716 u68 68) u70 70),(R (R Z2343 u77 77) u111 111),(R (R Z2343 u77 77) u111 111)⟩,⟨(R u127 Z3163 127),(R Z7607 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4318 u87 87)⟩,⟨⟨(R (R Z1314 u10 10) u28 28),(R Z5394 u103 103),(R (R Z1314 u10 10) u28 28),(R (R Z1314 u10 10) u28 28)⟩,⟨(R u113 Z2533 113),(R Z6907 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,Z7768,Z3318,Z3318⟩,(R Z4568 u36 36)⟩,⟨⟨(R Z1547 u90 90),(R Z5531 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2698,(R Z7033 u70 70),Z2698,Z2698⟩,Z3644,(R Z5079 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z721 u70 70) u77 77) u80 80),(R Z5233 u90 90),(R (R (R Z721 u70 70) u77 77) u80 80),(R (R (R Z721 u70 70) u77 77) u80 80)⟩,⟨Z2121,(R (R Z5759 u36 36) u102 102),Z2121,Z2121⟩,⟨Z3003,Z7361,Z3003,Z3003⟩,Z4188⟩,⟨⟨Z1086,(R Z5336 u90 90),Z1086,Z1086⟩,⟨Z2361,(R Z6761 u68 68),Z2361,Z2361⟩,⟨Z3216,Z7689,Z3216,Z3216⟩,(R Z4380 u90 90)⟩,⟨⟨(R u92 (R u76 Z1439 76) 92),Z5416,(R u92 (R u76 Z1439 76) 92),(R u92 (R u76 Z1439 76) 92)⟩,⟨(R u49 Z2550 49),(R Z6936 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,Z7815,Z3458,Z3458⟩,(R Z4620 u102 102)⟩,⟨⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5554 u90 90) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2753,Z7217,Z2753,Z2753⟩,Z3756,(R Z5114 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5163 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5653 u36 36),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R Z2804 u102 102),Z7254,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3848⟩,⟨⟨Z903,(R Z5274 u36 36),Z903,Z903⟩,⟨(R u74 Z2180 74),(R Z5787 u36 36),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u127 Z3062 127),Z7449,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4252⟩,⟨⟨(R Z1155 u7 7),Z5361,(R Z1155 u7 7),(R Z1155 u7 7)⟩,⟨(R Z2399 u102 102),(R (R Z6834 u68 68) u108 108),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3249 127),Z7729,(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4476 u36 36)⟩,⟨⟨Z1502,(R Z5462 u87 87),Z1502,Z1502⟩,⟨(R u113 Z2632 113),(R Z6992 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3547,Z4692⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5197,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1931,(R (R Z5709 u36 36) u103 103),Z1931,Z1931⟩,⟨(R u104 Z2899 104),(R Z7283 u108 108),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3880⟩,⟨⟨Z974,Z5307,Z974,Z974⟩,⟨Z2243,Z5839,Z2243,Z2243⟩,⟨(R u92 Z3115 92),(R Z7592 u108 108),(R u92 Z3115 92),(R u92 Z3115 92)⟩,(R Z4282 u103 103)⟩,⟨⟨Z1280,(R Z5377 u36 36),Z1280,Z1280⟩,⟨(R u49 Z2515 49),(R Z6872 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3274 63),Z7756,(R u63 Z3274 63),(R u63 Z3274 63)⟩,Z4534⟩,⟨⟨Z1519,(R Z5491 u87 87),Z1519,Z1519⟩,⟨Z2684,(R Z7013 u70 70),Z2684,Z2684⟩,Z3615,(R Z5064 u102 102)⟩⟩,⟨⟨⟨(R u15 Z531 15),(R (R Z5213 u87 87) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u104 (R (R Z2077 u102 102) u103 103) 104),Z5734,(R u104 (R (R Z2077 u102 102) u103 103) 104),(R u104 (R (R Z2077 u102 102) u103 103) 104)⟩,⟨Z2969,Z7345,Z2969,Z2969⟩,Z4146⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z5324 u87 87),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2348,(R (R (R Z6726 u68 68) u70 70) u108 108),Z2348,Z2348⟩,⟨Z3177,Z7611,Z3177,Z3177⟩,(R (R Z4332 u36 36) u87 87)⟩,⟨⟨(R Z1366 u28 28),Z5400,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2537 113),(R (R Z6912 u70 70) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3353,Z7786,Z3353,Z3353⟩,(R Z4580 u36 36)⟩,⟨⟨(R u63 (R u15 Z1563 15) 63),(R Z5536 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2707 49),Z7175,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3680,Z5087⟩⟩,⟨⟨⟨(R u15 (R Z741 u7 7) 15),Z5245,(R u15 (R Z741 u7 7) 15),(R u15 (R Z741 u7 7) 15)⟩,⟨Z2134,(R (R Z5766 u36 36) u103 103),Z2134,Z2134⟩,⟨(R Z3013 u90 90),(R Z7390 u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4204⟩,⟨⟨(R u24 Z1090 24),Z5341,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2366,(R Z6769 u68 68),Z2366,Z2366⟩,⟨Z3220,Z7694,Z3220,Z3220⟩,(R Z4396 u90 90)⟩,⟨⟨Z1454,(R (R (R Z5422 u87 87) u90 90) u102 102),Z1454,Z1454⟩,⟨(R u113 Z2570 113),(R Z6943 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3467,(R Z7836 u108 108),Z3467,Z3467⟩,(R Z4640 u103 103)⟩,⟨⟨(R u113 (R u65 Z1705 65) 113),(R Z5566 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2768,(R Z7222 u108 108),Z2768,Z2768⟩,Z3761,Z5134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5139 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1752,(R Z5585 u90 90),Z1752,Z1752⟩,⟨Z2778,Z7240,Z2778,Z2778⟩,Z3767⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5258 u36 36),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2139,(R Z5772 u36 36),Z2139,Z2139⟩,⟨Z3018,Z7397,Z3018,Z3018⟩,(R Z4218 u102 102)⟩,⟨⟨Z1107,Z5347,Z1107,Z1107⟩,⟨Z2378,(R Z6783 u68 68),Z2378,Z2378⟩,⟨Z3225,Z7704,Z3225,Z3225⟩,(R Z4408 u90 90)⟩,⟨⟨Z1478,(R (R Z5433 u36 36) u87 87),Z1478,Z1478⟩,⟨(R u113 Z2575 113),(R Z6965 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3495,(R Z7846 u108 108),Z3495,Z3495⟩,Z4656⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z5175,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u104 Z1856 104),(R (R Z5663 u36 36) u102 102),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z2826 63),(R Z7260 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3861⟩,⟨⟨(R Z915 u90 90),(R Z5282 u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2191,(R Z5800 u102 102),Z2191,Z2191⟩,⟨Z3092,Z7486,Z3092,Z3092⟩,Z4264⟩,⟨⟨(R u24 Z1189 24),Z5366,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6840 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),(R Z7736 u108 108),(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,Z4502⟩,⟨⟨Z1508,(R (R Z5468 u36 36) u87 87),Z1508,Z1508⟩,⟨Z2647,(R Z6998 u70 70),Z2647,Z2647⟩,Z3574,Z4710⟩⟩,⟨⟨⟨(R u1 Z424 1),Z5202,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1942,(R Z5714 u36 36),Z1942,Z1942⟩,⟨(R u113 Z2940 113),Z7289,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z3934 u36 36)⟩,⟨⟨(R u24 Z983 24),Z5312,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2295,Z5860,Z2295,Z2295⟩,⟨(R u63 Z3140 63),Z7597,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4298⟩,⟨⟨Z1293,(R Z5383 u102 102),Z1293,Z1293⟩,⟨(R u113 Z2526 113),(R (R Z6877 u68 68) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3295 127),(R Z7761 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩,Z4544⟩,⟨⟨Z1534,(R Z5504 u87 87),Z1534,Z1534⟩,⟨Z2691,(R Z7026 u70 70),Z2691,Z2691⟩,Z3632,Z5072⟩⟩,⟨⟨⟨Z679,(R Z5221 u87 87),Z679,Z679⟩,⟨Z2105,Z5748,Z2105,Z2105⟩,⟨Z2984,Z7352,Z2984,Z2984⟩,Z4164⟩,⟨⟨(R u24 Z1077 24),(R Z5329 u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2353,(R Z6748 u68 68),Z2353,Z2353⟩,⟨Z3203,(R Z7623 u108 108),Z3203,Z3203⟩,(R Z4354 u87 87)⟩,⟨⟨(R u92 Z1425 92),Z5406,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u49 Z2543 49),(R Z6919 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3375,(R Z7803 u108 108),Z3375,Z3375⟩,(R Z4596 u102 102)⟩,⟨⟨(R Z1629 u28 28),(R (R Z5544 u36 36) u90 90),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2732 113),Z7185,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3699,(R Z5099 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5148 u36 36) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1762,Z5602,Z1762,Z1762⟩,⟨Z2792,Z7246,Z2792,Z2792⟩,Z3799⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5267,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2147,(R Z5777 u36 36),Z2147,Z2147⟩,⟨(R u127 Z3045 127),Z7436,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4234⟩,⟨⟨(R (R Z1123 u70 70) u88 88),Z5351,(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨Z2386,(R Z6809 u68 68),Z2386,Z2386⟩,⟨(R u63 Z3232 63),Z7710,(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4444⟩,⟨⟨(R (R Z1494 u77 77) u95 95),(R Z5447 u87 87),(R (R Z1494 u77 77) u95 95),(R (R Z1494 u77 77) u95 95)⟩,⟨(R u49 Z2597 49),(R Z6983 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3501,Z7852,Z3501,Z3501⟩,Z4666⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5183,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1896,(R Z5673 u102 102),Z1896,Z1896⟩,⟨Z2859,(R Z7267 u108 108),Z2859,Z2859⟩,Z3868⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z5294,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨Z2198,(R Z5810 u102 102),Z2198,Z2198⟩,⟨(R Z3096 u28 28),Z7580,(R Z3096 u28 28),(R Z3096 u28 28)⟩,Z4270⟩,⟨⟨(R u24 Z1197 24),Z5370,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R Z2478 u40 40),(R Z6845 u68 68),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3267 63),(R Z7743 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩,(R Z4518 u102 102)⟩,⟨⟨Z1512,(R (R Z5472 u36 36) u87 87),Z1512,Z1512⟩,⟨(R Z2670 u36 36),(R (R Z7004 u70 70) u108 108),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3589,Z4724⟩⟩,⟨⟨⟨(R u65 Z452 65),Z5206,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1998 u40 40),(R Z5719 u102 102),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2952 113),Z7305,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4128⟩,⟨⟨Z1000,(R Z5316 u87 87),Z1000,Z1000⟩,⟨Z2326,Z6669,Z2326,Z2326⟩,⟨(R u127 Z3153 127),Z7602,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4306⟩,⟨⟨(R (R Z1309 u10 10) u28 28),(R Z5388 u102 102),(R (R Z1309 u10 10) u28 28),(R (R Z1309 u10 10) u28 28)⟩,⟨(R u113 Z2530 113),(R Z6883 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3300 127),Z7765,(R u127 Z3300 127),(R u127 Z3300 127)⟩,(R (R Z4560 u36 36) u103 103)⟩,⟨⟨Z1541,(R Z5521 u90 90),Z1541,Z1541⟩,⟨Z2695,(R (R Z7030 u70 70) u108 108),Z2695,Z2695⟩,Z3639,Z5076⟩⟩,⟨⟨⟨(R Z696 u10 10),(R (R Z5226 u90 90) u102 102),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z2112,(R (R Z5756 u36 36) u102 102),Z2112,Z2112⟩,⟨Z2992,Z7358,Z2992,Z2992⟩,Z4178⟩,⟨⟨Z1081,(R Z5333 u90 90),Z1081,Z1081⟩,⟨Z2358,(R Z6754 u68 68),Z2358,Z2358⟩,⟨Z3213,Z7629,Z3213,Z3213⟩,(R Z4364 u87 87)⟩,⟨⟨(R u92 (R u76 Z1430 76) 92),Z5413,(R u92 (R u76 Z1430 76) 92),(R u92 (R u76 Z1430 76) 92)⟩,⟨(R u49 Z2547 49),(R Z6931 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,(R Z7810 u108 108),Z3452,Z3452⟩,(R Z4610 u102 102)⟩,⟨⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5550 u36 36) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),(R Z7197 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3733,(R (R Z5105 u36 36) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5158 u102 102),Z35,Z35⟩,⟨(R Z1789 u36 36),(R Z5622 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2801,Z7251,Z2801,Z2801⟩,Z3830⟩,⟨⟨Z887,(R Z5271 u36 36),Z887,Z887⟩,⟨(R u74 Z2169 74),(R Z5784 u36 36),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u127 Z3056 127),Z7443,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4244⟩,⟨⟨(R (R Z1128 u70 70) u88 88),Z5356,(R (R Z1128 u70 70) u88 88),(R (R Z1128 u70 70) u88 88)⟩,⟨(R Z2395 u102 102),(R Z6814 u68 68),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3238 63),(R Z7724 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4464⟩,⟨⟨(R (R Z1499 u77 77) u95 95),(R Z5458 u87 87),(R (R Z1499 u77 77) u95 95),(R (R Z1499 u77 77) u95 95)⟩,⟨(R u113 Z2622 113),(R Z6989 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3525,Z4680⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),(R Z5194 u90 90),(R (R (R Z166 u8 8) u12 12) u36 36),(R (R (R Z166 u8 8) u12 12) u36 36)⟩,⟨(R (R Z1922 u69 69) u102 102),Z5694,(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,⟨(R u104 Z2888 104),(R Z7278 u108 108),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3875⟩,⟨⟨Z970,Z5299,Z970,Z970⟩,⟨(R (R (R Z2238 u75 75) u108 108) u111 111),(R Z5815 u102 102),(R (R (R Z2238 u75 75) u108 108) u111 111),(R (R (R Z2238 u75 75) u108 108) u111 111)⟩,⟨(R u92 Z3106 92),Z7588,(R u92 Z3106 92),(R u92 Z3106 92)⟩,(R Z4276 u36 36)⟩,⟨⟨Z1236,(R (R Z5374 u36 36) u103 103),Z1236,Z1236⟩,⟨(R u49 Z2510 49),(R Z6859 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3271 63),Z7747,(R u63 Z3271 63),(R u63 Z3271 63)⟩,Z4526⟩,⟨⟨Z1516,(R (R Z5479 u87 87) u102 102),Z1516,Z1516⟩,⟨Z2680,(R Z7010 u70 70),Z2680,Z2680⟩,Z3596,(R Z5058 u87 87)⟩⟩,⟨⟨⟨(R u76 (R u74 Z498 74) 76),(R Z5210 u87 87),(R u76 (R u74 Z498 74) 76),(R u76 (R u74 Z498 74) 76)⟩,⟨(R u104 (R u72 Z2074 72) 104),(R Z5725 u103 103),(R u104 (R u72 Z2074 72) 104),(R u104 (R u72 Z2074 72) 104)⟩,⟨(R u113 Z2958 113),Z7324,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4140⟩,⟨⟨Z1025,(R Z5320 u87 87),Z1025,Z1025⟩,⟨(R (R Z2344 u77 77) u111 111),(R (R Z6720 u68 68) u70 70),(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨(R u127 Z3164 127),Z7608,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4322 u87 87)⟩,⟨⟨Z1355,(R Z5395 u103 103),Z1355,Z1355⟩,⟨(R u113 Z2534 113),(R Z6908 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,(R Z7771 u108 108),Z3320,Z3320⟩,(R Z4572 u36 36)⟩,⟨⟨(R Z1549 u90 90),(R (R Z5532 u36 36) u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2699,(R Z7034 u70 70),Z2699,Z2699⟩,Z3647,Z5081⟩⟩,⟨⟨⟨(R u15 Z726 15),(R Z5234 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2122,(R (R Z5760 u36 36) u102 102),Z2122,Z2122⟩,⟨Z3005,Z7384,Z3005,Z3005⟩,Z4190⟩,⟨⟨(R u24 Z1087 24),(R Z5337 u90 90),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2362,(R Z6762 u68 68),Z2362,Z2362⟩,⟨Z3217,Z7691,Z3217,Z3217⟩,(R (R Z4384 u36 36) u90 90)⟩,⟨⟨(R u92 (R u76 Z1440 76) 92),Z5417,(R u92 (R u76 Z1440 76) 92),(R u92 (R u76 Z1440 76) 92)⟩,⟨(R u49 Z2551 49),(R Z6937 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,Z7817,Z3460,Z3460⟩,(R Z4624 u103 103)⟩,⟨⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5555 u90 90) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2755,Z7218,Z2755,Z2755⟩,Z3758,Z5127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z5164 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5654 u102 102),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R Z2805 u102 102),Z7255,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3854⟩,⟨⟨(R Z911 u90 90),(R Z5275 u36 36),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u74 Z2181 74),(R Z5788 u36 36),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R u127 Z3063 127),Z7451,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4254 u87 87)⟩,⟨⟨(R u24 Z1183 24),Z5362,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R Z2400 u102 102),(R Z6835 u68 68),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3250 127),Z7730,(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4480 u102 102)⟩,⟨⟨Z1503,(R Z5463 u87 87),Z1503,Z1503⟩,⟨(R u113 Z2633 113),(R Z6993 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3563,Z4696⟩⟩,⟨⟨⟨Z267,(R Z5198 u36 36),Z267,Z267⟩,⟨Z1932,(R Z5710 u36 36),Z1932,Z1932⟩,⟨(R u104 Z2902 104),(R Z7284 u108 108),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3881⟩,⟨⟨(R u24 Z976 24),Z5308,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2245,Z5843,Z2245,Z2245⟩,⟨(R Z3118 u108 108),Z7593,(R Z3118 u108 108),(R Z3118 u108 108)⟩,Z4288⟩,⟨⟨(R Z1282 u90 90),(R Z5378 u36 36),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2518 49),(R Z6873 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3291 127),Z7757,(R u127 Z3291 127),(R u127 Z3291 127)⟩,Z4536⟩,⟨⟨Z1520,(R Z5492 u87 87),Z1520,Z1520⟩,⟨Z2685,(R Z7014 u70 70),Z2685,Z2685⟩,Z3616,Z5066⟩⟩,⟨⟨⟨(R u15 Z621 15),(R Z5215 u87 87),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2083,Z5735,Z2083,Z2083⟩,⟨Z2977,(R Z7348 u108 108),Z2977,Z2977⟩,Z4148⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z5325 u87 87),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2349,(R (R Z6727 u68 68) u70 70),Z2349,Z2349⟩,⟨Z3184,(R Z7618 u108 108),Z3184,Z3184⟩,(R (R Z4334 u87 87) u102 102)⟩,⟨⟨(R u92 Z1369 92),Z5401,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u113 Z2538 113),(R Z6913 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3355,(R Z7787 u108 108),Z3355,Z3355⟩,(R Z4582 u36 36)⟩,⟨⟨(R u63 (R u15 Z1569 15) 63),(R Z5539 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2712 49),Z7177,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3682,(R Z5090 u87 87)⟩⟩,⟨⟨⟨(R u15 Z761 15),(R Z5248 u36 36),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2135,(R Z5768 u36 36),Z2135,Z2135⟩,⟨(R Z3014 u90 90),(R Z7391 u108 108),(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z4206⟩,⟨⟨(R u24 Z1091 24),(R Z5342 u36 36),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2367,(R (R Z6774 u68 68) u108 108),Z2367,Z2367⟩,⟨Z3221,Z7695,Z3221,Z3221⟩,(R Z4400 u90 90)⟩,⟨⟨Z1465,(R (R Z5424 u87 87) u90 90),Z1465,Z1465⟩,⟨(R u113 Z2571 113),(R Z6944 u70 70),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3488,Z7839,Z3488,Z3488⟩,(R Z4644 u103 103)⟩,⟨⟨(R Z1734 u36 36),(R Z5568 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2769,Z7223,Z2769,Z2769⟩,Z3762,Z5135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5141,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1759 u102 102),(R Z5598 u36 36),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2783,(R Z7243 u108 108),Z2783,Z2783⟩,Z3771⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5259 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2141,(R Z5773 u36 36),Z2141,Z2141⟩,⟨(R u63 Z3024 63),Z7412,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4224 u103 103)⟩,⟨⟨Z1109,Z5348,Z1109,Z1109⟩,⟨Z2380,(R (R Z6788 u68 68) u108 108),Z2380,Z2380⟩,⟨Z3227,Z7706,Z3227,Z3227⟩,(R Z4420 u90 90)⟩,⟨⟨Z1480,(R (R Z5434 u87 87) u102 102),Z1480,Z1480⟩,⟨(R u113 Z2576 113),(R Z6967 u70 70),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3496,(R Z7847 u108 108),Z3496,Z3496⟩,Z4658⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5176,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5665 u36 36),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u127 Z2834 127),Z7261,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3863⟩,⟨⟨Z917,(R Z5283 u102 102),Z917,Z917⟩,⟨Z2192,(R Z5801 u102 102),Z2192,Z2192⟩,⟨(R Z3093 u28 28),Z7487,(R Z3093 u28 28),(R Z3093 u28 28)⟩,Z4266⟩,⟨⟨(R u24 Z1191 24),Z5367,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2454,(R Z6842 u68 68),Z2454,Z2454⟩,⟨Z3264,Z7739,Z3264,Z3264⟩,Z4508⟩,⟨⟨Z1509,(R (R Z5469 u36 36) u87 87),Z1509,Z1509⟩,⟨Z2652,(R Z6999 u70 70),Z2652,Z2652⟩,Z3575,Z4712⟩⟩,⟨⟨⟨(R Z429 u10 10),Z5203,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1943,(R Z5715 u36 36),Z1943,Z1943⟩,⟨(R u113 Z2943 113),Z7290,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4122⟩,⟨⟨Z986,(R (R Z5313 u87 87) u90 90),Z986,Z986⟩,⟨Z2317,Z5869,Z2317,Z2317⟩,⟨Z3149,Z7599,Z3149,Z3149⟩,Z4300⟩,⟨⟨Z1295,(R Z5385 u102 102),Z1295,Z1295⟩,⟨(R u113 Z2527 113),(R Z6878 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3296 127),(R Z7762 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩,Z4550⟩,⟨⟨Z1535,(R Z5506 u87 87),Z1535,Z1535⟩,⟨Z2692,(R (R Z7027 u70 70) u108 108),Z2692,Z2692⟩,Z3633,(R Z5073 u87 87)⟩⟩,⟨⟨⟨Z685,(R Z5223 u90 90),Z685,Z685⟩,⟨Z2107,Z5750,Z2107,Z2107⟩,⟨Z2986,Z7354,Z2986,Z2986⟩,Z4168⟩,⟨⟨(R u24 Z1078 24),(R (R Z5330 u36 36) u90 90),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2354,(R Z6749 u68 68),Z2354,Z2354⟩,⟨Z3208,(R Z7624 u108 108),Z3208,Z3208⟩,(R Z4356 u87 87)⟩,⟨⟨(R u92 (R u76 Z1426 76) 92),Z5409,(R u92 (R u76 Z1426 76) 92),(R u92 (R u76 Z1426 76) 92)⟩,⟨(R u49 Z2544 49),(R Z6921 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3380,Z7806,Z3380,Z3380⟩,(R Z4600 u102 102)⟩,⟨⟨(R u92 Z1645 92),(R (R Z5547 u36 36) u90 90),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2733 113),Z7187,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3718,(R Z5100 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5153 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1763 u102 102),Z5604,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2794,Z7247,Z2794,Z2794⟩,Z3813⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5268 u36 36) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2148,(R Z5779 u36 36),Z2148,Z2148⟩,⟨(R u127 Z3049 127),(R Z7439 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4238⟩,⟨⟨(R Z1124 u88 88),Z5352,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2387,(R Z6810 u68 68),Z2387,Z2387⟩,⟨(R u63 Z3233 63),Z7711,(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4448⟩,⟨⟨(R Z1495 u95 95),(R (R Z5454 u36 36) u87 87),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2598 49),(R Z6984 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3505,Z4668⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z5186,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1897,(R Z5677 u102 102),Z1897,Z1897⟩,⟨(R u24 Z2872 24),Z7268,(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3870⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z5295,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z2212,(R Z5811 u102 102),Z2212,Z2212⟩,⟨(R Z3097 u28 28),(R Z7583 u108 108),(R Z3097 u28 28),(R Z3097 u28 28)⟩,Z4271⟩,⟨⟨(R u24 Z1200 24),Z5371,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R Z2479 u40 40),(R Z6846 u68 68),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3268 63),Z7744,(R u63 Z3268 63),(R u63 Z3268 63)⟩,(R Z4520 u102 102)⟩,⟨⟨Z1513,(R (R Z5474 u87 87) u102 102),Z1513,Z1513⟩,⟨(R Z2671 u36 36),(R Z7005 u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3591,Z4728⟩⟩,⟨⟨⟨(R u76 (R u74 Z486 74) 76),Z5207,(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨(R (R Z2001 u7 7) u40 40),(R Z5721 u102 102),(R (R Z2001 u7 7) u40 40),(R (R Z2001 u7 7) u40 40)⟩,⟨(R u113 Z2953 113),Z7321,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4130 u87 87)⟩,⟨⟨(R u92 Z1005 92),(R (R Z5317 u36 36) u87 87),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2329,(R (R Z6714 u68 68) u70 70),Z2329,Z2329⟩,⟨(R u127 Z3154 127),Z7604,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4310⟩,⟨⟨(R Z1310 u28 28),(R Z5389 u102 102),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R u113 Z2531 113),(R Z6902 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3316,Z7766,Z3316,Z3316⟩,(R Z4564 u36 36)⟩,⟨⟨Z1542,(R Z5528 u90 90),Z1542,Z1542⟩,⟨Z2696,(R Z7031 u70 70),Z2696,Z2696⟩,Z3641,Z5077⟩⟩,⟨⟨⟨(R Z697 u10 10),(R Z5231 u90 90),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z2113,(R (R Z5757 u36 36) u102 102),Z2113,Z2113⟩,⟨Z2994,Z7359,Z2994,Z2994⟩,Z4180⟩,⟨⟨Z1082,(R Z5334 u90 90),Z1082,Z1082⟩,⟨Z2359,(R (R Z6759 u68 68) u108 108),Z2359,Z2359⟩,⟨Z3214,Z7631,Z3214,Z3214⟩,(R Z4366 u87 87)⟩,⟨⟨(R u92 (R u76 Z1437 76) 92),Z5414,(R u92 (R u76 Z1437 76) 92),(R u92 (R u76 Z1437 76) 92)⟩,⟨(R u49 Z2548 49),(R Z6933 u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3454,(R Z7811 u108 108),Z3454,Z3454⟩,(R Z4612 u102 102)⟩,⟨⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5552 u90 90) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),Z7199,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3735,(R Z5111 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5160 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1799,Z5639,Z1799,Z1799⟩,⟨(R Z2802 u102 102),(R Z7252 u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3842⟩,⟨⟨Z889,(R Z5272 u36 36),Z889,Z889⟩,⟨(R u74 Z2171 74),(R Z5785 u36 36),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u127 Z3057 127),Z7447,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4248⟩,⟨⟨(R u24 Z1130 24),Z5359,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2396 u102 102),(R Z6815 u68 68),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3247 63),(R Z7726 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4470⟩,⟨⟨Z1500,(R Z5460 u87 87),Z1500,Z1500⟩,⟨(R u113 Z2623 113),(R Z6990 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3536,Z4684⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),Z5195,(R (R (R Z167 u8 8) u12 12) u36 36),(R (R (R Z167 u8 8) u12 12) u36 36)⟩,⟨Z1929,Z5700,Z1929,Z1929⟩,⟨(R u104 Z2891 104),Z7279,(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3878⟩,⟨⟨(R u24 Z971 24),Z5301,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R (R (R Z2240 u75 75) u108 108) u111 111),(R Z5816 u102 102),(R (R (R Z2240 u75 75) u108 108) u111 111),(R (R (R Z2240 u75 75) u108 108) u111 111)⟩,⟨Z3108,Z7589,Z3108,Z3108⟩,(R Z4278 u102 102)⟩,⟨⟨Z1273,(R Z5375 u36 36),Z1273,Z1273⟩,⟨(R u49 Z2511 49),(R Z6861 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3272 63),(R Z7754 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩,Z4528⟩,⟨⟨Z1517,(R (R Z5480 u87 87) u102 102),Z1517,Z1517⟩,⟨Z2681,(R (R Z7011 u70 70) u108 108),Z2681,Z2681⟩,Z3613,(R Z5059 u90 90)⟩⟩,⟨⟨⟨(R u76 (R u74 Z500 74) 76),(R Z5211 u87 87),(R u76 (R u74 Z500 74) 76),(R u76 (R u74 Z500 74) 76)⟩,⟨(R u104 (R u72 Z2075 72) 104),Z5732,(R u104 (R u72 Z2075 72) 104),(R u104 (R u72 Z2075 72) 104)⟩,⟨Z2961,Z7330,Z2961,Z2961⟩,Z4142⟩,⟨⟨Z1046,(R Z5321 u87 87),Z1046,Z1046⟩,⟨(R (R Z2345 u77 77) u111 111),(R (R Z6721 u68 68) u70 70),(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,⟨(R u127 Z3165 127),Z7609,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4326 u87 87)⟩,⟨⟨(R Z1363 u28 28),Z5397,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u113 Z2535 113),(R Z6909 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3351,Z7774,Z3351,Z3351⟩,(R Z4574 u36 36)⟩,⟨⟨(R Z1551 u90 90),(R (R Z5533 u90 90) u102 102),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2700,(R Z7035 u70 70),Z2700,Z2700⟩,Z3651,Z5084⟩⟩,⟨⟨⟨(R u15 Z727 15),(R Z5237 u36 36),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2131,(R (R Z5761 u36 36) u103 103),Z2131,Z2131⟩,⟨Z3008,Z7387,Z3008,Z3008⟩,Z4192⟩,⟨⟨(R u24 Z1088 24),(R Z5339 u90 90),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2363,(R Z6766 u68 68),Z2363,Z2363⟩,⟨Z3218,(R Z7692 u108 108),Z3218,Z3218⟩,(R (R Z4388 u90 90) u102 102)⟩,⟨⟨(R u92 (R Z1442 u90 90) 92),(R (R Z5420 u87 87) u90 90),(R u92 (R Z1442 u90 90) 92),(R u92 (R Z1442 u90 90) 92)⟩,⟨(R u113 Z2568 113),(R Z6940 u70 70),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3462,(R Z7833 u108 108),Z3462,Z3462⟩,(R Z4628 u103 103)⟩,⟨⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5556 u90 90) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2765,Z7219,Z2765,Z2765⟩,Z3759,(R Z5128 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5172,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5656,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2806,Z7256,Z2806,Z2806⟩,Z3858⟩,⟨⟨(R Z912 u90 90),(R Z5276 u36 36),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u74 Z2182 74),(R Z5797 u102 102),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3068,Z7452,Z3068,Z3068⟩,(R Z4258 u90 90)⟩,⟨⟨(R u24 Z1184 24),(R Z5363 u36 36),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6836 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),Z7732,(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4488⟩,⟨⟨Z1504,(R (R (R Z5464 u36 36) u87 87) u102 102),Z1504,Z1504⟩,⟨(R u113 Z2634 113),(R Z6995 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3564,Z4700⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z5199 u102 102),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1933,(R Z5711 u36 36),Z1933,Z1933⟩,⟨(R Z2907 u88 88),(R Z7285 u108 108),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3882⟩,⟨⟨(R u24 Z977 24),Z5309,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2248,Z5847,Z2248,Z2248⟩,⟨Z3124,Z7594,Z3124,Z3124⟩,Z4292⟩,⟨⟨(R Z1283 u90 90),(R Z5379 u36 36),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 Z2520 49),(R (R Z6874 u68 68) u108 108),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3292 127),Z7758,(R u127 Z3292 127),(R u127 Z3292 127)⟩,Z4538⟩,⟨⟨Z1528,(R Z5496 u87 87),Z1528,Z1528⟩,⟨Z2686,(R Z7015 u70 70),Z2686,Z2686⟩,Z3618,Z5068⟩⟩,⟨⟨⟨(R u15 Z622 15),(R Z5218 u87 87),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2084,Z5739,Z2084,Z2084⟩,⟨Z2978,Z7349,Z2978,Z2978⟩,(R Z4152 u36 36)⟩,⟨⟨(R Z1074 u69 69),(R Z5326 u87 87),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2350,(R (R Z6728 u68 68) u70 70),Z2350,Z2350⟩,⟨Z3200,Z7619,Z3200,Z3200⟩,(R Z4342 u87 87)⟩,⟨⟨(R u92 Z1371 92),Z5402,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u113 Z2540 113),(R Z6914 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3357,(R Z7789 u108 108),Z3357,Z3357⟩,(R Z4584 u36 36)⟩,⟨⟨(R u63 (R u15 Z1572 15) 63),(R Z5540 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2717 49),Z7178,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3686,(R Z5091 u87 87)⟩⟩,⟨⟨⟨(R u15 Z762 15),(R Z5249 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2136,(R Z5769 u36 36),Z2136,Z2136⟩,⟨(R Z3015 u90 90),Z7392,(R Z3015 u90 90),(R Z3015 u90 90)⟩,Z4210⟩,⟨⟨(R u24 Z1092 24),(R Z5343 u102 102),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2368,(R Z6775 u68 68),Z2368,Z2368⟩,⟨Z3222,Z7696,Z3222,Z3222⟩,(R Z4402 u90 90)⟩,⟨⟨Z1468,(R (R Z5428 u87 87) u90 90),Z1468,Z1468⟩,⟨(R u113 Z2572 113),(R Z6945 u70 70),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3489,Z7842,Z3489,Z3489⟩,(R Z4648 u103 103)⟩,⟨⟨(R Z1735 u36 36),(R Z5569 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2773,Z7224,Z2773,Z2773⟩,Z3763,Z5136⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19871 ok19871)
