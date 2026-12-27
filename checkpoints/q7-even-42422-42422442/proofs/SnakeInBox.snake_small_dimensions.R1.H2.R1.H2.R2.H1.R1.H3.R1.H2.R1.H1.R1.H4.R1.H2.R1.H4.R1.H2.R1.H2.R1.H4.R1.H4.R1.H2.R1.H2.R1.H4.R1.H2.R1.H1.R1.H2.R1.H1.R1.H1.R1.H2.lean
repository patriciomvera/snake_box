import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s34350 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277173) (lf 57349) (lf 57349)) (node (lf 12148170899) (lf 16644472884) (lf 12148170899) (lf 12148170899)) (node (lf 16577650899) (lf 1144026463994642508) (lf 16577650899) (lf 16577650899)) (node (lf 68727329300533) (lf 8560036925811680657422) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9740205152083120300036) (lf 2031683) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 516157) (lf 136350984929320) (lf 516157) (lf 516157)) (node (lf 827427) (lf 138004682096660) (lf 827427) (lf 827427)) (node (lf 141303956283577) (lf 1153011674626949142) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1810573) (lf 1144031961552699459) (lf 1810573) (lf 1810573)) (node (lf 117111747289221) (lf 136350985093164) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282160193960348811304) (lf 138002668650576) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3416479) (lf 1153055656032239652) (lf 3416479) (lf 3416479))) (node (node (lf 11611234443) (lf 1135017065582231568) (lf 11611234443) (lf 11611234443)) (node (lf 121509793800333) (lf 954863182198341686) (lf 121509793800333) (lf 121509793800333)) (node (lf 110621361578709332567834670) (lf 1044909887320686600) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3522881) (lf 882806687940509752) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335435) (lf 3473789) (lf 1335435) (lf 1335435)) (node (lf 103916265447589) (lf 14362001472) (lf 103916265447589) (lf 103916265447589)) (node (lf 778333) (lf 1130481580922486792) (lf 778333) (lf 778333)) (node (lf 136905641205973) (lf 8560226076996030562318) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 13758472331) (lf 136350985904172) (lf 13758472331) (lf 13758472331)) (node (lf 1466539) (lf 1144014369366392872) (lf 1466539) (lf 1466539)) (node (lf 1089999768121016482) (lf 137999715860516) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 2072701) (lf 747687704002871332) (lf 2072701) (lf 2072701))) (node (node (lf 29139809902597) (lf 786448) (lf 29139809902597) (lf 29139809902597)) (node (lf 48933703852101) (lf 1135043457082949676) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449960491) (lf 1130538761970434152) (lf 7449960491) (lf 7449960491)) (node (lf 3178773) (lf 1153029267886997542) (lf 3178773) (lf 3178773))) (node (node (lf 130304007577771) (lf 136355548889104) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663119) (lf 918844280247222336) (lf 1663119) (lf 1663119)) (node (lf 17114718439) (lf 8560027917512914272268) (lf 17114718439) (lf 17114718439)) (node (lf 3424597) (lf 9003083065844430651448) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221568645) (lf 116553870237712) (lf 13221568645) (lf 13221568645)) (node (lf 65424633159703) (lf 13690994764) (lf 65424633159703) (lf 65424633159703)) (node (lf 1126021967398977738) (lf 1130538755527983112) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 69826975162423) (lf 1071946878649925652) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1225023080250851340) (lf 1144013272338382900) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1564735) (lf 112156629106728) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 1130538757541249062) (lf 16443613413) (lf 16443613413)) (node (lf 2089087) (lf 828752497295687716) (lf 2089087) (lf 2089087))) (node (node (lf 1368103) (lf 1080958476085461008) (lf 1368103) (lf 1368103)) (node (lf 15638012041) (lf 819754094670823476) (lf 15638012041) (lf 15638012041)) (node (lf 110016824881924623630630956) (lf 6125057697579801018376) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3211559) (lf 101166881636408) (lf 3211559) (lf 3211559))) (node (node (lf 8707709976289488437388) (lf 98967589650476) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396716465226405969936) (lf 1135024762163740736) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507192074417) (lf 675618010907705358) (lf 132507192074417) (lf 132507192074417)) (node (lf 3490145) (lf 1062963868517204048) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208351879) (lf 12214362166) (lf 11208351879) (lf 11208351879)) (node (lf 9076653869361651925142) (lf 16107044960) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523620447) (lf 1130531059349127182) (lf 8523620447) (lf 8523620447)) (node (lf 135805995245751) (lf 936856480001851412) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10256777044238822162438) (lf 112161125564492) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 175926223011896) (lf 1135039055815114792) (lf 175926223011896) (lf 175926223011896)) (node (lf 1908967) (lf 1130517868027969592) (lf 1908967) (lf 1908967)) (node (lf 141304359002353) (lf 9002947946860493013028) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 31338833174565) (lf 100059853537296) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928820162573) (lf 9371846808334429126708) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590573) (lf 1044931879700856840) (lf 139104127590573) (lf 139104127590573)) (node (lf 3359031) (lf 140751448440912) (lf 3359031) (lf 3359031))) (node (node (lf 105015105872015) (lf 112161863598126) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327403610181) (lf 1080973869248675912) (lf 64327403610181) (lf 64327403610181)) (node (lf 8892402629997261095088) (lf 8781325797102559870990) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 3244397) (lf 9076870070726705397868) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 155655) (lf 3211639) (lf 155655) (lf 155655)) (node (lf 8929043885775664726162) (lf 109963377180726) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804653068439) (lf 1144030862041153620) (lf 135804653068439) (lf 135804653068439)) (node (lf 13724936101522781667380) (lf 828759097989333006) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1138699) (lf 17046683715) (lf 1138699) (lf 1138699)) (node (lf 516139) (lf 95663954444328) (lf 516139) (lf 516139)) (node (lf 942147) (lf 138000521674774) (lf 942147) (lf 942147)) (node (lf 9445854497302812360888) (lf 1098975076168925206) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 303139) (lf 1144046255204073539) (lf 303139) (lf 303139)) (node (lf 1026937276696404100) (lf 918828888426643500) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 136904835915977) (lf 1130537660848177232) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211529) (lf 96768164036646) (lf 3211529) (lf 3211529))) (node (node (lf 8633859947400709554314) (lf 1080976068271767568) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707800064226900869260) (lf 7822320307239519846454) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203907735787) (lf 1153049057083326472) (lf 140203907735787) (lf 140203907735787)) (node (lf 3227973) (lf 936849883469054008) (lf 3227973) (lf 3227973)))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 846777897163571364) (lf 16912449600) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 778267) (lf 1130494775062216712) (lf 778267) (lf 778267)) (node (lf 139104664461493) (lf 9076842997451894620174) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 918828891447050372) (lf 1144009973803499566) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362575925) (lf 131948912050216) (lf 4362575925) (lf 4362575925)) (node (lf 7047258181) (lf 1130537657895387172) (lf 7047258181) (lf 7047258181)) (node (lf 14020088513050675216444) (lf 828759099465728036) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88255274378863047984037892) (lf 17046683664) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166948361) (lf 918829986595995694) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943819) (lf 1130538762238869612) (lf 16040943819) (lf 16040943819)) (node (lf 3326229) (lf 8781587019075087368230) (lf 3326229) (lf 3326229))) (node (node (lf 130304007577765) (lf 11677319208) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071978771065159822) (lf 1135017065582231616) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9372026984762366017710) (lf 882802293383659532) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3211609) (lf 8560226106682844512324) (lf 3211609) (lf 3211609)))) (node (node (node (lf 882795696314450053) (lf 138549404860432) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 135802102669491) (lf 139651667968076) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389402717) (lf 1130511268005314572) (lf 8389402717) (lf 8389402717)) (node (lf 13798700558169410289718) (lf 936839987327189012) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12013723795) (lf 136351656992822) (lf 12013723795) (lf 12013723795)) (node (lf 4228309039) (lf 963886874261880872) (lf 4228309039) (lf 4228309039)) (node (lf 16443547813) (lf 138002669371472) (lf 16443547813) (lf 16443547813)) (node (lf 14093884496544902398014) (lf 1153022670682914852) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88858040197222780681601030) (lf 900815587817930768) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107132035209) (lf 954862082686713908) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057873101) (lf 738665111585325064) (lf 132507057873101) (lf 132507057873101)) (node (lf 3326247) (lf 1098979475960266808) (lf 3326247) (lf 3326247))) (node (node (lf 11142112669538808283150) (lf 112161729380396) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 132505178579145) (lf 1135039055815114816) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419347177) (lf 936826793187508238) (lf 141303419347177) (lf 141303419347177)) (node (lf 3195235) (lf 140751447720016) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1368199) (lf 13691543628) (lf 1368199) (lf 1368199)) (node (lf 1515577) (lf 16644964464) (lf 1515577) (lf 1515577)) (node (lf 2089183) (lf 140754333843470) (lf 2089183) (lf 2089183)) (node (lf 135805189939383) (lf 17180590100) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12282159239) (lf 1135019267223158860) (lf 12282159239) (lf 12282159239)) (node (lf 1613893) (lf 783720899605282860) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 1130534360702631992) (lf 16040911015) (lf 16040911015)) (node (lf 141304291885304) (lf 1062939679261392932) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 57728185999399) (lf 109955995140112) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344237589254090412032012) (lf 9298077846437966217268) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298240007368016167084) (lf 828737104132898824) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3277113) (lf 134152230699096) (lf 3277113) (lf 3277113))) (node (node (lf 8781505959783715651726) (lf 131953073193006) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762974726248130400632900) (lf 9298239987019668127816) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1990771) (lf 6789140487533087719438) (lf 1990771) (lf 1990771)) (lf 3211631)))) (node (node (node (node (lf 1106053) (lf 3342711) (lf 1106053) (lf 1106053)) (node (lf 31339638464533) (lf 12214599734) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106603593) (lf 1135039055815114848) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905641320661) (lf 1044931880103510030) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 13624254603) (lf 109962102112296) (lf 13624254603) (lf 13624254603)) (node (lf 94905178124558540946620442) (lf 98962489376808) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1990885) (lf 1130534358420930582) (lf 1990885) (lf 1990885)) (node (lf 1153058410180968632) (lf 936831191771381782) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1351843) (lf 11677319184) (lf 1351843) (lf 1351843)) (node (lf 1646727) (lf 9298113870836938735660) (lf 1646727) (lf 1646727)) (node (lf 136905372803273) (lf 138004547862616) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195149) (lf 140749300875302) (lf 3195149) (lf 3195149))) (node (node (lf 59926403915789) (lf 116554675683344) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712331) (lf 9371846809433940754486) (lf 1712331) (lf 1712331)) (node (lf 16175194343) (lf 1153055654153191432) (lf 16175194343) (lf 16175194343)) (node (lf 3457353) (lf 1044936275599753272) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409392645) (lf 1335312) (lf 1409392645) (lf 1409392645)) (node (lf 1098981675319574692) (lf 117661166649416) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810635) (lf 1130504670667014152) (lf 1810635) (lf 1810635)) (node (lf 9298276040563618513076) (lf 747687700647411732) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1215997189164187654) (lf 954862087988478004) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8389107765) (lf 954873077803057192) (lf 8389107765) (lf 8389107765)) (node (lf 7315693605) (lf 1130504672680280102) (lf 7315693605) (lf 7315693605)) (node (lf 141304224719037) (lf 1044931881579905060) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 125906229502117) (lf 112155286634512) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874249) (lf 954858784957300782) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930667) (lf 140754334629998) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293463) (lf 1044926379995103270) (lf 3293463) (lf 3293463))) (node (node (lf 103915460010125) (lf 14227767336) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388905489) (lf 136353132675136) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856913489) (lf 140749300662284) (lf 62129856913489) (lf 62129856913489)) (node (lf 3359067) (lf 1044942872669519940) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2617319431) (lf 11543085091) (lf 2617319431) (lf 2617319431)) (node (lf 135802102669479) (lf 16644735060) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832804045) (lf 1130533258238197772) (lf 14832804045) (lf 14832804045)) (node (lf 140204444672231) (lf 127555160834068) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1243022085866012676) (lf 16644333632) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 17114325175) (lf 1144030862041055272) (lf 17114325175) (lf 17114325175)) (node (lf 7449944167) (lf 138004279984232) (lf 7449944167) (lf 7449944167)) (node (lf 141304358887615) (lf 8781532974780047196196) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88859811120685952352403462) (lf 1135002771930857488) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980235) (lf 1135006070465888308) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 6789149491433807593480) (lf 130307900154029) (lf 130307900154029)) (node (lf 3457325) (lf 1044942877501489220) (lf 3457325) (lf 3457325))) (node (node (lf 97318524510351) (lf 131952938975276) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430150867) (lf 8855355999663247949896) (lf 14430150867) (lf 14430150867)) (node (lf 141303419347121) (lf 1107963581577723918) (lf 141303419347121) (lf 141303419347121)) (node (lf 3178857) (lf 1153055658985029712) (lf 3178857) (lf 3178857)))) (node (node (node (lf 40134925950983) (lf 14362632278) (lf 40134925950983) (lf 40134925950983)) (node (lf 35737953542185) (lf 17047683198) (lf 35737953542185) (lf 35737953542185)) (node (lf 1585320401457348696) (lf 11812167700) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9372058511608756486326) (lf 792723704437309462) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118209782145159) (lf 116554675683395) (lf 118209782145159) (lf 118209782145159)) (node (lf 97926681079912863791333380) (lf 8855247897879028072492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 1130517868833275972) (lf 1908841) (lf 1908841)) (node (lf 3162371) (lf 8707908128071660404772) (lf 3162371) (lf 3162371))) (node (node (lf 57727112224777) (lf 6442975248) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082885) (lf 8855401024664405458996) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007367613317292) (lf 7674728314962298044424) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3473723) (lf 140753059053672) (lf 3473723) (lf 3473723))) (node (node (lf 11879694508) (lf 100067638165556) (lf 11879694508) (lf 11879694508)) (node (lf 120960574963908) (lf 954875277631717452) (lf 120960574963908) (lf 120960574963908)) (node (lf 16443662515) (lf 8560027918612425900046) (lf 16443662515) (lf 16443662515)) (lf 3309935)))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 1138823) (lf 1138823)) (node (lf 93091568025198314593337380) (lf 139650191573046) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1549291054346977364) (lf 138002668584987) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 134706483601589) (lf 7674674275065304383502) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 42334217707533) (lf 131948912074792) (lf 42334217707533) (lf 42334217707533)) (node (lf 2056381) (lf 100062001020968) (lf 2056381) (lf 2056381)) (node (lf 1892515) (lf 138000521789476) (lf 1892515) (lf 1892515)) (node (lf 2072827) (lf 792724804888477732) (lf 2072827) (lf 2072827))) (node (node (lf 1351717) (lf 13422362640) (lf 1351717) (lf 1351717)) (node (lf 1761415) (lf 1080958476085887020) (lf 1761415) (lf 1761415)) (node (lf 1117020816129425608) (lf 17181925464) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3244303) (lf 8560118003799113007142) (lf 3244303) (lf 3244303))) (node (node (lf 11068532865973856059404) (lf 136353803845648) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1712271) (lf 1080963973644025910) (lf 1712271) (lf 1712271)) (node (lf 16175194287) (lf 6789140486433576091660) (lf 16175194287) (lf 16175194287)) (node (lf 3539277) (lf 1153049060304551992) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4630683653) (lf 95668450738192) (lf 4630683653) (lf 4630683653)) (node (lf 65424767508519) (lf 138551887888456) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056415) (lf 1130531058946473992) (lf 2056415) (lf 2056415)) (node (lf 9298276040562678857908) (lf 936838887815544852) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 9346855575561) (lf 98962489499700) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091061) (lf 136352864206888) (lf 16980091061) (lf 16980091061)) (node (lf 15906709733) (lf 1130531060959739942) (lf 15906709733) (lf 15906709733)) (node (lf 9445872513900345131196) (lf 1107982276363206692) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1026919682631049378) (lf 16643325968) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15638012101) (lf 1144009971320225838) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930605) (lf 792710509358055432) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260709) (lf 1153051258119880742) (lf 3260709) (lf 3260709))) (node (node (lf 8707709976289488486564) (lf 2031656) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192777) (lf 136353669611584) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792527921232) (lf 936825694213242892) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 3318163) (lf 9076861041537218084932) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 11677491246) (lf 9597689991) (lf 9597689991)) (node (lf 135802505322663) (lf 131955757547606) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810637) (lf 1130494775464869902) (lf 1810637) (lf 1810637)) (node (lf 136905775440055) (lf 882806686598234132) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1243039680132456452) (lf 136352864206915) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 1441187619047702584) (lf 16643784744) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927719) (lf 138005219508342) (lf 7449927719) (lf 7449927719)) (node (lf 9445881521099733975230) (lf 936838888352776228) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1035927981531652258) (lf 98962489376784) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59928551710789) (lf 900818887963639860) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091597) (lf 828759097586679816) (lf 139104396091597) (lf 139104396091597)) (node (lf 3457327) (lf 1062963873080770640) (lf 3457327) (lf 3457327))) (node (node (lf 105015240155279) (lf 98967723868206) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 954873078608461896) (lf 14430134419) (lf 14430134419)) (node (lf 132506789224625) (lf 7231799294908138962958) (lf 132506789224625) (lf 132506789224625)) (node (lf 3309929) (lf 140753326932056) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9740205138888510980100) (lf 786499) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 136901614297269) (lf 900814488306286632) (lf 136901614297269) (lf 136901614297269)) (node (lf 843877) (lf 138002668584980) (lf 843877) (lf 843877)) (node (lf 141303956300009) (lf 738672808166719510) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12416376969) (lf 1144030862041055299) (lf 12416376969) (lf 12416376969)) (node (lf 125907840344261) (lf 1116992774689177644) (lf 125907840344261) (lf 125907840344261)) (node (lf 13282160193960349040712) (lf 1130534361507938372) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3260675) (lf 9076861023945032040484) (lf 3260675) (lf 3260675))) (node (node (lf 3154485291) (lf 918844280247222288) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323589) (lf 1135006070466150452) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574767) (lf 936823495189987336) (lf 69826572574767) (lf 69826572574767)) (node (lf 3408193) (lf 140753461706862) (lf 3408193) (lf 3408193))) (node (node (lf 16107577516) (lf 116560312827956) (lf 16107577516) (lf 16107577516)) (node (lf 1761367) (lf 9371900864724097204300) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 6789149494732342476814) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3482023))))) (node (node (node (node (node (lf 90117) (lf 3309941) (lf 90117) (lf 90117)) (node (lf 16308936883) (lf 138550545711156) (lf 16308936883) (lf 16308936883)) (node (lf 14430134423) (lf 1117024662674341964) (lf 14430134423) (lf 14430134423)) (node (lf 68727329169461) (lf 8707610878401625505806) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13490004103) (lf 16912769148) (lf 13490004103) (lf 13490004103)) (node (lf 499755) (lf 1135001672419213352) (lf 499755) (lf 499755)) (node (lf 876647) (lf 138005084798996) (lf 876647) (lf 876647)) (node (lf 136905641238713) (lf 7674593214670058078230) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1810621) (lf 131948912312387) (lf 1810621) (lf 1810621)) (node (lf 1026937276964864197) (lf 1135001672419377196) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 13282160193960214593576) (lf 1130531063778312272) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3482023) (lf 828759099599945766) (lf 3482023) (lf 3482023))) (node (node (lf 15772000427) (lf 1144024264971190288) (lf 15772000427) (lf 15772000427)) (node (lf 130305886822541) (lf 100062001102902) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503521126143666995246) (lf 1098953083654438920) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3547567) (lf 8560172056890246201400) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 134702859493557) (lf 786496) (lf 134702859493557) (lf 134702859493557)) (node (lf 761931) (lf 137997836255240) (lf 761931) (lf 761931)) (node (lf 136905641205941) (lf 8781587005880947834894) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11610988677) (lf 136350985117740) (lf 11610988677) (lf 11610988677)) (node (lf 2056371) (lf 109955995140136) (lf 2056371) (lf 2056371)) (node (lf 1876069) (lf 1130531060825522212) (lf 1876069) (lf 1876069)) (node (lf 68727329366077) (lf 8560036937906308562980) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 29140078338053) (lf 16107044880) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729796874309) (lf 819750793988456494) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 140754334580840) (lf 16040960235) (lf 16040960235)) (node (lf 3195157) (lf 936839987864404006) (lf 3195157) (lf 3195157))) (node (node (lf 95119232770189) (lf 1135039055815114768) (lf 95119232770189) (lf 95119232770189)) (node (lf 1958111) (lf 109957605818432) (lf 1958111) (lf 1958111)) (node (lf 140203773452463) (lf 9076536751577721241612) (lf 140203773452463) (lf 140203773452463)) (node (lf 3473749) (lf 1153052358839484472) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074117765) (lf 10939531280) (lf 11074117765) (lf 11074117765)) (node (lf 93696104730989123407855654) (lf 131955086458956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 140754333794312) (lf 1810525) (lf 1810525)) (node (lf 69826975031351) (lf 1107975676205760532) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1225023080250834952) (lf 100066497396790) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 4362592311) (lf 1080976068271767592) (lf 4362592311) (lf 4362592311)) (node (lf 15906676933) (lf 140754334040102) (lf 15906676933) (lf 15906676933)) (node (lf 69826975227999) (lf 8560118002699601379364) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 30239724216359) (lf 1135001672419213328) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035269) (lf 8855256909476329340980) (lf 128107132035269) (lf 128107132035269)) (node (lf 110016382146554406048989228) (lf 792723703497785352) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3227943) (lf 1044936280431722552) (lf 3227943) (lf 3227943))) (node (node (lf 1433647) (lf 100067101294636) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 131948912312384) (lf 14027432137) (lf 14027432137)) (node (lf 141303419363537) (lf 738668406630416398) (lf 141303419363537) (lf 141303419363537)) (node (lf 3514795) (lf 1071971067906162768) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1171591) (lf 1335360) (lf 1171591) (lf 1171591)) (node (lf 9076626847213796245654) (lf 2031712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523604055) (lf 1130533258372415502) (lf 8523604055) (lf 8523604055)) (node (lf 140204310323415) (lf 114355115524116) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1252047979033059334) (lf 112156629106755) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 565315) (lf 138555109113896) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 138001058037816) (lf 15638257831) (lf 15638257831)) (node (lf 141304358969585) (lf 9076734923155465437220) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 22542605918217) (lf 900819985864507408) (lf 22542605918217) (lf 22542605918217)) (node (lf 59929625468997) (lf 7822338320538517733428) (lf 59929625468997) (lf 59929625468997)) (node (lf 130307497500845) (lf 1062946278210371592) (lf 130307497500845) (lf 130307497500845)) (node (lf 3424567) (lf 127555160834136) (lf 3424567) (lf 3424567))) (node (node (lf 7010555477762724118670) (lf 116559910174766) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933972254741) (lf 136352864403528) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445818464107209818288) (lf 9076473702282449567758) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3260781) (lf 9076897092324469669996) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 286727) (lf 3252619) (lf 286727) (lf 286727)) (node (lf 1482805) (lf 112162400469046) (lf 1482805) (lf 1482805)) (node (lf 16577650839) (lf 9298239993616737894484) (lf 16577650839) (lf 16577650839)) (node (lf 13724904574675183108148) (lf 882802293517877262) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1006739467) (lf 98966985670696) (lf 1006739467) (lf 1006739467)) (node (lf 516123) (lf 819754091852234792) (lf 516123) (lf 516123)) (node (lf 106994141370981130044981282) (lf 137998776336406) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153058410315284664) (lf 140749300744214) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 319523) (lf 1144052854756982908) (lf 319523) (lf 319523)) (node (lf 1026937276964839556) (lf 1117004869317263404) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 136905372803301) (lf 1130538760359821392) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260681) (lf 1044931881714122790) (lf 3260681) (lf 3260681))) (node (node (lf 1417261) (lf 136353132675088) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 7896107283534492270646) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194347) (lf 9076861008551869251592) (lf 16175194347) (lf 16175194347)) (node (lf 3260741) (lf 8560226100085774745656) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1409359877) (lf 3539327) (lf 1409359877) (lf 1409359877)) (node (lf 9002857885867424759972) (lf 17046683712) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 104576584825608356753915930) (lf 96766150270984) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664330421) (lf 9076861011850404134926) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1171471) (lf 819754099167117364) (lf 1171471) (lf 1171471)) (node (lf 4362575917) (lf 16643522600) (lf 4362575917) (lf 4362575917)) (node (lf 7047258149) (lf 1130538757407031332) (lf 7047258149) (lf 7047258149)) (node (lf 14020088513050138345532) (lf 882802294994272292) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88255274414891845003001860) (lf 100059182333968) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259970569) (lf 136351119310894) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 140754334613612) (lf 16040943787) (lf 16040943787)) (node (lf 3162391) (lf 9002947947960004640806) (lf 3162391) (lf 3162391))) (node (node (lf 103915728511117) (lf 524328) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 1144024264971190336) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 936845488912203788) (lf 1974385) (lf 1974385)) (node (lf 3277145) (lf 8707800059272789360708) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1105927) (lf 139648916504592) (lf 1105927) (lf 1105927)) (node (lf 105015777091751) (lf 117661971955796) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241820749) (lf 1130517865075179532) (lf 6241820749) (lf 6241820749)) (node (lf 140204444672243) (lf 101166881374228) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 14161207443) (lf 112161125400640) (lf 14161207443) (lf 14161207443)) (node (lf 8523341879) (lf 116554675683368) (lf 8523341879) (lf 8523341879)) (node (lf 15369543845) (lf 11811880987) (lf 15369543845) (lf 15369543845)) (node (lf 14093884496544365527102) (lf 7674728330355460833316) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88859811120685952419553314) (lf 918829986595848208) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1044949476249731208) (lf 98962489475124) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132507057873069) (lf 8560027915313891016712) (lf 132507057873069) (lf 132507057873069)) (node (lf 3457321) (lf 140749837828152) (lf 3457321) (lf 3457321))) (node (node (lf 11142328850567594852390) (lf 116559775957036) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 131955422757064) (lf 138555109113920) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507057856721) (lf 1062927584632930318) (lf 132507057856721) (lf 132507057856721)) (node (lf 3228003) (lf 9003056057440805912656) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1122313) (lf 13690830915) (lf 1122313) (lf 1122313)) (node (lf 35737953558581) (lf 138554572243056) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555800657) (lf 137999715434516) (lf 53332555800657) (lf 53332555800657)) (node (lf 9372063017957968363734) (lf 1108015258624950292) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14429642887) (lf 1144026466477916236) (lf 14429642887) (lf 14429642887)) (node (lf 46734412161093) (lf 7379508371979579588652) (lf 46734412161093) (lf 46734412161093)) (node (lf 2023655) (lf 1130537659237564472) (lf 2023655) (lf 2023655)) (node (lf 141304291885296) (lf 1071946878650351652) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 57727112241161) (lf 112155286831120) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827885064449117683724) (lf 8855392017465150701620) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8855504637150434525356) (lf 8560117987306438590472) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3309881) (lf 135251742343256) (lf 3309881) (lf 3309881))) (node (node (lf 8781505959783715618958) (lf 16644423726) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134704470319301) (lf 1135043458961997896) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986913395) (lf 7231862345302922264590) (lf 7986913395) (lf 7986913395)) (lf 3244399)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 64325255864357) (lf 131953610063926) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287348809) (lf 1144046255204073568) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905641320629) (lf 1062946278613024782) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11476787339) (lf 109955995164712) (lf 11476787339) (lf 11476787339)) (node (lf 1564861) (lf 1080962874132037672) (lf 1564861) (lf 1564861)) (node (lf 1876131) (lf 1130538756467507222) (lf 1876131) (lf 1876131)) (node (lf 2056315) (lf 1153035863883120662) (lf 2056315) (lf 2056315))) (node (node (lf 1368227) (lf 12080021520) (lf 1368227) (lf 1368227)) (node (lf 15503909065) (lf 963864884700430380) (lf 15503909065) (lf 15503909065)) (node (lf 9150666052579048063176) (lf 138004682096728) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3244301) (lf 7231952430489609371686) (lf 3244301) (lf 3244301))) (node (node (lf 11068316684945203691532) (lf 136353669611536) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14027415695) (lf 918834385984782390) (lf 14027415695) (lf 14027415695)) (node (lf 132507192058031) (lf 792711609138135052) (lf 132507192058031) (lf 132507192058031)) (node (lf 3391821) (lf 1098979471933505592) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483134469) (lf 548880) (lf 2483134469) (lf 2483134469)) (node (lf 1098981675520925860) (lf 13422559304) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 2056413) (lf 1130511267736879112) (lf 2056413) (lf 2056413)) (node (lf 9298276040563618382004) (lf 96768029392916) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 11745222795) (lf 954862082686738484) (lf 11745222795) (lf 11745222795)) (node (lf 8389107757) (lf 963880277192015912) (lf 8389107757) (lf 8389107757)) (node (lf 7852564549) (lf 1130511269750145062) (lf 7852564549) (lf 7852564549)) (node (lf 141304224653533) (lf 1062946280089419812) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 125905692565637) (lf 116553870016528) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745161) (lf 1080959575597514798) (lf 57730333745161) (lf 57730333745161)) (node (lf 68726792478797) (lf 1130538762775740532) (lf 68726792478797) (lf 68726792478797)) (node (lf 3326231) (lf 140748629147686) (lf 3326231) (lf 3326231))) (node (node (lf 130304812884133) (lf 14362001448) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192781) (lf 1135019264605519936) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695761) (lf 9002839847275296391180) (lf 62129722695761) (lf 62129722695761)) (node (lf 3391835) (lf 1062957271447437380) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1543626759) (lf 11544059948) (lf 1543626759) (lf 1543626759)) (node (lf 100617327796375) (lf 138552693194836) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353237) (lf 1130537656284774412) (lf 16980353237) (lf 16980353237)) (node (lf 140204444672215) (lf 130853695766548) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1243039678052057092) (lf 138549404860480) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 17114325167) (lf 1080981565829988392) (lf 17114325167) (lf 17114325167)) (node (lf 7986815079) (lf 138004548419692) (lf 7986815079) (lf 7986815079)) (node (lf 140204310388927) (lf 9002893903664964468772) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 100617059360903) (lf 98960341893136) (lf 100617059360903) (lf 100617059360903)) (node (lf 1925323) (lf 7527172400960118521908) (lf 1925323) (lf 1925323)) (node (lf 139104396091621) (lf 747672310840082440) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506477) (lf 140750643134532) (lf 3506477) (lf 3506477))) (node (node (lf 105015240155303) (lf 16644407340) (lf 105015240155303) (lf 105015240155303)) (node (lf 16309199059) (lf 1117004871196311624) (lf 16309199059) (lf 16309199059)) (node (lf 132507057660081) (lf 6051207674188580175886) (lf 132507057660081) (lf 132507057660081)) (node (lf 3211625) (lf 1153056758496673872) (lf 3211625) (lf 3211625)))) (node (node (node (lf 22541129293829) (lf 14362001475) (lf 22541129293829) (lf 22541129293829)) (node (lf 1405154423445291048) (lf 139654889193596) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1585320401457348688) (lf 16845766676) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141303956300021) (lf 6789140491931134230550) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 963870385950048390) (lf 136353670258772) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926681115941660810297348) (lf 9297969755648862617644) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454227529) (lf 138001863344196) (lf 62129454227529) (lf 62129454227529)) (node (lf 3187075) (lf 9003056033251550101540) (lf 3187075) (lf 3187075))) (node (node (lf 57728185999369) (lf 131948912050192) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912724082829) (lf 9298122882434240004148) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 882780299661443080) (lf 1957999) (lf 1957999)) (node (lf 3506491) (lf 1099008063262589036) (lf 3506491) (lf 3506491))) (node (node (lf 131953275027628) (lf 12080119860) (lf 131953275027628) (lf 131953275027628)) (node (lf 134155184283858) (lf 8855392030659290234956) (lf 134155184283858) (lf 134155184283858)) (node (lf 16577880275) (lf 9076536752677232869390) (lf 16577880275) (lf 16577880275)) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 101716973740197) (lf 13422362688) (lf 101716973740197) (lf 101716973740197)) (node (lf 1549287205854937160) (lf 138004682096667) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 139104933028069) (lf 1153022669206519822) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9887652990688889487364) (lf 16643547176) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1564851) (lf 1080963973643681832) (lf 1564851) (lf 1564851)) (node (lf 1990891) (lf 1130504672546062372) (lf 1990891) (lf 1990891)) (node (lf 2089211) (lf 6789149506826970382372) (lf 2089211) (lf 2089211))) (node (node (lf 29140078370853) (lf 13690830864) (lf 29140078370853) (lf 29140078370853)) (node (lf 1892487) (lf 136350985355308) (lf 1892487) (lf 1892487)) (node (lf 1117024664621465800) (lf 1130533264412213352) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3260687) (lf 9002839861568947552294) (lf 3260687) (lf 3260687))) (node (node (lf 11068532865973856010252) (lf 131948912312336) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14966988943) (lf 136351656443958) (lf 14966988943) (lf 14966988943)) (node (lf 17114718443) (lf 7231862344203410636812) (lf 17114718443) (lf 17114718443)) (node (lf 3178833) (lf 9003074058645175894072) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630814725) (lf 98966985670672) (lf 4630814725) (lf 4630814725)) (node (lf 65424767508503) (lf 139651399532616) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728715) (lf 1130533257969762312) (lf 1728715) (lf 1728715)) (node (lf 2023543) (lf 90165859352596) (lf 2023543) (lf 2023543))) (node (node (lf 44531361898509) (lf 1080962877555081268) (lf 44531361898509) (lf 44531361898509)) (node (lf 1548461) (lf 1135017065582231592) (lf 1548461) (lf 1548461)) (node (lf 16443580645) (lf 1130533259983028262) (lf 16443580645) (lf 16443580645)) (node (lf 9445872513900345000124) (lf 140749300858916) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1026915284114751620) (lf 94562295316496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490495625) (lf 7379517383576880857140) (lf 13490495625) (lf 13490495625)) (node (lf 62129722466349) (lf 792711608869699592) (lf 62129722466349) (lf 62129722466349)) (node (lf 3309861) (lf 1153055656166457382) (lf 3309861) (lf 3309861))) (node (node (lf 8707655931444491223180) (lf 16912449576) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750363153) (lf 1135023662652096576) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192107241) (lf 1062926485121859596) (lf 132507192107241) (lf 132507192107241)) (node (lf 3375457) (lf 1153051260133146692) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208302727) (lf 12080930868) (lf 11208302727) (lf 11208302727)) (node (lf 135801968320663) (lf 16644751446) (lf 135801968320663) (lf 135801968320663)) (node (lf 2072797) (lf 1130511268139532302) (lf 2072797) (lf 2072797)) (node (lf 136905775308983) (lf 936849882931986452) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1237015) (lf 1144024264971190339) (lf 1237015) (lf 1237015)) (node (lf 1441187619047702584) (lf 138546787385384) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986798631) (lf 17181311003) (lf 7986798631) (lf 7986798631)) (node (lf 9445881521099197104318) (lf 8560226089090658467876) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1035923583015338118) (lf 136351521865744) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 8855337974269622157364) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091565) (lf 882802293115224072) (lf 139104396091565) (lf 139104396091565)) (node (lf 3391797) (lf 1071971072335528016) (lf 3391797) (lf 3391797))) (node (node (lf 131403519221903) (lf 100067235512366) (lf 131403519221903) (lf 131403519221903)) (node (lf 1089988771796639890) (lf 8855392028460266979400) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 141303419117745) (lf 7674521152677973508110) (lf 141303419117745) (lf 141303419117745)) (node (lf 3342697) (lf 140753863868504) (lf 3342697) (lf 3342697)))) (node (node (node (lf 79791760605864921497911300) (lf 16107462768) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16711622839) (lf 918828887084204072) (lf 16711622839) (lf 16711622839)) (node (lf 876645) (lf 16845045780) (lf 876645) (lf 876645)) (node (lf 141303956299961) (lf 8560027923010472411158) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1515657) (lf 117654187327555) (lf 1515657) (lf 1515657)) (node (lf 112713432342661) (lf 9297978762848117375020) (lf 112713432342661) (lf 112713432342661)) (node (lf 13282160193960349040680) (lf 1130537660042870852) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3285391) (lf 1153051257985663012) (lf 3285391) (lf 3285391))) (node (node (lf 7181017131) (lf 109957605818384) (lf 7181017131) (lf 7181017131)) (node (lf 114912724033677) (lf 9298239976024551850036) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324271) (lf 8560226073697495678984) (lf 69826438324271) (lf 69826438324271)) (node (lf 3440961) (lf 140753864360052) (lf 3440961) (lf 3440961))) (node (node (lf 1466419) (lf 117659824472116) (lf 1466419) (lf 1466419)) (node (lf 65426915254295) (lf 9371909871923351961676) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007157) (lf 7231871352502177021966) (lf 2007157) (lf 2007157)) (lf 3178869))))) (node (node (node (node (node (lf 155653) (lf 3342709) (lf 155653) (lf 155653)) (node (lf 12282388627) (lf 139650057355316) (lf 12282388627) (lf 12282388627)) (node (lf 16577716439) (lf 1080980466318442580) (lf 16577716439) (lf 16577716439)) (node (lf 13724936101522781798484) (lf 8781397854696597929998) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13490004101) (lf 16912449603) (lf 13490004101) (lf 13490004101)) (node (lf 499739) (lf 819750793317302312) (lf 499739) (lf 499739)) (node (lf 942183) (lf 17181925396) (lf 942183) (lf 942183)) (node (lf 141303956185273) (lf 936845489583292438) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14765490316) (lf 139648916504672) (lf 14765490316) (lf 14765490316)) (node (lf 954875284611965060) (lf 900814489917128748) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 136905372803303) (lf 1130533262801600592) (lf 136905372803303) (lf 136905372803303)) (node (lf 3547567) (lf 882802295128490022) (lf 3547567) (lf 3547567))) (node (node (lf 11745452171) (lf 954875276826345488) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132676) (lf 1080963973643763766) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503584177088541573166) (lf 140746615881736) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3178821) (lf 9002893914660080746552) (lf 3178821) (lf 3178821)))) (node (node (node (lf 729663413244969092) (lf 3539325) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 134702591025317) (lf 16107044928) (lf 134702591025317) (lf 134702591025317)) (node (lf 761883) (lf 1130485978969063432) (lf 761883) (lf 761883)) (node (lf 136905641074869) (lf 1071934784022446094) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 13758472325) (lf 900815587817930787) (lf 13758472325) (lf 13758472325)) (node (lf 2056363) (lf 116553870213160) (lf 2056363) (lf 2056363)) (node (lf 7315726437) (lf 1130533259848810532) (lf 7315726437) (lf 7315726437)) (node (lf 14020088513050675347548) (lf 9076545771971115532324) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88253503491431971867082756) (lf 2031632) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120437257) (lf 7379517380278345973806) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726091) (lf 1130534364192292972) (lf 15906726091) (lf 15906726091)) (node (lf 3277077) (lf 8560226090190170095654) (lf 3277077) (lf 3277077))) (node (node (lf 103915728511141) (lf 1144052852273938448) (lf 103915728511141) (lf 103915728511141)) (node (lf 1826959) (lf 1080973869248479296) (lf 1826959) (lf 1826959)) (node (lf 16040911023) (lf 1153011673955860492) (lf 16040911023) (lf 16040911023)) (node (lf 3359063) (lf 1153055657374416952) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221601413) (lf 16644333584) (lf 13221601413) (lf 13221601413)) (node (lf 93696104730989123407855638) (lf 16644669516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321749) (lf 137998104690700) (lf 6510321749) (lf 6510321749)) (node (lf 13798732086116386390102) (lf 140748494503956) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1204243) (lf 954863182198366262) (lf 1204243) (lf 1204243)) (node (lf 4362592303) (lf 136353132675112) (lf 4362592303) (lf 4362592303)) (node (lf 15906676901) (lf 138001058758712) (lf 15906676901) (lf 15906676901)) (node (lf 69826975227967) (lf 9002839860469435924516) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 56628540153895) (lf 819750793317302288) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912455598217) (lf 9297978767246163886132) (lf 114912455598217) (lf 114912455598217)) (node (lf 110016824868412175078228012) (lf 6789140484234552836104) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3260711) (lf 1062950678941237304) (lf 3260711) (lf 3260711))) (node (node (lf 61026049810471) (lf 11543248940) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174948557) (lf 16643784768) (lf 16174948557) (lf 16174948557)) (node (lf 141303419363505) (lf 747675606019375118) (lf 141303419363505) (lf 141303419363505)) (node (lf 3539297) (lf 1098992666073038928) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11208417415) (lf 548928) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651826838) (lf 16912449632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827031) (lf 1130537656418992142) (lf 1827031) (lf 1827031)) (node (lf 140204310323383) (lf 1098992666072973332) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12282159251) (lf 1080976071694614604) (lf 12282159251) (lf 12282159251)) (node (lf 614467) (lf 139654620758056) (lf 614467) (lf 614467)) (node (lf 16577847527) (lf 1130531062167699512) (lf 16577847527) (lf 16577847527)) (node (lf 141304224751857) (lf 1153035864822644772) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 57727112241189) (lf 918834384642424848) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551661581) (lf 918833286473154612) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 1098975075229401096) (lf 139104127393965) (lf 139104127393965)) (node (lf 3178809) (lf 129754184122456) (lf 3178809) (lf 3178809))) (node (node (lf 8781505959783715651750) (lf 117659421818926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 64327403610133) (lf 1135017065582428232) (lf 64327403610133) (lf 64327403610133)) (node (lf 9445818464106941382832) (lf 6125057700878335901710) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3309933) (lf 1153055660864077932) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 548871) (lf 3277175) (lf 548871) (lf 548871)) (node (lf 64324987412517) (lf 116560447045686) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553951382) (lf 1144050659156279382) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13724936101521842143284) (lf 936845489046421518) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 9597722763) (lf 100066497314856) (lf 9597722763) (lf 9597722763)) (node (lf 1007679) (lf 900818886352863272) (lf 1007679) (lf 1007679)) (node (lf 1892581) (lf 1130531059885998102) (lf 1892581) (lf 1892581)) (node (lf 1121531563521933496) (lf 1153022669743390742) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 352291) (lf 327696) (lf 352291) (lf 352291)) (node (lf 1761481) (lf 954857685445673004) (lf 1761481) (lf 1761481)) (node (lf 132506789388489) (lf 140754334384208) (lf 132506789388489) (lf 132506789388489)) (node (lf 3293449) (lf 1062946280223637542) (lf 3293449) (lf 3293449))) (node (node (lf 59926403964965) (lf 1135019264605519888) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854107422429315212) (lf 900819987475267638) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192090799) (lf 1153051256106614792) (lf 132507192090799) (lf 132507192090799)) (node (lf 3293509) (lf 9002947957855609290808) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483101701) (lf 10939293712) (lf 2483101701) (lf 2483101701)) (node (lf 1098981675520925874) (lf 112163608428616) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1827037) (lf 96766151057416) (lf 1827037) (lf 1827037)) (node (lf 134705544077493) (lf 9076870019049658892302) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 25839664226315) (lf 98966985769012) (lf 25839664226315) (lf 25839664226315)) (node (lf 8389140541) (lf 138546787123240) (lf 8389140541) (lf 8389140541)) (node (lf 7852630117) (lf 140754334023716) (lf 7852630117) (lf 7852630117)) (node (lf 114852565098911132447113276) (lf 936845490522816548) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274414894044026257412) (lf 4295294992) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57730333810761) (lf 7896125293534955274286) (lf 57730333810761) (lf 57730333810761)) (node (lf 9224444023324234301610) (lf 1130537662861443182) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227927) (lf 9076734924254977064998) (lf 3227927) (lf 3227927))) (node (node (lf 130304812916909) (lf 13422362664) (lf 130304812916909) (lf 130304812916909)) (node (lf 53331750395977) (lf 954875276826345536) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946281) (lf 96766419206156) (lf 62129856946281) (lf 62129856946281)) (node (lf 3293529) (lf 9002947964452679057476) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1006706695) (lf 139646432993296) (lf 1006706695) (lf 1006706695)) (node (lf 135802505339063) (lf 14227865684) (lf 135802505339063) (lf 135802505339063)) (node (lf 8389369941) (lf 137998105247756) (lf 8389369941) (lf 8389369941)) (node (lf 136905775538391) (lf 114361021104148) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14161436819) (lf 10939531328) (lf 14161436819) (lf 14161436819)) (node (lf 8523341871) (lf 1080980466318344232) (lf 8523341871) (lf 8523341871)) (node (lf 9003074085041038983332) (lf 11812167768) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304358953199) (lf 882795692824231972) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88859811084653856798556166) (lf 954858784151683088) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679563) (lf 1080962874132135988) (lf 1679563) (lf 1679563)) (node (lf 139104127639757) (lf 1153011673687425032) (lf 139104127639757) (lf 139104127639757)) (node (lf 3375405) (lf 936856486444400708) (lf 3375405) (lf 3375405))) (node (node (lf 11142328850567594852366) (lf 117659287601196) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728595) (lf 7822338331533634011208) (lf 1728595) (lf 1728595)) (node (lf 132507057856689) (lf 1071934784021889038) (lf 132507057856689) (lf 132507057856689)) (node (lf 3309923) (lf 1153049061915164752) (lf 3309923) (lf 3309923)))) (node (node (node (lf 22541129293831) (lf 14228414548) (lf 22541129293831) (lf 22541129293831)) (node (lf 31339772813353) (lf 139654083887216) (lf 31339772813353) (lf 31339772813353)) (node (lf 12986944728738600517712) (lf 137999849668628) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372063017957968363702) (lf 140753863868436) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14429905047) (lf 1144026463994478659) (lf 14429905047) (lf 14429905047)) (node (lf 97926681115943860034904130) (lf 7527082324569524437036) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577781927) (lf 1130538758749208632) (lf 16577781927) (lf 16577781927)) (node (lf 141304291852528) (lf 1107975676206186532) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 31338833158153) (lf 116553870213136) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827939109294114947084) (lf 1117009267900710964) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368015970476) (lf 9002839845076273135624) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3359035) (lf 17181311064) (lf 3359035) (lf 3359035))) (node (node (lf 8781505959233624260750) (lf 138550143057966) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206597) (lf 1144050658216755272) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577896691) (lf 7674584203072756809742) (lf 16577896691) (lf 16577896691)) (lf 3260783)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 64325255864341) (lf 16644489270) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287332425) (lf 138555109113952) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664576213) (lf 1071953477867782158) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 909820592747806859) (lf 10939531304) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1548467) (lf 900819985864507432) (lf 1548467) (lf 1548467)) (node (lf 1925351) (lf 140754333909014) (lf 1925351) (lf 1925351)) (node (lf 1024123) (lf 140747555405846) (lf 1024123) (lf 1024123))) (node (node (lf 1400995) (lf 12214255632) (lf 1400995) (lf 1400995)) (node (lf 14430052487) (lf 9298122878036193493036) (lf 14430052487) (lf 14430052487)) (node (lf 1117024664621465828) (lf 138005084799064) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162383) (lf 7674674288259443916838) (lf 3162383) (lf 3162383))) (node (node (lf 11068532865973856059428) (lf 1135023662652096528) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1827025) (lf 954863183003811894) (lf 1827025) (lf 1827025)) (node (lf 17114734831) (lf 738667307118788620) (lf 17114734831) (lf 17114734831)) (node (lf 3457357) (lf 140749837107256) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630618117) (lf 94568939094032) (lf 4630618117) (lf 4630618117)) (node (lf 1499191) (lf 131954818023496) (lf 1499191) (lf 1499191)) (node (lf 1827027) (lf 1130517864806744072) (lf 1827027) (lf 1827027)) (node (lf 9150688575524852891828) (lf 828752495148040212) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 11745222791) (lf 98962489376803) (lf 11745222791) (lf 11745222791)) (node (lf 12685058221) (lf 109957605818408) (lf 12685058221) (lf 12685058221)) (node (lf 7852564517) (lf 1130517866820010022) (lf 7852564517) (lf 7852564517)) (node (lf 139104664527037) (lf 1071953479344177188) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 125906229436549) (lf 117653515862032) (lf 125906229436549) (lf 125906229436549)) (node (lf 12101532535098593321028) (lf 136351119573038) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 68727060930661) (lf 140754334679156) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178789) (lf 1153049059096592422) (lf 3178789) (lf 3178789))) (node (node (lf 130303739076749) (lf 786472) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395921) (lf 116554675683392) (lf 53331750395921) (lf 53331750395921)) (node (lf 1657386792662171752) (lf 1153022669072302092) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3490139) (lf 140750642413636) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2617368583) (lf 11543273516) (lf 2617368583) (lf 2617368583)) (node (lf 135801968418983) (lf 139652204838996) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810645) (lf 137998238908430) (lf 1810645) (lf 1810645)) (node (lf 140204444672183) (lf 134152230699028) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1243039680132456466) (lf 139648916504640) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 139650796011694) (lf 136353803845672) (lf 139650796011694) (lf 139650796011694)) (node (lf 7047274535) (lf 138004682637422) (lf 7047274535) (lf 7047274535)) (node (lf 9445881521099734106334) (lf 9076680879959936892964) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 127005875364007) (lf 954862082686615568) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663115) (lf 7822320306140008218676) (lf 1663115) (lf 1663115)) (node (lf 132507057823949) (lf 8560036922513145774088) (lf 132507057823949) (lf 132507057823949)) (node (lf 3522861) (lf 114361021169744) (lf 3522861) (lf 3522861))) (node (node (lf 97318524477583) (lf 138550008840236) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916691) (lf 9298077857433082495048) (lf 14295916691) (lf 14295916691)) (node (lf 141303419314385) (lf 6124994650483552600078) (lf 141303419314385) (lf 141303419314385)) (node (lf 3228009) (lf 1099005860212703320) (lf 3228009) (lf 3228009)))) (node (node (node (lf 40134926016521) (lf 786467) (lf 40134926016521) (lf 40134926016521)) (node (lf 1405158271937331240) (lf 810742494416699432) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1585320401457315920) (lf 138001057775636) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 136905775554793) (lf 7231862349700968775702) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237129) (lf 136353669611587) (lf 1237129) (lf 1237129)) (node (lf 97926681115943859833552900) (lf 819749694476828716) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 57731139051561) (lf 1130531062973005892) (lf 57731139051561) (lf 57731139051561)) (node (lf 3195139) (lf 9076843009546522525732) (lf 3195139) (lf 3195139))) (node (node (lf 10920940896786378440740) (lf 16643522576) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 112713566560397) (lf 1080962874132398132) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574827) (lf 8560172030501967134728) (lf 69826572574827) (lf 69826572574827)) (node (lf 3350935) (lf 1108015262517346412) (lf 3350935) (lf 3350935))) (node (node (lf 131953275027628) (lf 109963242962996) (lf 131953275027628) (lf 131953275027628)) (node (lf 1098999269653364932) (lf 1117009269511323724) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880243) (lf 1153011674090078222) (lf 16577880243) (lf 16577880243)) (lf 3408241)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 134702591025331) (lf 13690830912) (lf 134702591025331) (lf 134702591025331)) (node (lf 1549291054346977352) (lf 138005084799003) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 139104933028053) (lf 7674728318260832927758) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 81000834017446539126980612) (lf 94568939257900) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1564843) (lf 136351656099880) (lf 1564843) (lf 1564843)) (node (lf 1925283) (lf 1130511269615927332) (lf 1925283) (lf 1925283)) (node (lf 2056435) (lf 7231871364596804927524) (lf 2056435) (lf 2056435))) (node (node (lf 24741763391493) (lf 14227767312) (lf 24741763391493) (lf 24741763391493)) (node (lf 126458200129670) (lf 1135001672419639340) (lf 126458200129670) (lf 126458200129670)) (node (lf 1117024664621449416) (lf 1130534363923857512) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3457297) (lf 1153022670817132582) (lf 3457297) (lf 3457297))) (node (node (lf 97318390292645) (lf 16643784720) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730767) (lf 1135007169977778230) (lf 16040730767) (lf 16040730767)) (node (lf 140203773485231) (lf 7674584201973245181964) (lf 140203773485231) (lf 140203773485231)) (node (lf 3244369) (lf 9076861034940148318264) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9463472261) (lf 10939269136) (lf 9463472261) (lf 9463472261)) (node (lf 65424633258023) (lf 116561923440716) (lf 65424633258023) (lf 65424633258023)) (node (lf 2056403) (lf 1130534357481406472) (lf 2056403) (lf 2056403)) (node (lf 69826975260759) (lf 1044925280483049492) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 44531361898505) (lf 136351522775092) (lf 44531361898505) (lf 44531361898505)) (node (lf 16980091053) (lf 1144024264971190312) (lf 16980091053) (lf 16980091053)) (node (lf 15638241477) (lf 1130534359494672422) (lf 15638241477) (lf 15638241477)) (node (lf 9445872513899808129212) (lf 7231952429390097743908) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1026919682161262724) (lf 918828887084204048) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638077641) (lf 7822239241346715402292) (lf 15638077641) (lf 15638077641)) (node (lf 68726792233005) (lf 96766150213640) (lf 68726792233005) (lf 68726792233005)) (node (lf 3326245) (lf 882806693846089784) (lf 3326245) (lf 3326245))) (node (node (lf 8707709976289488486540) (lf 17046683688) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843385361) (lf 1080981565829988416) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419363565) (lf 9003074034455920082956) (lf 141303419363565) (lf 141303419363565)) (node (lf 3408225) (lf 1153055658179723332) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122439) (lf 12080144436) (lf 1122439) (lf 1122439)) (node (lf 7010591510958326464662) (lf 138552827412566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 1130517865209397262) (lf 1826911) (lf 1826911)) (node (lf 140204310421719) (lf 1098979471933243412) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 47832446984199) (lf 954875276826345539) (lf 47832446984199) (lf 47832446984199)) (node (lf 175926223028284) (lf 139646433230888) (lf 175926223028284) (lf 175926223028284)) (node (lf 16040927463) (lf 17181925552) (lf 16040927463) (lf 16040927463)) (node (lf 9408965512754617893054) (lf 8707800041680603316260) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1035927981061849222) (lf 1135006070465789968) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162629) (lf 1117002670830846004) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057627309) (lf 936845488643768328) (lf 132507057627309) (lf 132507057627309)) (node (lf 3424565) (lf 1098992670099800144) (lf 3424565) (lf 3424565))) (node (node (lf 96218744414351) (lf 11677466670) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 1117010368754532424) (lf 1744981) (lf 1744981)) (node (lf 9445818464107210014928) (lf 675618015336906766) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3178861) (lf 9076861061328427384936) (lf 3178861) (lf 3178861)))) (node (node (node (lf 9740205152082650513412) (lf 16107044931) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16711622837) (lf 954857684640038952) (lf 16711622837) (lf 16711622837)) (node (lf 942181) (lf 138004279394324) (lf 942181) (lf 942181)) (node (lf 136905775456441) (lf 8781388851895389683734) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12349259912) (lf 136353804476502) (lf 12349259912) (lf 12349259912)) (node (lf 125908377215173) (lf 900814488306450476) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807456308923179341512744) (lf 1130538759554515012) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3318163) (lf 9076870031144286797860) (lf 3318163) (lf 3318163))) (node (node (lf 7181033515) (lf 1080973869248479248) (lf 7181033515) (lf 7181033515)) (node (lf 130306155323533) (lf 900819985864589366) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438291503) (lf 9002947931467330224136) (lf 69826438291503) (lf 69826438291503)) (node (lf 3473729) (lf 140753998577782) (lf 3473729) (lf 3473729))) (node (node (lf 3691421747) (lf 12080382004) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856315822162) (lf 1080976068271931468) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 68727329415253) (lf 7674593210272011567118) (lf 68727329415253) (lf 68727329415253)) (lf 3195253))))) (node (node (node (node (node (lf 286725) (lf 3162487) (lf 286725) (lf 286725)) (node (lf 16308953267) (lf 12214337590) (lf 16308953267) (lf 16308953267)) (node (lf 14967038103) (lf 136353669709908) (lf 14967038103) (lf 14967038103)) (node (lf 13724936101522781798452) (lf 9076545759876487626766) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 109960357789828) (lf 17046986878) (lf 109960357789828) (lf 109960357789828)) (node (lf 1007677) (lf 900815587817930792) (lf 1007677) (lf 1007677)) (node (lf 942187) (lf 1130494776001740822) (lf 942187) (lf 942187)) (node (lf 1153058410315284712) (lf 96767090294806) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1335331) (lf 139646433230915) (lf 1335331) (lf 1335331)) (node (lf 1026932878649892996) (lf 7822338316140471222316) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 132506789404873) (lf 1130534362313244752) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178761) (lf 936845490657034278) (lf 3178761) (lf 3178761))) (node (node (lf 15772016811) (lf 112156629106704) (lf 15772016811) (lf 15772016811)) (node (lf 8117504253868195217548) (lf 1135007169977516086) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503584177088541540398) (lf 9003056017858387312648) (lf 13503584177088541540398) (lf 13503584177088541540398)) (node (lf 3195205) (lf 1153029269094957112) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 134702859460773) (lf 2031680) (lf 134702859460773) (lf 134702859460773)) (node (lf 778315) (lf 1130493675550572552) (lf 778315) (lf 778315)) (node (lf 139104664461525) (lf 1107963581578280974) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13758734477) (lf 95668451147822) (lf 13758734477) (lf 13758734477)) (node (lf 1126004373065187498) (lf 6442975272) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 7852597349) (lf 1130534359360454692) (lf 7852597349) (lf 7852597349)) (node (lf 14020088513050675347516) (lf 1153012775078117412) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88255274414894044227608610) (lf 16912449552) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57730333745221) (lf 819750796135940142) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726059) (lf 1130537662727225452) (lf 15906726059) (lf 15906726059)) (node (lf 3293461) (lf 8707800042780114944038) (lf 3293461) (lf 3293461))) (node (node (lf 97318390243469) (lf 11543085096) (lf 97318390243469) (lf 97318390243469)) (node (lf 1958031) (lf 136352864206912) (lf 1958031) (lf 1958031)) (node (lf 17114718383) (lf 828759097855115276) (lf 17114718383) (lf 17114718383)) (node (lf 3178841) (lf 936856480538820676) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221798021) (lf 16643547152) (lf 13221798021) (lf 13221798021)) (node (lf 101717107957927) (lf 138552156323916) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321741) (lf 138000521592844) (lf 6510321741) (lf 6510321741)) (node (lf 13798732086116386390070) (lf 96768163627028) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1543675923) (lf 100066497658934) (lf 1543675923) (lf 1543675923)) (node (lf 8523358271) (lf 1135019264605519912) (lf 8523358271) (lf 8523358271)) (node (lf 16443547845) (lf 138001864065092) (lf 16443547845) (lf 16443547845)) (node (lf 14093884496544902529086) (lf 9076626836764408348708) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 30239724199943) (lf 95661806960656) (lf 30239724199943) (lf 30239724199943)) (node (lf 128106595131529) (lf 900818886352961588) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091627) (lf 7674584199774221926408) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309863) (lf 1071957878195994680) (lf 3309863) (lf 3309863))) (node (node (lf 61026049777679) (lf 109962706092076) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948553) (lf 138546787385408) (lf 16174948553) (lf 16174948553)) (node (lf 132507191877809) (lf 96766552866830) (lf 132507191877809) (lf 132507191877809)) (node (lf 3162467) (lf 1107999865461997648) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1237127) (lf 13422362691) (lf 1237127) (lf 1237127)) (node (lf 9076653868811560468630) (lf 17046683744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587351) (lf 1130538755930636302) (lf 17114587351) (lf 17114587351)) (node (lf 140204310192311) (lf 140751447654420) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14429642899) (lf 136353133387852) (lf 14429642899) (lf 14429642899)) (node (lf 680003) (lf 783720897457799212) (lf 680003) (lf 680003)) (node (lf 1958119) (lf 1130533261190987832) (lf 1958119) (lf 1958119)) (node (lf 1157564759124410608) (lf 1044925280483475492) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 31338833174537) (lf 100062001020944) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939109294114947140) (lf 8855355988668131672116) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007368016167116) (lf 140749300629512) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3211577) (lf 130853695766616) (lf 3211577) (lf 3211577))) (node (node (lf 8781442908838841073806) (lf 11677728814) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 64327135043605) (lf 1144024264971386952) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818463007429755056) (lf 792723703900438542) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3162479) (lf 1153056760375722092) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309943) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64324987412501) (lf 117659958689846) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287348821) (lf 136355548889184) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104933028083) (lf 96766553423886) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11476770955) (lf 10939269160) (lf 11476770955) (lf 11476770955)) (node (lf 417835) (lf 954862082686615592) (lf 417835) (lf 417835)) (node (lf 1925349) (lf 1130533258909286422) (lf 1925349) (lf 1925349)) (node (lf 1153058410315186360) (lf 1153029266813255702) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 417827) (lf 11543085072) (lf 417827) (lf 417827)) (node (lf 1892553) (lf 8855392013067104190508) (lf 1892553) (lf 1892553)) (node (lf 136904835899593) (lf 138004279394392) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326217) (lf 1098975077242667046) (lf 3326217) (lf 3326217))) (node (node (lf 59926403964941) (lf 1144026463994478608) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898083468) (lf 1117002670965063734) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203907735783) (lf 1153052355618258952) (lf 140203907735783) (lf 140203907735783)) (node (lf 3342661) (lf 1153035866164822072) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630585349) (lf 131952334995523) (lf 4630585349) (lf 4630585349)) (node (lf 1098979476296319140) (lf 116561655005256) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1810643) (lf 138000521560072) (lf 1810643) (lf 1810643)) (node (lf 9298276040563618513108) (lf 738672804676943892) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9961448974183116652550) (lf 900818892459933748) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4094074925) (lf 918844280247222312) (lf 4094074925) (lf 4094074925)) (node (lf 7315693637) (lf 138000521805862) (lf 7315693637) (lf 7315693637)) (node (lf 141304224719085) (lf 96768029818916) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 99517413499013) (lf 109955994943504) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852041) (lf 918829987938271278) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941613) (lf 1130538762373087342) (lf 1941613) (lf 1941613)) (node (lf 3277079) (lf 1153035864956862502) (lf 3277079) (lf 3277079))) (node (node (lf 130304007577741) (lf 13690830888) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843418185) (lf 112156629106752) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946257) (lf 1098975075497836556) (lf 62129856946257) (lf 62129856946257)) (node (lf 3342681) (lf 1153035866970128452) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1543577607) (lf 1335336) (lf 1543577607) (lf 1543577607)) (node (lf 101717107859607) (lf 131955623329876) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369933) (lf 1130531059214909452) (lf 8389369933) (lf 8389369933)) (node (lf 136905775538359) (lf 11811880980) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 115460667523219) (lf 131952334995520) (lf 115460667523219) (lf 115460667523219)) (node (lf 12819292335) (lf 1135023662652096552) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 16845766744) (lf 1892455) (lf 1892455)) (node (lf 141304358953151) (lf 8560172045895129923620) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88859811120682653817520134) (lf 95663954444304) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15772262603) (lf 136351521964084) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 792724803009429512) (lf 139104127639725) (lf 139104127639725)) (node (lf 3391789) (lf 107763951403076) (lf 3391789) (lf 3391789))) (node (node (lf 97318524510375) (lf 11543511084) (lf 97318524510375) (lf 97318524510375)) (node (lf 5839167571) (lf 918844281589432392) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347153) (lf 1098956382188765198) (lf 141303419347153) (lf 141303419347153)) (node (lf 3342691) (lf 9076861048134287851600) (lf 3342691) (lf 3342691)))) (node (node (node (lf 40133315338247) (lf 14227767363) (lf 40133315338247) (lf 40133315338247)) (node (lf 35737953558569) (lf 16913465468) (lf 35737953558569) (lf 35737953558569)) (node (lf 12986944728738600517712) (lf 11811381268) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9150697582724241866934) (lf 6125057705276382412822) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 118209782145171) (lf 963886874261880899) (lf 118209782145171) (lf 118209782145171)) (node (lf 97926090784102505085681668) (lf 810742497369554988) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892519) (lf 140754334187576) (lf 1892519) (lf 1892519)) (node (lf 141304157634800) (lf 140748494929956) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 57728185999397) (lf 117653516058640) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939109294114897932) (lf 9298113875234985246772) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298226494919463764140) (lf 1153022668803866632) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3391803) (lf 1099005864239333480) (lf 3391803) (lf 3391803))) (node (node (lf 132503030849709) (lf 139649654702126) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098999269653364932) (lf 9372081006510169096264) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662547) (lf 738668410120208398) (lf 16443662547) (lf 16443662547)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 64324987297813) (lf 138550679928886) (lf 64324987297813) (lf 64324987297813)) (node (lf 12691792317210438565960) (lf 137997836312584) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 139104664576181) (lf 140749300678670) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1155085) (lf 131948911853603) (lf 1155085) (lf 1155085)) (node (lf 1548459) (lf 963870381587218472) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 1130494776941264932) (lf 1990887) (lf 1990887)) (node (lf 1040507) (lf 9076861016248450646038) (lf 1040507) (lf 1040507))) (node (node (lf 1466531) (lf 524304) (lf 1466531) (lf 1466531)) (node (lf 1892567) (lf 9371909854331165917228) (lf 1892567) (lf 1892567)) (node (lf 1080992019110461640) (lf 138005219033176) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3211535) (lf 828753596807315494) (lf 3211535) (lf 3211535))) (node (node (lf 11068532857727317475340) (lf 1144030862041055248) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1958097) (lf 1117009268034928694) (lf 1958097) (lf 1958097)) (node (lf 140203907735727) (lf 6125057699778824273932) (lf 140203907735727) (lf 140203907735727)) (node (lf 3490125) (lf 9003056044246666379320) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483200005) (lf 94562496643088) (lf 2483200005) (lf 2483200005)) (node (lf 31339772698647) (lf 16644636744) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827019) (lf 137997836812296) (lf 1827019) (lf 1827019)) (node (lf 9298262528114529304756) (lf 882795691481792532) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 95667109314694) (lf 98966986031156) (lf 95667109314694) (lf 95667109314694)) (node (lf 1548469) (lf 1080973869248479272) (lf 1548469) (lf 1548469)) (node (lf 6778560549) (lf 137999850078246) (lf 6778560549) (lf 6778560549)) (node (lf 9445872513900345131228) (lf 1098975077108449316) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 810742502000967812) (lf 6442778640) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14027399365) (lf 1135002771931267118) (lf 14027399365) (lf 14027399365)) (node (lf 68727060930637) (lf 140754334695542) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195173) (lf 9076861025044543668262) (lf 3195173) (lf 3195173))) (node (node (lf 6936768500368374268044) (lf 16107044904) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843418129) (lf 1080980466318344256) (lf 62127843418129) (lf 62127843418129)) (node (lf 1657386792662171728) (lf 882782498684698636) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3539291) (lf 1153049061109858372) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2617434119) (lf 11678277678) (lf 2617434119) (lf 2617434119)) (node (lf 105015642742935) (lf 14362083414) (lf 105015642742935) (lf 105015642742935)) (node (lf 16980353229) (lf 1130493675953225742) (lf 16980353229) (lf 16980353229)) (node (lf 136905775440087) (lf 17181310996) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10182981059645083369476) (lf 136352864952392) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1441187619047702584) (lf 131948912312360) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986864231) (lf 138005085290612) (lf 7986864231) (lf 7986864231)) (node (lf 9445881521099734106302) (lf 1153029267752779812) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 127005338427527) (lf 963869282075574288) (lf 127005338427527) (lf 127005338427527)) (node (lf 1679437) (lf 7896107282434980642868) (lf 1679437) (lf 1679437)) (node (lf 132507057823917) (lf 1153012773199069192) (lf 132507057823917) (lf 132507057823917)) (node (lf 3359023) (lf 1044949474571255888) (lf 3359023) (lf 3359023))) (node (node (lf 131403519221927) (lf 139649520484396) (lf 131403519221927) (lf 131403519221927)) (node (lf 16309215443) (lf 7896161336625625464904) (lf 16309215443) (lf 16309215443)) (node (lf 141303419314353) (lf 792716007318929422) (lf 141303419314353) (lf 141303419314353)) (node (lf 3260777) (lf 1108015258624950360) (lf 3260777) (lf 3260777)))) (node (node (node (lf 9740061023700435124228) (lf 1335392) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12416639157) (lf 94562295316520) (lf 12416639157) (lf 12416639157)) (node (lf 1585320401323098192) (lf 138001863180308) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 136905775554745) (lf 7674584207470803320854) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1515671) (lf 1144030864524427348) (lf 1515671) (lf 1515671)) (node (lf 117111747322053) (lf 819749696624312364) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129453998121) (lf 1130533261996294212) (lf 62129453998121) (lf 62129453998121)) (node (lf 3219847) (lf 1153049058962374692) (lf 3219847) (lf 3219847))) (node (node (lf 1400875) (lf 138546787123216) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 136351522226228) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826572574823) (lf 1153029265873731592) (lf 69826572574823) (lf 69826572574823)) (node (lf 3375425) (lf 140753327489132) (lf 3375425) (lf 3375425))) (node (node (lf 16107577518) (lf 112162266251316) (lf 16107577518) (lf 16107577518)) (node (lf 134155184283844) (lf 9298113888429124780108) (lf 134155184283844) (lf 134155184283844)) (node (lf 16309182643) (lf 792724803412082702) (lf 16309182643) (lf 16309182643)) (lf 3457393)))) (node (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 134702322573477) (lf 14227767360) (lf 134702322573477) (lf 134702322573477)) (node (lf 1549291054346960968) (lf 1130480481410842632) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 139104933028021) (lf 936826793724870670) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11610988683) (lf 94568939520044) (lf 11610988683) (lf 11610988683)) (node (lf 2056383) (lf 1135007169977434152) (lf 2056383) (lf 2056383)) (node (lf 1990819) (lf 1130517866685792292) (lf 1990819) (lf 1990819)) (node (lf 2056427) (lf 7674593222366639472676) (lf 2056427) (lf 2056427))) (node (node (lf 55528357437477) (lf 14362001424) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646665) (lf 1144008871808598060) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 1130537662458789992) (lf 7449976939) (lf 7449976939)) (node (lf 3522833) (lf 7674728331454972461094) (lf 3522833) (lf 3522833))) (node (node (lf 97318390292621) (lf 138546787385360) (lf 97318390292621) (lf 97318390292621)) (node (lf 1958091) (lf 1144014369366736950) (lf 1958091) (lf 1958091)) (node (lf 16040943791) (lf 738667310608580620) (lf 16040943791) (lf 16040943791)) (node (lf 3391829) (lf 1153051259327840312) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074084997) (lf 109962102112272) (lf 11074084997) (lf 11074084997)) (node (lf 65425170161703) (lf 117661435084876) (lf 65425170161703) (lf 65425170161703)) (node (lf 2056395) (lf 1130537656016338952) (lf 2056395) (lf 2056395)) (node (lf 69826975260727) (lf 1062939679260966932) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 44531361882121) (lf 136351521988660) (lf 44531361882121) (lf 44531361882121)) (node (lf 2072765) (lf 954875276826345512) (lf 2072765) (lf 2072765)) (node (lf 15638241445) (lf 1130537658029604902) (lf 15638241445) (lf 15638241445)) (node (lf 9335178535360133824700) (lf 7674674287159932289060) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8412526040113556504708) (lf 94564442800144) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399305) (lf 7896026217641687826484) (lf 14027399305) (lf 14027399305)) (node (lf 110016824881924623630630988) (lf 1153003977105915912) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3162407) (lf 936849889374634040) (lf 3162407) (lf 3162407))) (node (node (lf 8707709974640019669132) (lf 95669054717996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192721) (lf 136353803845696) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419363561) (lf 9076861010750892507148) (lf 141303419363561) (lf 141303419363561)) (node (lf 3473761) (lf 1044949469739286608) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10134610055) (lf 12215148598) (lf 10134610055) (lf 10134610055)) (node (lf 9076653869361651925158) (lf 139652339056726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338135) (lf 137998239465486) (lf 6510338135) (lf 6510338135)) (node (lf 140204310421687) (lf 140749836845076) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1252030384766599174) (lf 963882476215304227) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 175926223028280) (lf 136355548889128) (lf 175926223028280) (lf 175926223028280)) (node (lf 16577798375) (lf 1130511270958104632) (lf 16577798375) (lf 16577798375)) (node (lf 141304359002361) (lf 8781587017975575740452) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 8486322024707295297670) (lf 1144013269854748688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 9298059832039456702516) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590605) (lf 96766150770696) (lf 139104127590605) (lf 139104127590605)) (node (lf 3522869) (lf 1107999869354557520) (lf 3522869) (lf 3522869))) (node (node (lf 131403384971431) (lf 109962840309806) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133264076821) (lf 9371909869724328706120) (lf 51133264076821) (lf 51133264076821)) (node (lf 9445818464107210014896) (lf 8559964868217642598414) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 3195245) (lf 1153055660595642472) (lf 3195245) (lf 3195245)))) (node (node (node (lf 9740205152083120300038) (lf 2031779) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 136351858475188) (lf 94564442800168) (lf 136351858475188) (lf 136351858475188)) (node (lf 827459) (lf 138004547862548) (lf 827459) (lf 827459)) (node (lf 141303956283625) (lf 9076536757075279380502) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1548429) (lf 1144031964036055126) (lf 1548429) (lf 1548429)) (node (lf 125908377247941) (lf 94564442964012) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282128667113555558440) (lf 140754334285892) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3350935) (lf 1153052357497307172) (lf 3350935) (lf 3350935))) (node (node (lf 11745468587) (lf 136352864206864) (lf 11745468587) (lf 11745468587)) (node (lf 130306960629957) (lf 918834384642506806) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503584177088541573222) (lf 1153035862943596552) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3506497) (lf 7674728341350577111096) (lf 3506497) (lf 3506497))) (node (node (lf 12282405043) (lf 131953475846196) (lf 12282405043) (lf 12282405043)) (node (lf 12617996333166656897046) (lf 136353132838988) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 68727329415221) (lf 747675609374965774) (lf 68727329415221) (lf 68727329415221)) (lf 3228021))))))
set_option maxRecDepth 524288 in
private def p34350 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x384c026804b20e6094c1cc84ef01da0c741e3833718b641a415d81f898ab044c0ae46b589de044c02586b502b51cf625b800d00020f8c10882f3207e09ca35ac4ef0096385418e833d078e0f0c1cb83911c260e6482d825304b60ba4036806f012e0134035804b001a00040728dd11b9612a435a84d309fe38946e687d307c61bdc3c382f28d6b1cf435a8c5f1bde31548344dcb839e044c630809520d200940248c55834a07e235ac4d7001a0004254901f0e7a13fc1b287d30dee1e1c17983e307c231546e18dcb1b9e41a40d484c50d6a15c26e8ce291c4e38b48358dd09c2b384c18680ed20dd1b7634d86dc9c2713bc081806d00de013402583991c26382c19b831d01da2a52709c04d00de01b4277804b1c26385418e4e13861a384a831c7ef0ed1040e05f8103046a013c028804d0096418c7428e831bb64102831c235009e014402690731ba941560888047004940961e88440844f087c11382a69e5b0c2c1e183088de708443794e0381ae1c8c3b346f38016000426884ab20f1040e8128235017e01b40378051009a012c08190410de63c7c6fe8cb5016e0e841d280f70026007c7248f151e4603cc1fc840b08060c34220875f0612131c25e868d15711bce11a904120c60e646fd8c59072a0e4419b823501ee421418e84eb09c21bcc22080cb01e51bce83d85db2105040e83f9025046a02fc028804d0096380c7838dfd196a07640e883a1074a040c02880bf009a41fc8128e031bfa01bc03681c31e3e392407b8f151e463c1c0ed8f29074a0e8465a83f90816100c1868f2d08821d7c82a8f270de63c9425e908788b20c0a82ac4c306fe0c0a703c4c306fe0c2a3afc3dd07da1d7c10a8f2a9c07070c036806f00a201340259055073237ec19b8391072e0e547029085063a13ac2708e071c021bcc70183790ba60f2a842c33718b203dc2058403088241ec2ed85d921071a3c55c508188a2110283fc23520e51d7e00480010ebd1c8e40b87228fcf20543f348038dfa200a83ec391072a100c220507b86ee0f2a83cc4ff025641de39b87d28f8f132c02383068de7135c006800b094a16b428f84ff0fa21bcc3e387e7091618fc2c050718f721e3281dc5d903ed409681d8235017e013c028804b204a41c48208e82a0e302fc0378051009a012c8208dfd1e46392405b801f01e60fe48135025846a40ec8124dd587323752812d02520e1418622d8440a04f0f8c004800120c11d7e06b875f08351cde40b8736a04b01b40378051009a012c8208399072e37fc6e28e0507c6409470085d9067a409a83ac3f9083541c6028804d0096418e8209055873237da81dc235017e013c028804d0096418c82d8ddb073241546ea473d89a212a40058001207613fc04c87db02521bfe37f873ca0b7418c82d9071017e01b40378051009a012c004800120e637f47248f2303b60f8c79490251e4a138418e83f920c141ce0259054a0e302fc028804d00960c3482a8dfd196a07640e883a50742040e07980c901960a9c0818440a0b7418c82d906f80da01bc028804d00960e641cb90551b8a37fc70283e3204a38042ec902789c20c741fc902706ae0f2a836c0950049416e831809700da01bc028804d00960e441cc8397072a0c3419e80f30192032c82d8433020641a46e28dff1c023814835c3e3204941a60e981cf054d418e05f906320cf014402590551e0d418e8338e12a07340e41795025801a00048314e1380de0144026804b073237dc7078dc709de0f8c18e83f9204e0d5c1b283cb1c2640942e58e10a0cf01b4037804d1c2b00340008399072e0cf47078dc71c2238541f190638952134483150658952418e27f901b05e5418620d905f8f52205c39180d28f571fbc3d5505d842a2db2812c4a9001a000481282f2a0b7110482cc2990209376e6ed81d51d05415e27384ef03c941560899032a09b0e648265053803e03ca828c10508660a9a827c3991bad41361cb81e8a03f134c80f504b8226057a824c17f03d1411e22883f0a08b40bc23950438d3611a42d386daa083044c277815ea07f1e1c40b8766a07b14bc0ca471390161c4a81dc4d1203d0fde22a83f6a073035c3c590218fde1c923f0c80b0fc11d7e81087228e0b1c143af50378d321af281ac8170f0d40ce277815ca0631f8440587888f4b20a43d2474f903a1d3a817cfef0f7940b637086e3179540ae3c687b90e7540a622b838ca04f003400082ef204b106c811c7872043205c3d44477891611dc3c246d78d361b5a80fc00d000212a4178901d89fe406e3c388170fa540662f783daa02f122c23b87dca02b148c2b447f78fee16da3aec75d1026207a28ec17f03c9146e28d848d0a39209e40d85390e021fd42dc47f7904e20a43f947038e061fda809c2a103d9404608a8117054d403e0bf81bca01b1cfc40a8784a0171a6415e85650d7d09161618244a0131c0c38e80c0a00f3ffc16c475b903a1d6a7f8cff10b71401629c8198a00707fc800c17f056a0a9a7ffcfef0ef12c9616282c3164909160fe82449ffb1cd47fdc8150e7d3fe641582d90f031c143c04ff78de61f1c24547598ff21d623abc8290ead3fd61e883f29fe716dc3558ff18fea3fbe40e881a9fdb20a44134feb856a06e27f4c7d108ef20543e342e185ba0b7e41388290eed0a06170828105bd11d623b842108e9) (ReplayFast.packedGroup 6 0x43c617983e31c7143be19c897ea1db12ec31a50eb89c6175c28a50e989c62e22873c4e318a9406680c807ea1cb147c76f4ad584f62b52871c6791dc943860eb86f2a1bf082c13950dd86663b6286dc07d21b31c3c3ba87db09fd435e26a8237215a3cac86950d58356067c15350d3894a13fa868c02b1c71433e17184b3219b0f841794f2986763ca2865c06921930cec86250c787a21032862c041010d430e2f684c7094143061f182f2a17f013c070800500f942f6017807ca177090485650b98fb201f485bc7b90e190996275805d0639098e131829b04c942d601e9082a16712ec3418518a163014c045800e9c43042471050af8c5e080c2b850ad8216429a855c10b047205a40a78f2b0a011c664058718a153042c0b3814d1fe601f2853c4d500ae053a852c5ed0cee19ba851c10b018e08dc0a780e10e5f1d14119c7ef0e5d08be1198295045d40ce0349032a14311a42ca86d4a0870b4c821509f855a0aa41558af2a13b10cc21682d10db1426e32a806e8c73134c25385eb09f21f4440a88070c8d18ce0888043026d15c631c84910c6515b62b8848f0ad9426634a844f013237fc29e8199212f20843a8c7f90ea11d563c18754a12b132c09f50938a4616a2848c5ed0c61423e2f684c70c614236167825ca117130c1c18570a1133f0c7df85ad1f81421e3ba87da8253042401981910251421604680b6a1070234054507f8d361a64374507b8226204e276815e8ec7204c3b1507988aa0fca839c3d30bf141be40b87fc830304540c08024a0d708e40a75067803a1282832c6d10b51416e0ed81f6a09f1ce4400c7ef100140fe0ff82a6a03f044c27484a0a033053c7f9cffb0e0d3fa640b87089e573fec3e8481f99d6084464147a187d2207c40987a09e5301041844f2789421a742f984409e3f137428a4f1585221ddc414876c9d070424815812c90370b1416c470190361c043de84709c930ab43534e2d88921a92714c2e305e1389e11c8a949c4b042409446a78d2a1a9a352c6950d4917be34e85ee9c470b8c254832305e117be2f784409c430844255803702553876254832709fd386613987658e7e20543b24e1582fe024c05b4e138c561aea211c42308e1381622882f7070d380634d84670cce1b6235ac2c50d6918563138615094137fe159853d0d5537f6156844908be37ee239842385ba0dbe3e087c30efd0dae1b5842306dd37e634c84530c3a1afa6f1c44f0a6e3fca35ec4570d7937861a9869f08d2166c36d829d0a59377e34c86bb0d7a17b426084a09bbb044401f84c9044a04f237bc00f0dee1bd21b9c09106e602a26edc69b0c961b6421a85f89bb311cc3658dd59fda1eea6e7c2d30db9372625e83029b8b12fc28b4dc1895604a25c4c113049e0572037c2d10dad002e00580bf009e0144026804b00de3a147418ddb0e4f044c277815a8dfb1bf4393406f8016013c028804d00de375239ec6810dd901be037800b009e01341cc83971bc101be025811309de01bc0ad41038bb20cf428d406f8e7a0754005806d00de013c026907317123774128827b1bc6370455c84d7067a0cdc6ef8dd907c6040a5c4c00b0ebf01ac07e473d8016013c026904e8df70fac1f684408de7044c271815a83bb024c0ee80b68367192423e84fe820700340009064801706cc08180bf00da01bc028804d0df637146fe8f2301ee3c547248cb5012e012c3af83a1074e002c79284e1063a0ce478f873d07c63a7c0048111097e082c09e8139002600540ce81a5035202dc079852d03b21284064c207054d002e1d38f29196a012c379906b1d3e3c7c08880470996002c05b905503b207440648dcf054d002e1d38f2920d63c7c3798e9f0996011c08883a50742007c0498b8900160c3c3e3830908a20e2a5c4c4cb008e044465a81a9027e082c00483dd07ca381c79590190881002e7948cb51e4e14b4005475f9e4603dc78a8e49196a0fe4203840301da409c78f830d074211043af8b8907ca3cac26390869b8b06cc0268051073237fc07b8df91b8a01b4037804b1b920e5c7028dd11c021bcc8358de51bf6044419b804709960c7455c8f2d027a13ac701c6250d19374619e8dcd89c20c726e4c1b3009a01441cc8dff1b8a1bec036806f07f2101c8138dfb0722421262ec1ff04bd1bee0d980bf00a201346fb83991e0d1ad615682dc836741cc0d986b509de044c08180bf00da01bc0258dcd02b601341278e191c3e372462e84ef009603b418e82530226075c8348e230df60ce470e873d07c637b400484bf034a082c09c46fb809a01ac710834b0df637b426580471b9f069409d4dcd89de044c0258dcb83aa056a005c4a10bd2002a62fc7370ecd002e268800d0016147c2d684a509163fa428046fb8de637220d9c6b509de044c08180bf00da01bc0268e0d18be3d34839824f04b6095c1298f5f1e7e332402580ed01ca393418e83a7074a0ce47ad86dd1eae135c3798ead0996011c82a8093054e372c6e685ab0bc214040d987d7027e1bec105876904e537363758f609b970ae415e813e98bf13bc089804b02b602fc02686b51c1a33242778113020601b4037806b03ba078462f824f04a63cfc15382e9009603b47268f55063a0f8c1a5873d1d5a12fc004820b057604e2004c0090002380c1394c5f8d6a02fc83346b589de044c025815b0d6a)) (q (ReplayFast.packedGroup 6 0x1c9433a831d1dc20ce42598ecaa1f743fc868807308fa11e408990fb1cee446c03e804d221e37b288dd1031dc6044c270847d08f2327c387877510223ab4379815d03a608d412990d50c920fe418e851103f1443e64f808d074a0e848a79142a207044c12d9032a1f74344027807d0e1e1dd440890fb1dc608ec32483fb1db143ee38488170f0e044c76c90fb206543fe87f8072a203120423c90fd846e053a878c0452279201e0e185828fcb205438390ea80e701cc88487e5193e3afc0b38e9f1d5a044c271914d0de605746ce880721db094c07f9068a0eb0d341d448078fca3afc75681671d3e438476f8073229a36748728ee309ae138c089815d1db208d473b83fb223617ac3248809100e205c40a87870f4e41d2872c6f303a6138c089815d193e095488190d50b9a07e281cc5cd0a2d1f960398ead20721f9488f503980a201348a48e9e8fcb4344039807d0e1a1ee43a387e51dc641ac74f914d20723672835c10b20d540e603990d100fa1f947718707102a1cac2708ead193e044c0ae86f3046a0b3c76c90fd1cee094c86a81f90a2244023f2c70f0eea1ebc38488170f0e19d476c90751dc11c9611c8237221e3b8a178c78707c6205c3d4841e80e7451c03680730e4a367405c914d1d5a37b474f810b02ce3afc270912d1d963b641719039046a1f9477184db21da070c0ed81511dbe1d0487288170a2a1e1c2e682f106ca3b72876c2e303ee173476e836505e240c487647e5821644848798edd0f1a0d943dc87e50e8e43b40e181db02a2136476f50ed83ee07c42d585c103163b7c3f8c51f0a851c968a3807300da43b474f81671d7e3ab439287f0a1cb0b8c25d84b91dc23b742f590cf08ef147c23b47f19db23a7c77184db225a3b2c171810b207208d43f881c302a21d0440b90f0a0730b8c13f820b01ee3b6471c8e77018e0f8c81c47f1a1ca07da392d147225a3b2c17184e121da3a7c75681671d7e01cc0368c9f22423b7476c90f30f1a1e2c3dc87ef0f9a1d1c3f8872522ae37b4866851503f212ec77083e122b209fc10580f71c72452c73b51598492093486a50cd821616ac2e08edf09b2071c28f90cd02a2160411a86c10cd9455e76c912d1d96042c84281c303b63b7c26c8151046a09fc10580f71c7239dc06383e301ad455606380e0a297031c06b50eda28e01cc64f811309c6056c0ae82cf1d5a43840e78edf225a3b2c76c915521da094c8a550ed9dc6135c64f90ed048e452e8a582a6a1db39dc77183fb046a09840ff820722ae1e343c387b9102e203c3d48649083617ac876515785c6433c17990ed9dc20f74876515589c6044c0ad81cf02ba327c12c914b835643940fc5147a28e0144026914b1d3d454e872851aa28f43448a35151a28a3ab28a7c4bd008a0ce41838309070200941ea8440a29b02e48a5cead229345146f6514780fa44b476582e30e12205c76c90f18f0e43c28a2c1d50de54506028807ca27b0e0c183512787020dd42205115897a4452891c401088143d62328440a1d7434403e50199db643ac80c90ff21ea449c76e50f5a1fe40642568ee10d063b6475f816722463a7a0d0c1d10342024c0c45019890211e487f91411dc643d474f911f00a208e480c50f5a27a3b7487f90f509c6128c28b833922873b94765867f09663b828a0d0e321fd44fe32584a0a27b43fc256911aa27708d40af51398be20a9a89bc4690db943fe2709137094643fa12cc25504b20a9a89bcedd095e43be8968ecaa1d73b6c87590eea26b0ce428b5127a24e447a894c04f2251449e25c81671d3e3ab408984e302b617340ea85171bda013476c8339224e3b2a899c775102144be40b87c90915448625c84df21fd43ae875912f2241200e401878ca2632054403512fa1d63b64891c4e10226056c75681d51bda01348938ecb067212f48915127805e01e438488170f0e433c88d512389c2439428b510389c2327c33e8ebf02ce3a7c756811302ba056c870865b0c9e073c18e850f22061282875c4e11db244b4765802f21d63a7c02891230a2a12ec8938ee0a1d73b6427090eaa25b138419c912b897a1462875c11302b63ab40ea8ded009a43ac25e84bb1d963b84894c02f224f433c7f48078a1d743ac77251258a36448e8728eaca2433a7c0b3911fa2123afa88ec003015d441e28a90e58bae3b92866c4910bd2145424585c121c941d6270907506723b2c171802f219941d618e910720e9446e77091198cfe3b9288bc10b00a241ae26d906a8103148c2b5407f80fe000404051158672144a889c25102b943fe87a8514a1f317b4357862ea1eb172477250ef9db63b6487f8e9f00a243bc75f807f22121c2440b878715720ce487a50ef80a23b64270807f0e121c3440b87b90f0e1d1c8779113046e08e473b8ee3081643e2889c10b029e444626d90e31dc543be028807f0e12205c3c390eea21f102c73b510d821613840a784d91dbe16fc3668513061a19aa885c0e1018e38e2884c6851dc9441e1f28e38a1ff43fc8735105830e0a9a881c3530a5943fe76c84e121fe39dc8818ecb06724402881c02f21e602047f4cfe90f0d4406076831ca1ff08d476c804f00fe1c243838817102a1e1c39590ef21f63b8c87ec3fb01c543ee270865b21f319d418e8ee106723b2c87bc02f219d43be76c90ef21eb3b2c879c2e3005e) (ReplayFast.packedGroup 6 0x101c0338ee309a641ac0d984ff21a6140474f823508fa3b742d5811309de057c3238dcf1dca1abc3754009801203dc129425ba21e422a129ce770012096c74f8d47009e43ac03684d50e1e1c343ba87b90fb61d1c27f90bb094e3b8c1298ee084b73b6456a800884a701b41298e9f0e1a1ee43a390ad046a095e27590a484a713b412890a4834300bc85c8e1c8013351c0048e9f00a201b426a8ebf1c72438438687b90e8e41ac77184eb0ed5002671c80fd09de019c0898ead1a8e437c0268ded03aa057c1298257046a0e841d2806d04b63b8c26984f1063a0d2c75f8c9f001206843eb87d90fde1ee43b4870d04e601fc10a800b1dc2367426390f3008a0e0418541a180da327c27f90d30a02129c76e85ab1dca3b840d086af21e60a9c1bf81ad0ad9002664f83dd0012085437d8ee0a1bf351c875806d04b63b8c26980fd00ce13bc756870f0eea1f6c40884ff21a6140423e8edd0b56437c323c11303ae148c0af85a9046a1b0432350df80da3b8c26987db09fe129c77085010b56434c76e847d10223b9435790df0dd543ce2f7844101960f6a86fc1130d8211a43238dcf2275422e0d7908a84b701b407e84ef1a8e3afc756825b21e6075476f8ded09a20134875876b8e1a1ee43b5870f0eea1f6c03684ff21a6128c2538edd1dc217b477286730d5e19bc86f86308367134c0d950fb87ce0bce17182f2a1f3042c0a745278216135487e41a18a4e0682879c1d704b543be366866a902702e403d425b80ca044c12d8812a1bf08d486f50e3898243e20d9c7db102206ca85fc06d0666044c8198edb046a438c73b87750e1e1ccc85f50e390221f6c036823504a23b8c26981b29db7044c76d4ad5822640cc1288ee307f62b52870c02b00f9432e0598024a10f014484381131d3d421e028804f1d3e39dc76dc24f2065202627691128ffb1c3c84384fc8fd7169c6e7424d9fd201f2036cedb00da442412647c9880a448a395c3a508811ca6033840b06391c9688e80768a67160c24587e9102e1f22036cedb09c201b418f8ebf0e523a7c085872b00ba0c741fc87251db2432c25184bd097612e47658ee11dba0b8c1f087eb1dc617ac87084db0c92202440b87c90f0e1ff424582f50a661812870c027010d432e76d84e100da0c7c7728ead0bae145a851c0572145417622883f28fd71fac8658edb21c212f482e50e19db61384036831f0a31432e76d84e100da0c7c25d85189b93160c24386488e571ca474f8ebf1a8e01440b3872b00ce39dc6e48ee309b63b641fd82489b933b6c87190ee8e57351c3948e9f1d7e3b6c270806d063e0c741fc87251b923b843958ee3081603f26e4cedb223243ba395c16700a2136c87d47299d7e3b6c270806d063e044c034831d0e5637240ae865b1dc6438477085eb1c7208548658e391dc23b6476587cd100a03b43ba8e770e524482870d1191db5372676d80691b9243847564dd988c237626e4cd4721e6441c6e4823521fd37267718edf09ae3b842f58edb00da01a4270831f063a0fe432488110eea1ccc6e484031cee013c8854dc99db61384036831f00d20c7476c83291d9611946e48edb00d24542883cedb21c61caa879cedb22321cae036831f1db61384877872b0a3212ec82e50ef9a8e43bc76c4dc9875210c41a683f31b9143be76d806d065243ba866c5c10a2d409e10a878c8fbf205c3ef4e19a18a3b2a3f5d0e31db51f961a684408f9b12cc1f3860a8f1b059c11c8e1920d51db60578715902a1c5239fc80b0fd50936036831f224a3b6a124d0a31c71038e414876d052101b676d806d009601a40338e9f1cee1cfc124867d0d063b647718ee10482136c1fd85eb0c9220443ba873301c5092639f80631bda01746a380671cee01a474f84e100963b64756912d1d96454c18a82491dc609041fd910705c6128c2408e3884930b8c12485cd1dba12bc879878d0f0e205c3dc87410fd21f348664249993e145424890270cde02e4124824d1b3a43540fc473f80d23a7c02e8d4700ce39dc0258ebf0fca444439f47e59d3e3afc0b38e77046e3ab439f84db09b23b8c76f85c11db21f94765802f00fa1c2438688170f721e1c3a390cf1dc23b9425d85ed22191f9627091148e7f059c11b810b029e1f9439f5121818e0f8c01c80d6a23f0f9420d511b856a08c22ddc4b90a4616ec2b550e7857208a2813c4bd09763b2c8948ee080db3b6c0368d4701f603d42708341063a0fe473b8ed91d7e021c87380411d9638e481390d0a21f1abc772505d9db23b2c71c83e31d7e3b8411783f720b9439e11a823721cd406671c8ebf1dc208bc80c50ff822640ca87dd06b0bd619248998748a1db196c13150e7a1ce3a7a872ce3921a3031c1f180e108361ccc3ba87aea0a7137c28a50398542078a80cc21516b91cae27183472255120601c83e3018e0bcc070878500e72054395406d9db640642708073094601b487f86831dc212b42598edd1d960ce481c8eac80db4344039848108f23afc0368d9d001602e48a68ded1d3e059c854807d03861c343dc87472202053c73b82350e4a414c05b406d9d7e43fc0398c9f21f601b40b38e9f1d5a044c87286f320663b6488790ed1ced443e11a8ee308fa11e41fd864910221dd4399910aa1f743fc86884e100e6120423c90fb1d3e014403e870d0f721d1c835814f1dc6))) (q (q (ReplayFast.packedGroup 6 0x53a124c0af04920bba772c4a709fd384e01a8e129dc712cc1794edf9dce0fec77a4ec79d5e0fec75c4ea5808212f41834e218466037a6f9c03d010d379675e8e351d8601b47604de387c63882132c265007a368e02e808697bb378c75442659d7e03d40048de517ba3b2c1324d99869a0e1a6cbc05b1b81258e3ce878884cb002475f8de501ea0174132881d01f6098c71c805312c63b347738eed1d4237cc760496380a63a944b180bb1b3636646d18df31b2d3a9677a8ea304823b7a4b1c9631d7a38d47638e9b05c612a41208ee092c7258c74e8e311d4a0b8c254823b1dc30fec2404963846e258a71cce7b1ce639d473f8e6f095201543224df3895219126f2c05d1b9a38e476683231dcd2f766f78dd300ba099440e8df31bca09041fd8b8b17ba09ec1314edf87f62e2a281c307060a131c1f945018a0611e4280447f821608dc2938169029e1d0423f86f69dbb130c39e4ed99d823b9c0b48ea09d9701746e64ebf80ba4312756c3510129003e119800e9d3f0d7c71446f18de21e1273bd01b1c3138e619683211d9d388670c84a900721f4c81a82f29c3312a427e4e1386be388a6ffc4c3060d1dae3b5814c9bc73ac40b48e989b83075c274815a90534084007481d89de0c721f6c33b07d9205e26a90aa902b014485448118d2a378a322c4d50c891e36028878c901b05a486b480b856642623fcc2b320091fbe26e90cc8f9f014481347cb80ae44023e1c1091b811f0634a8dfe8f731a6470946ad8d2a1ab2093c109024d04b6084812c824b0424092412b821204aa176c2e305d90bbe17182ee85eb0b8c17a424584d609120a8c10b02a105260858148829b042c0a6414b8216052a363c6970d8d1b2634b86c88d531a5435446ab8d2a1aaa365c6970d951ede19388108f0719cc871471f8f061c7a3cbc7c30f811dd63e187968e1f1dd438747ad8f721eb2398c7b90e611e563fc87948f231fe43c8474b8ff21d2a38ec7f90e391dbe40e876e8df3207437c4793903a1e4a3b8c8290ee11d8641487608f671fbc406479d90161e72388c8170e211bc640a86f089171f3c24547b18f96122a215c7b708551dc63d8842a8edf1ecc21542918ee20a4237cc76f0521003e37c800e8de31bc40074e01822242526f6c69d20e504a625881289b971a6c85046bd8d321af26e2c16f1c412e260328b889b3b138c6e241dd80c207722fcc69d0bf1062608a81888dab1a6c36a46d98d361b6236dc69b0db5056e089815a82b3044c0ac413f822204fa09ec111027904e608881388277044409d452d8d3e14b235dc6990d751ae634c86b88d6f1a6435b4209822e082209bc111026d1afe34c86be8fd711a43f5472989d61ca26a3c06521d1327e030914495ab0b4470048d980d241023edc45720151ed61bd83068c8f0a8414e825e84931c543c2406d864e191a004c00901ea01b20a7c4d502160e040a7406d8012092473b806d00a637b42778ead0383016c0898dca837706ec14b81c08deb10c41d4406d80da3b621f6c041098e3ca418383ed07d61f920d6c05b010d01b603682490012016c37a81ad063e0c9c70c47af8b321782124c6f504911e1e8679023083d1dce2d684f88e9310ac14887730f691cbe02b810b22aa1cbc85341b3864e06ca330c2e309520c9c24042499cee3a7c02b806d09aa3afc0d68169063e3b641248661001106b676c8e77001201b475f81ad1d3e042c26a8169046e429c3a487750f5e1f6c70e84ff1d96128c19d8f2907ba106c330c3f907f6099477141ad9db239dc004805d022613bc756903302b608d40eb81d5035a0c741fc8465075210ec1a9840d0cb6198446c84a1094638e480c8481098e3b2a0d6cead0226002481982351db239dc19d8ecb15aa01b4254811309de002402e815b03ae3b7c26881cf20663b6464f8259035a13e43c387d2835b01b42d585ad1dba06b40fc4ad59dc60fec8724787902e1e1c71c8811807206ca404c4c321e11e7e16790028ee71f0c3b9476b8eea1d22293c1690a4d1da605b81f1210a07dc04985d1037d1cf61a6838a8e671394877470d9e5613f237ac0fb00111ac62338dce8c8f00e470e901b036519160b4906b07033cac27f400980da351c00481731d7e421c1c045e988ca10321c0ce390012351c03681731d7e05ac74f806904b63b8c76c8edb1cee0fec1998ead022613bc2699033046a327c0ae915521a21ccc76587750f5e204488f841b0c923b841ee85e9098e088c31b86b11dc90dfe0e180ae82bb044c0ae815b048e41a212dc113101100266a3806d21ba0022129c3e903431ef40afc81d0f3d00266a382531d3e014471c8d471db200240af82531d3e01b426a83f921c21c3c3ba87af0fb6204488f84ff0a023b8423e85ab034239dc2058ee30c8a1b0439e8ee483433ab46a38ed90012094c74f806d09aa068476590e10e1e1dd43ed84ff0a0216ac1fc87af223e3b848698edd04b63674085870d0f721d1c0a681c308fe1c2440b86f50056031c00790b1011237b403180b684a7057c00483f91db242fc6a341b385c612a4860415f80120fe47568d4700da094c0258051009e013474f8e771bda044c277840b03aa3b8c0af823503661dd4387807f001642146ce42539d7e3b646a3806d00120fe47568e3921c21c3c38687750f721ebc3ed88110e8e447c77080fd0816) (ReplayFast.packedGroup 6 0xc7c4cc89931f9e076c40789551e6e133c0e04a9780b200f4043831f1332264c7e7808d034e02a409d848d05f207047dc880f1e6d26664c9808d007a01644cc80871df2069c054813b05f211646f4499982de1e6a4c9c05912df00f44abc33f010d255601d84ab09fa1f4c81a87371c5238941ab818b216924d607a8e9683b73dd402c85b11fc2076c842480f89aa24d44078e18926b1f4c81a8fd70f6e39aa398cdbf0e62203e2d585b11fc2416c7ba47b382d21e6e07d8f9c8edf13540b5814c871f01440b590e087130e24218838e85df00e417747339332267420789928e6339dc709472d8c1e1282132c5eb219e19243d9878a80e701cc132833b1bd60d046f88def01ea370c6ca8dd280e701cc1a082648493022c1af82488e2f11c43b787bc83a707fc114407381f601ca056c2071bd901ce0398eaf015a43fc11a8265067601cc0e98eb08cc3061c25041d384ca0c7c00480f503a511ee21a841f88760ea20e9ceab1d5239c471984a900a61edc330878b206a0fec76390210fa63aec89082151d6e408c39984f909a23ad20a4d01b0a0101ce07d807281bf033c0124073815a016c132831f001201cc7188e730f3638ec25490ff09a216c407a84f9046a39e43e88053018e037a039c1d301ea002405d80ad00b6099418f833b09de43fc0ad8235039e01cc6518e7b1c7a3684767805321a21cc476f4073815a016c27790ff02b6073c0e180091b82099418f872d095201cc0298e7d1c5e13442d88de480e708d402d8dc1063e002420f84a9046a016c6e0831f001201cc23d84d10b6213e43e990350f6e0524635873080e712a477e8e7f1c8613442d882f100e613e220fc4a905c6107c73e8ee11c81107e26984a90b6213e43e987d1206a1f9c89887b70b0638bc24383fb0c9109563e984f883a702b4407825500a639bc12a8053101e02b402d8dc104ca0c7c00480f51cfe39ec73e84ed067643fc39684d103a6056a12ac0ad00b6099418f800904aa38c4739879b095213bc26885b109f202140ad87d30fa238ec0e190350e2a00e47118e13015e367c044900484ab03d4407826504aa3bd473d833b1d9e0c7c0048e3d07c600e454b80c7083d095607a880f0e2d074e12a81d28e2f02b402d84ef21fe056c39682650676370418f80090e2e095423d84d103a511ee73e8d951c81074e16781c3095216c423d84f907821f4c1ae90350f6e074c71f8c6b1c8a43546f34717815a016c6e08efd09a21c5a407c0ad00b63704132831f001224d4407805301ea39ec73e84d30e5a16c425484f90fa640d43db8e2e926b016c18f8e311ce61e6c277815b038638e4777480f81ea02b487f863b00b613bc0ad82cf04c208140e18235022609940428025011202bc38d8233101e39ec71e8edf22a9203e31d84d30e2f099404280ad00b63704089831f001213bc87f872d02b612a40e182cf04c208140128089015e1c5c38a90350fa21edc27c85b11c81074e0a481d28f373abc6e08eea8e5b02b402d84ef04ca0cec0048eab193a370487f815b1da208d40e181cf09a216c40e980bb1b3603d473a8e3700a61cb476a873181fe0962396c3fb22aa1cb4398873f101e37220e9c1cf03a63af464e80f5126a096415b895512ea24e4138895a88f713443cd879d0fce1f542c1847b09f1255671b8ed7056e19cc76983f707ca08544aa49359cea3af476a826107f607fc49a895704e225ba295c52b011e062274ec0e5004939ce1a08ee69cdf3bb48818e789c7316c426884a909f21f4c3e890350fce384c2c18d9f0a3e3ba40d78de78ba207e2039c3b509521f4c3e8903500e6388c1768005081e03826f2c7b70de3406c27c40ad815a379c1328009015a03ec07a83411d322f7402a831f1d5e0cec3788de51d6138d61ae8e2292c7258c1e04e3186763b32056c265068202b2710c5c11e3d0bbe1f182ee9bd30d341c247a785a20a9a3a2c4a50b6613e2069c7ab083902b60568ea304ca0cec74e8ea11c6200e43db83e30f16408407a8e6f018e034a056c265067602b46f88def1bd61d1407d8de88e8b13540b4806d1b85149e02b8526815b03ec05641498f6e052220fd05f083d02b6132833b015a1d1476c8009063e03d47108ec31cf608dc02a8e3d018e00e41f190d11dbe1e9c20f8a97076a0bbc06f87848f4f01543d380df80e6037a54bc3e30072031c54b8ef7219e0bcc1778ef3095e0ecc3398ef10ba22682710c265015a0cec76c874501ea05a47398e351b2b031c01c87b707c62a5e3c5902101a50bc617887b68e8b3b3c0b48ebc815b03ec05646f18de23b3c77a8e7b1dbe38f412090d08de3135437884a900da053c71782411c851bc673a8ed51c6e09041fd872e815b0154132833b063e02b47738ec1200608dc07a8e788293384c6ca40ad84ca0154085833b063e002454b80f51c7237947618ecf1cf60b8c11b8e3d018e00e41f1874502921f2c05686f105e51d1671087449c73015449c8de51d9e38f41f1893307ee19cc77b4de589aa40643e88ffb09aa37942938e7500da38ba54bc33b152e3bd476a84d500da390a54bc33b063e03d471c826304820fec54b50238b623ad475c8eb70e663aea801d0031d99406627f8501094e12a42d88ed31da23b5c399c5ed0ce61cca6f2cec309aa3792805d02305d940161ab835d015206bc77450038952)) (q (ReplayFast.packedGroup 6 0x5343a187470e3242dc3924df19fc213640078d8b1f3a01c40468d471c5e018c19c8df09c5f3e74448808d001e362c69480631b9a11941d0914f1be33ee401780b7038620526f6c2371529351e0078d8b0edb0cbc7eb41ab9a5237c40d5876d1e6e138c718476d801e362c7e7876d1be2069c77c802d031601c47f0805109b201f40078d8b00a200b438487070e6e3fec712812521f212d410582351fc61a0c13f476d801e362c19280e1036312f47dc415d89b2014405e81c700f602767f9814c80e33f840078d8b1a5201c40088027013a3f7438d81b11b7e01140218fb91df239ac0b1816d096e3cdc7ba8f9d09c6327c0ae8e2b035601346f68fcf017a01e4384903513263f5a38dcf7504671c6c1198fb88e3712f40704233801e362c1948fd683633dd404e8fdd004e00440078d8b03623cdc0b18ef9008e3ee41198e6a86ff03dc74b4233801e362c11980bf01723f3c177c3991c5508ce0078d8b00a201e43848707206a1c541198e2b07323f3c1af82ef1fad08ce0078d8b00a2022c0e380ae8363003c6c58c9f0de638ac0e1804d011602e403c876d0e0d02760138011001e362c0b88ef9008e010c7dc8e6b1b7e12a40078d8b065605c477c8f7502e63e740b58f371a5238e42778e2b02ba013405c81a5044201e409c8709099240d487d8fe280e3003c6c58d29036236fc04e80711df208cc7ee816b02e63cdc7ce837f1ee908ce0388ef9097e3dd4070cfd7063e003c6c5832f1f9e13843f74071801e362c0388075063e36fc694817102c605b47ee8f371eea3e7408984e3193e351c7158e97011601a487f815d02b6373411a829703860fe423280af0e3608cc070840d018a10ec836409d801e362c0148d291c5e38ac02680b900f21c2438387110e2a02747ee816b02e605c479b8f9d1eea3be41bfc06909de05740d28221026d02760078d8b0172022c026809d1df2058c79b806906fe1bca04ec4e1001e362c01484bf0276062c04e83571c763ee41af8fcf067a145c2ec8f749c770ce41834e2f801e362c0148e391fba38bc7ba8fcf193e02fc79b816300a2059c77c80791f3a12fc384813d206a08947f18e3b1c7b1a147f34e3ba25a3ee48678fd69c73018c0078d8b02d63cdc7ba81d50e4d38de0ce82a69c5f003c6c58d291eea327c79b816302ce3be47ce84bf027a04ec0d2819d04360a9c0ec903a8363003c6c58d2903623be40b8816302da3f7479b8f751f3a138c71781ab1c6301a40ae4e2f801e362c0d88ef91eea05c47ee8df183f237be2eb8fe69bdb17640fc41b1801e362c6f78f9d03623cdc0b58dec9bdf003c6c581731bdb3dd47ee824b834e36820d8cd291eea06c40d3813b0c661234247821b02ba41a400c81590312092c15341b1844206c26f5c35f155d379e714901b09f9379602b823721f13776264813c9ba710b42064dc9856a403a6e1c0e7019d368625f813a9b3f0f4487a4d9b88a21cf26cac03b096e264c1088a978f1e1bfc095499387c60bca007c00f1ee906c60d8813692c712f43da47b3896e389481582f288ff138c25f8c5502b604f43cf813a8383132c09e400f838238ac735847f1e6e016c007831f12c61ecc0438fb9007e00f477c8dbf0212022c7eb83271fba43fc40e810301da09ec74b8f9d00a6084441449639f9e3f5c007847f1e6e016c19683211fba0d1c7dc495786921fbe2ec85168f6701041a28086883f132c09d400f88fe3cdc6cb8fe100b639ac0078dbf007a021c19d8341067e3ee47eb8fdd1f9e13442d884a91bc9003e23f8f3721fe08d402d8e6b038238ac0458031083e0cfc40e808707f2010401f80ed1f723be474b82e30212014c063800f01c1107e23f8f371b2e3f8473581c11c563f3c05d841f06760d047dc8fd71fba1edc1af85b112c5107e02d881d08ca03d420f840c8def069c09d447f81ea11fc7ee8fd70fde39ac02e84e106820d1c18e80871f72119401f83e3081a3be41e88ab101f605847ce447f8f6613547eb87ef038238ac02a8e6b12ae3be401f86f71f3a01b47dc84cb0276069c6df808b006203d474b80c708fd1bde0e08e2b1cd61fbc4ab8ef9007e13547eb8055021637747f183e5094e01b427f8fb90fa6132c837813b027a069c1058dbf0c16022c01884890dee031c07c8e9692af135402a80370956255c3e1818b13261f447fd814d1333070c0f8499389fa16ac0fc495789aa1cd439b8ffb0fa6053427e81c312ab16ac0fb4935807e04da3f7c31f1fae1fbc7ee83271d7e3ee23f7cfd70fde3f3c18f81c11c5601540858e6b0bb225547dc805d09c2021c28b803f007a12ec77c8dbf1fc6085c0458935105300e417180c7105244824aac05d068d1fbe18f81c107563f5c19683211fba3ee402e8dcd097a3a943f7846520e91e6e2e28fe683b701744aa41c18f36076c4ab8fdd02d23cdc27781c092af0d040ed8059010e00fc77c80fb1f3a05bc0b08fdd193e3cda398d0210e71076e02c8fd71cd61cc47ee83471f7200e40ed803f1df212dc07d8f9d042204ac39c9021224224d20edc059010e0c7c0ed434780820d1c04347318e623f5c735806d1f72016486441db80b2076c7ee89558682021a0edc1db0e63133c26a81c11e6d076e0ed89550e623f3a4aac05912ad076e01e8059010e076c19d8fb8901f075405b41db952e3be402c803d010e) (q (ReplayFast.packedGroup 6 0x12823fbc14304851ed603080248f3715e43a6476d876e20423acc55b206d11b6411879708d91d363fb86ca8e931e4c1b647318bde18d2395c2a103711c9617487250a5e0d9a392c2e90f8e0da404b81ba8e37190c36447118eea208a383c4c9027111e6410879506d90e3e25f813885230d0476541b18356084c0d8400b807606ac81590ce8007000c1d3800a84670f3c3a4422789aa01443b790f903fa0b240e68759052106ce01590e11fd206ca092c3e71dc503160098093044e04f203bc0e30e9a0662007c0430275002e735800f1b1608cc7ce800b1e6e059c0158e2b009a0e3c23c80c51f9e02f403b87090e0e1cdc7fd814d1eea070c38d81f503161c440928ef88e371e6c0014711801e362c735802b00163cdc1198f9d02ce38ac02680bd00ee1c24388818b034e36fc045809a818b0e3c23c8e6b001e362c1198f9d00163cdc0b3802b1c56013438d8f75018a01f440a870903861c4439b81f5031604943928ef8824b084409240c58e360e3c2518003063e03147ee84dd0a2d1c960d38dbf011602e404d438f871e3f3c1cb80028e37000c2e38f74871f39ac0078d8b04663e740058f3702ce00ac715804d000602f403b90b70fb20e3c2d58f750b823f7426a833109f90e3e0078d8b0eda08cc7ce800b1e6e003c6c581671cd600ac715804d017a01dc384838f1fba000c26e90351fae264c7dc8719897a44d21c7c00f1b1639ac015800b1e6e08cc7ce81671c56013405e8077216e1f6426a833109fd08ce0078d8b1cd600ac0058f371c5601341198fdd02d613547ba8fd706660e3c3848707216e40d47fd87d903661dbc7dc81c30e32255427e4719894612ac2538ef91fc6011c24146f389961c62119c00b1e6e003c6c586f31df2058c0158e2b009a08cc38d807c84673dd411980030b821c2481a8fd7001e362c015872b094612f4392472b8006137478f85170d060ce47f190cf1f711bce00184bf1eea1704379472593263ee2379ce3d1e3d17c62f8820887d70114182400b80163dd21bfc4cb008e0c2a1bbc7d90a010dc63bc82da80e300b403e404b8936123c31a400b8006075c274806902b5000e001872b1c55000e0018fdd1fc201c41bf83711df212ac268800b07d613f2005c37f009636fc038800f1b161f6485b800b001e362c038804b1b7e0dfc3ec90b70e4a38ac7f080031fba0dc477c84ab0de60dda395c0031fba0dc477c84ab06fe012c6df8fe109a201c40078d8b21b21c96014804d10250dc61b88fd687d716c41bbc3991f9d0dc61bb90b70fb20dfc0018fdd00e23f8428085b106e23f3a1bbc37f009636fc038800f1b160ddc005c00b00fd0dde1bf800f1b16012c6df802900e201f21b8c3771f720cdc1b84377a16e1f647f080031fba13440388e1c86e3000c7ee8fe1216e1f641bf84d100e2132c3e3804706ee0dc418483eb09fd120e112813c87d7000c7ee8d29094e3f8c1f584828e33011c18446f38052134405f85b10ffa01ea241c3950881031600780c51b150dfe0078d8b000603147ee404b80063f740078d8b009603161998fd680973dd40078d8b018a0134715808d00a23cdc025880e818b000c7ee80c51df212ac1bf8fe109a201c400790db1b1503161bf8071001e362c0628e2b009a01f42418f74818b010c0888063011a00940628e6b06fe01c40078d8b1a520e641d08f75034e420c22c8385049a3804065820b1d2e013c03e80d120421c2a241c043216e1f642414587838e1dba1bfc00f06fe362a2c2c337069d120e7f080031fba134403881a70276128c27f437f805639aa001c0031ee90d3e02287b4849b0e8439541ab842606aa081c4bb0cfe144a070c5850906161a057c4b71c51000e038800301c202bc08184bd09c237bc28b41ab896a04aa081cfcf1b7e003c6c58fb907120c946f540e19fae003c6c5810301c23ee425e84e1068503860078d8b000636fc01481ab00e2093405785d9001e362c0018dbf0052433c7f184bb049502be0578ef901c20c7c0078d8b000636fc01481ab00e202fc03d8709206a0d3c19c8fb8869f12dc74f40af89c212fc0578fcf0bb2145c05780e1867a3f3a057c0e11f72003c6c580031b7e01c41d580ae81c3038425f80031b7e01c40078d8b09c20d0c7e780bf1be10d0e2ec83430a2d038625f80e085df0d3c296424b89c2145a06bc1ff04c102be1c480bf06be24c2001c00f1b16000c013802d04963be2001c0030bb206ac0388fe1001e362c06b8f3709b20bbc383807d063e13841cc85171c5612fc0e38ef9015e0532177cfe109b2000c0d580711ff605340e382ee81af035c7ce80030bb206ac038800f1b16138c1bf807d0e16418c19e90ff1b3a145c11a8ef9097609cc1098fe286ff138c18f8d9d0a2e3be425184bb21fe3f8c11a8213025606c662f82728357003c6c58051009a3cdc64f8e2a8207038419481b081af39ac00185d903f20dfc0d38ef90316003c6c5802b1fae01c408180c70d063f8c25a83e5042e389439880d68207040c00140af801e362c0168747216e01f418f8fd706523ee4022896280073f3c038800f1b1606ac38c8f3709c6327c715804d017a351c7eb807f0e121c1c81a871500d21bcc0e180af00061c947f190cf1f7237c619c892e8e4b37bc25d85150cfe3f9a38cc0711fc2003c6c5805109b237c471580bd038e) (ReplayFast.packedGroup 6 0x198415351bd858628428ddcb3516362ffc0bc915aa373010c6d04b27858a2c9a8dbcb1b22ee2ffa8dac06104b546ce0308c54a363107c11845e58a221b8c2f24b2785862c9a824c2d3209146be10182a6a35b09f453148e1889e23828d5c2030461443688686a8a353069c1bf91a788aa04128cdc2b52335469615a869b05a607bc0bf81b90436400271bc2b5043638da8d1c04506153ff67fe812aa34311a436a519f85ee0e128cec5391635466e0dc919984360a9a8cbcacb14fe113429c86aaa32b0ad48b7c45922dd464e2d184a0a323197c250518fa2021faa8adc53d22b546363719042a317060c17751898d221a2c2879100a30f19543f551858586401a8c1c3c31c094606053917f87861cf28bcc45922f145f615d80a7037945ee2ce82eea2f30aec8b75177855a1f044058825051245d63c082dca2e7060c296517184d20a0237bc0430ded3fc629b83b71fe23afa8b7c0a702093afe29b8ebea2db019c012516b812e1cf28b4c2f90999459e17b83f6a2cb0eac3d75163894245740aa825e8bfb17f4897516187a2453a8afc119032d457632786590941456e04c8198a2b301ac06151578eae1dda8aac58b0b2212828a9c4650751454615a81ef0262164e0bf81b88b1b16342c984a08f370b343cd4dd98d2e376287dc33321f5438625a90e0a1a7174486950bf89aa42fa811c2ad204541ce028907283670c9c0d94e3189de38c2178c32705e1425631290949fc3131c7f04df1859a37c28a7c455223d3b761a68edc8ee713443b9514d894e422a878c4b521e13b461688ed09de70f64779514b856e08b21a1c4bd0685161e02885868f6700ec3d9471b85961c6a88ec2b922394466234911892df01744b740af807602ba737c45b1cdd04e626481388e9b11343a6471989c21c628a4c32921ed049601c81249ce70acc73950fd898a43f220fc047083d3dd622d8f74903b01a440e4e01808e38028a3c699057e1afc2af854d08820f5c2505145888e0ecc2394e799cf2064a84ac1ff2129450e41287810d691c6e231871aa27f0aac16b4fe1860611647f0513d88c211c276ecedd070d1ed610087b4a2773bb489ac6ef208544ce2198104989b313422044299fda1b2c3638429047a038a895c26f050144a623891259baa1b22891c42d086a447e31283f2a23b187c35c47b583ca07a404687b48e570ad4395822aa233168432886d4a22b0eac06051138ca61a2a884d1090751444622c8104a21f159435e510d88860412885c3c50e7944260319084a20f0b4c2cb86d6a203194489f50fd808606d409f476f80a21dba87dc4a90de243da3b9c4a50ee53a961488465068212f47948ea508a20f443f24e3b897a0ce471d80690612373487ac451069a367a879cd3b1c2205ac6fb50f1842e04aa877c217151d1c36386814c87030e040a650eb846e053a874c61d0d7543961bc8566a1c7017c07950dd896e00ec86e50e1824a085c54b50df807612dc71250dd9c5240ac71250db895238a286bc33721a9411682286aaa1ab0de43e350c980864322854c4b90d0a42a2869c6af0dcd3b1e0238ec6a1a3200430547cd90061f32866c5cd09c642b2864c4c5036a04ea125c5cd0972092a763c1a91d8d120e2648482a18b058c03d50c189060fca85fc4a502d613f2393c0690e4d42c63a8877ca15b12e428b50ab89260092843c4c300820d1484350a98b921452853c6df0d7542962cc81e4a143183c2fc50998e5203f284ac2790459423624d856ea03f148c80f508b89a613fa843c379060d41d60b6807ca0e7059c03e506d892a15ba82fc6ff091540ee11c8a8aa0673a0c7145027873200223dcc45305721ee209cc2250271253620a897e8aab15242aa84a09293253420a8948a04711246c54e6f8dca39ba3bdc6e5057e116c7ba90370c1e400a3b1c7630ef514a634f85290881406631283f6a00b0f441f850038aa6151c2504ff38c2e18a42504fe9892e123431a4fe7869a3f841c24fe388ea030438fc71f0f893f8626383091fbb0294082419b887610dc206419783360a0c0cb4fd7878a41d27e7c46114553ee679e8f41065235627dbc325064636227cecfaf1aee0cc47db4f75857e1aea79bc45b1cdd3bf685782289ceb0aac73a4ef989e21a3277ac5a703cd07ae32984670db1079e0f5829d03cd3bce23280e708193bc637186531b953bb632987ea8bdf17bc1ed4eeb8b2e3ba2768c6671da12e3e5ae826b171d3ba616986da9dc70b7c3644ee1899204ea76fc4ed02b13b660bc880a9dab0f640674ed380c24102768c0ed04c13b3e29d8bd49d9b0d5404a4ecb812e064a763c4c502753afe22786aa9d3f17cc1ed4e979d763ddc73fc4c5027139f632a86d89cf7050c0e4475d8eba086273cc28f043139de26484c50d7d39d60bc81989ce714f422786ac9cdf0afc81b47c1889e1f02735c6e30b2e426a722c44d0d51390e30f86ba810313040404e4182a6423271fc5570a96128271ec2c70d9138e61db85b68e9b0ac430186a88e931d342db84270e921fd2717c201045138ae13882d89be315e43654def83fe08b26f5cfff0d5136fe26183089b3b401c3544d8b85b2351e7ff86aa9a531c441b34c5f898e0c1a4c9c4e902b1258e2cb82d303ca01840f44955889e1aa240acfed0d95204e10283d5019d20460b18f0a901f3fbc35447fd862e))))) (q (q (q (ReplayFast.packedGroup 6 0x11a47eb89cf23e345dc520503da3e240f28d0c22908b23b2e08c8ecb020940f659382ad05ba40f48ff91a0a07b2c9c156903d05b946ee04b9110a07b279c8d086e30ef21d3c15b82ad08d21b6c14d914b0452188c0888119139e44040bc903d1bc1468615b82ad0ef21d3c8dd8469078a0d3422c91a0a3e347c453191ff8dc6372a8f8d1f10dc6194432584690db60a6c37188771c7e37842508b318c462cc2147c7610eae050c137828ea3e347c459a51fd8bf647ee1e89078a3e32c9c15682dd0ef23fbc31d82b523ee1aa42fd86d323e22e6a8fbc443089e04140538a40a3e31ddc3b0914b03f61fdc56c51c78282288a8c3d1872269432e05a90caa36f08048004e93825e08ba2f2cf2f1d2608dc7c7453588b23b820a0c9fd14ce050429a8469078e16548e391b70b2a0f1c0f885e4a36f0adc8f8810522120d348db51c793fa471c0a082b514ce16541e3846914c6144437185e50bba1b6c0d4829b04510a3e3fb828f039147d68428011210547c622c91b6a3df06fc2e881b6a3d30ad42ab8131037d474616884690dba07fc34d82b72296404411485fb09921aa48c8844306a646868848104a32f0ad416881ff0d36452c15382290262068c08284550c5e125c32f825f23d20982818c62f0459405681885428a6b05045338535202a1fac1698597232e2c6c8bb8bff233b11a41a68459238101860f78060a32f07bc0bf91818a3a430e27691b2a02b299c8e389fd202a1faa829c451233d40560ff82b7229608a426491be9dc30adc8a58105045202947704ee9845e391620f83f6972b07fc169869b200114d60a0918d14cd050615691c713fa299c77481410dde14d48d08b3308d20b7436d877905360a4c7f78c0f03ee0ab47bc914b045217ec26486a70b5a414c7b84b33858a279a29ac6ef0a6a07dc54bcf4b0da72e6c1378ad88ac717ec8b345358ac61b4c377869b0cbe303c29a81f5166620943c086b515d245dc29c8a971eed2cce1568ebf233a2a5e18f856d202a128c26282f909722a5a29ac1ff056a4044153818303ee1394156831f166214d441287810d6a2cd2598c2b5045914d675f85fb21861a9c29a84a1026212ec54b45638dde0ab48f78b2705ba1de47f784690db20a6c14e8c0f1d7e158c0fa919d202a13048a5456383ee0ab459382dd0ef23fbc8a585fb0d4e14bc4c9917d23f1050677491c713fa299c0a08b33172a19cc328865514c2158c0fa82ad164e0b743bc8fef1d7e1d3c0ac91f922ce465c72285390d56110c2268b31056e041404b8e749c8b2ba48f88af68ac72e54367867303ee2e5432a82ad164e0b743bc8fef0ca2298475f815923f20ad434d901123f6158c2a89100972b0ab45308e45164e0b743bc8fef1d7e11a436e829b053a46041498b94a3030ab459382dd0ef23fbc0fb9157855a452c89bc5fb0c4a1a9c354852f089a45f45f84e4585a244da599c2ad21362c9c16e87791fde11a436d86d505360a4c5308b33172b47441164b3394c22ccc33a914a96674604348414194ce27f48e38ee9172a1b443668573055a39140fa91f5164e0b743be870302822ccc27885b5132614e45748af723e229fa599c2ad164e0b743bc8fef23a21a320a0cb33028247ca599cb1916660b140bc86b522ae072a722c6d10d9a15cc156869b1c8a47d459382dd0ef21df47f787031d7e46048fb84f10b6a07dc4c9852f23f247ee8f0917ca3f32e4c59791f1158147de156869b1c8a2c9c16e87791fde1a348c0cebf0bf6189435386a90a5e110c226918117e147d60ff826104be47ae27491e980ca056a8c4c183054d391615a857316660b1435a87770eae39140fb899323e53df62fd86250d5211346024e4583fe097c0a081cb02ee0a9a5cacb950926123c8c44b95972a07d480a8a611eee14e44e74b958d360ad48f58509172a1b4c32591e8972b07dc1568f4b1efa47bc593899305ba3c443458779047217ec3128fef1c8a2e528f9cb3317322b5c8f8c14304de3c0a8f5c6910c261a3c36991eaa3df0b448f6c4690db147ae27282b50d3647a6808917b8b361282774ca67226a45ec53389fd238e1fac77490430ce607e432a865105a6478a8f3c2012295479615082970cc1478e8d991e185420a5c11651d18bf618948e8519da33a3dda8eec2030bf1474635386a90a721134586517b8b4e299a3e6c7cd02492a5e75d8f4b1ea63dc4057803b02de2a5a8b4cbfd22ee2c62774cee920861bbc8b485510ac647428b4d16902fe45ec8e8c7eb0ca20b4c34d91d09dd33ba48ee84c1026208ba8eec5a71dd2410c37786b105a61a6c2b3849b0a4a11a43f586730caa46f429782ad23ba400410083db0882110c8efc6ab22eb45d441251dd856a1154082918f836a08ba774c5a7231e04c477486ef23b7188c11746b18ca61ac2774c48f091a124c24882d30d363ba436b84670f3e19bc8c4c6232311463e2d390430dde1a6c16982b52022463c0bf91d986a614b28ebca611d7e2902030c17f056a14740f48dc90372044c0468061025e40048eac201004945a6098850f0c4645a28e9c26f1e95474615a90012022080c25051cf83e2178a8e6c0970209472e08291c9a19208c28c8c6652321471e8d689fca38b11641c251b383ca46cc0f451c389d619ba8e0c69b1b9e110427585f3080219ba8dfc2d30d36199432f8661a022) (ReplayFast.packedGroup 6 0x485615a8229034e067482852138bf61a32908cf1d1aae05b4753520f83fe195412f520581464812906c05f1c29482e4c98edf0dad48260f481e309d2481e02d8c54a40b0ad404f91d50451480e6d68d5f0172383a8fcc3e11f0d47de29785b897272cbc0a18b92a2a3155c8a851f3814606da593cb270a813e2e23282d10cce3e2a8e9cd4902ca36028e8c0a708b21cf28e6cd4d02ca36228c0c6e317cd2cc60ff8b310f3e1a748c04b9da09e182a58fcb1f173946fe1508230a3770ab435451ad8cce1b727c5c5950db937ae30f86d38dca3dd2007c00f045101868d686d300c2116c15c8f8b058e298c30f8f750d7e37ac16e82ab139d37ae3bc874f1bd6273a369d1ad0da540f60bf82b90ab607bc35f822503711b4e030903d0c3e3e2c8dd86d2a07b0ae481e46d38572116c08286c10dda3cdc0d781b51e9608a40ff86d2a37701848d08a6283970ec40e551a18ab61b9488e516b878a45aa8c4cdb10172385a8acd15901f946060ff879f059e1a7c8b1515f88ca20728abc41f045d44de312822ea07b116c1178105036a1afa800c6df20853e2e53180610c3e3dd436f8a6680c301845324f7f8a5e06624aace7505561d3c4aa431b863600927bec6bf1fe63b860c391d89bd70adc22d8105012e14bc357915e9827036c3af4c098fd646cc27681e4980307dc7a54bff8c76372a5f3c59524052f3e3709042973f11a47eb4b958ab21af2593c7dd0fce15fa58fcadb02862cda56ec33317c501868d68060958311a42ca910882eb01141f84141a39a030a030c14103fe452c15b82290992018409d8043139e04148bb84591481050615b806102820ab40ba82c705ba1de43a78fef14c2273c29c86ab164e2b0254bc0f301f905d63508061028205d40fc8a97163e1bac5cf91d315b92c7e16990430b4e1fac339865123c5050603082b702820b1c58f81ff229608a42fd84c9055a04ec16e80430ef204147f784430d512b063538ac1032d2c7e0ba859900c2273c8bb8a4108b23b8408b8bce82830adc03081750d42082c0a08b9503fe452c11485fb099230245f38b1f17fe003c0824bff88b22ffc6008795104239ca604d1bf0fd52ffe22c84551802302429e809917fb0ec45f0c2eb06d52e560ba8061172a241458f9177180216645e747b585360a843da4bcf856e116408280a51dc20a6c150820121962e6687f81ec81b303843f3872081ab1c8c002c0d9000a03525cad0430dc62c6c8bb8bff1673410c371859723392b0608c85fb045d25563bc82dc918f08a404f80a30eeb045c8ea474b83de05fc16985972302441a030c77500c20b1c8fc442984de231a030c17503de1dd4163817f055a0b743bc8fef00c207fc3cf914b19ba17ec83f86a9089e44da030c2ad058e0b743bc8fef03de1b040bf86a10e964454214829b05460182214c2ad2296455c2fd895480c30ad480090110406163415a80610a5e10a23bac2b5055a1a8410581410eea2b045f38c1322de30047f884f715b92b0634d81750f3e0ab456091bd05b92b0635081750eea0ad48b7869b0f3e082c0a083cb055a1de43be8fef0e3a44d488a8b391d7e2e4c5608bcf04de13dc1de90430fd619e47c54b3987960ab45f08ad717322ff47be826f00ea113c1d88e9301861aac18383651efd2a5e3778a968eeb05d4533869b05a6165c5ca80610a5e46f415a82ad05ba1de47f78429a3ee1aaa0bac9e702ea10a435a87790e9e3fbc15b91bb14c110a60ba82ad08520b1c16e87791fde0ad48f94429856a05d481e82ad1672304c35a87791fde3afc8b78c0082eb40f40ba842903fe1dd44f382ad058e0b743bc8fef0e9e07fc15b914b045217ec4e781190d5205e40c98b27888647323bac2ad16722c7c35a917702f21de4600874f056e4682214c17503fe40f48a585fb056a45bc1568429058e0b743bc8fef23ee1aa2214c2ad1672300435a844f1bd5073634f918883970bac3ba836a82eb279c5938175055a0b743bb87571fda40f434a82b7039a02ac5338a11139e1c6c8bb817914ae290423281ca839b2c9c15682dd0eee1d5c7f68a67139e45dc0bc8a41039a11641e2834d0ae604148848a1108ca1c6c52b41cb9fae15cc21481ca8e971ba454b417593ce0ad4593903d055a1a8435a87770ef21df43b08fef0e9645bc5088a41136a113c13781430d561aa42fd914b045e07ec08c91d10fee05d477cc63b1df147fe288868ca3a345bc37486d31cbe3d2c0d391a9020a36d47c3845507ce0d945f8510d80b2021a81ed03d221a47fc8e851ed8caa47b28ffc1ff05a21a6c1568b3305ba1de43a78fef056e452c15385fb02ee1aa42218105012e29843fc89cea3a32c9c886903d055a0b743bc874f1fde0adc5308ebf23762ba4597853908b21a9c08285fb012e457e8af822ea3770ab44e791d70a7246ec73a510d8d3647440ff82d116660ad415682dd0ef23fbc8a582a7045217ec0d1910ca3f30ad415682dd0ef23fbc8f9d16f23ad474659382b5207a0ab416e87791fde47dc35586a90a5e17ec8a582a103ee45f446c91f31d7e47e281ec5952079465e311850b0d21445609891daa07b40f4900919723fe2ccc0ff914b056e08a426482d1055a1a8423486dd0cbe18bc16e84550ef21df40828fef0e3a025c88a91d0a40711a436d5197a07a48043509196a4031b8c84d51ff8156)) (q (ReplayFast.packedGroup 6 0x2c365978baf16ca083c5f8413d82ca05ac7548d59007e377409e84c50d712bde7888b0d1e9603ec91c8d6715ee05ac7b84b0d82c205a475d8af71ee12c2607d8810803704f400d849104112bde25f8f1e95df007c00d80b695af09c45e248b58992128240dc5610c361ae23fdc11b1d511a9e13f8f4a8aeb17d410442199ff21c6a107c2ad04d61d347ff881a82831894116411f94ce01844fe811f0576083c34c910f08b63dd479b85fb0a5e15d451182c705520b743bc877d0eb61c743818a61043228440fe814084330b1c15482dd0efa1c0c38e87790eb605fc29782bb059e0a9c0fd8141855226d45208271076e16e410c8171028115d60fb8a6114460b1c15482dd0ef21df43c987031c723db40828e57165e025c1db836b05e216e2107c11f14ca0ac451182c705ba1de47f7917923ad063e22a82bb2599047e03092df058e07e40c78b7515222bbc92c877d0e3a047c5bc82bf1eea3cdc96e8ebb16ee1304030860f041e3d2c3418f7102ca05c427b8f111d5a2d6480f8b6507863de42d88f60841f018445b816d02de05847568f711e222d9427186bc823f0b1c0308aef24b21de47f787771fda0aac54888b9116a14e474b86ab0d4e047c210844d1c7a1b2c2f585750aee3fdc3fd860a831f4b7c0fc8061041e063c15f92dd1d762b6408d8b1a831f0aa416382dd0ef23fbc0fc869700c22b5c0c78b1a841f4b7c0fc8061041e0afc7ba92dd1d761be453f82711e961a0c7b8817101f6359a37cc11b1369083e15482c705ba1de47f787771fda07e466e869700c22b5c0c78a7f163a09c475f874d1e962c2458690f516261c6c13d8af6831f336c58c8adb02363aec74b929f0e0e063c7bd8e57041e1be258ccfef0a723a5c35382171cad2b5e0fc806115ae2c64608811b22d21d3475d8c05071b1c1c73f86331c020e3296fc0611696018455381f917862bfc08d8e970a5e14e479b8bc6a5bb1c1c73f86b8a5b7071c78852d985520aac57752d7835e07d271cc5791c72290296ac2ad0d554b4e0229082a5a3193432b8e3ea59f11546cf4f2789d63c9a8bec55d22f91ab615886aca51f4a3c8a952cd81460412965c6031f4908363a786f9041a0652887c2bd221d1d8e0fe82c305ae1d8c12152c9857a183c35d52c7857a0a9a962c4c70c694b0e2628566a583008400e80b6a57f195436e52bda11e0fca95dc667218d4ae62fb83d904114aa613582d697372f149548b9aa56f081c12f52b583fa086237ac42d0de949be163926ea567359c6d880bf1ec14ac6884910a873b179c1ce85dea55f1f542a152ad8cb61a3a874c45321d14aae1028260a55309ac5bb52a7a20246b622b91ac9eff1d3c7bf51ad8abe186c35b472d85a246b235ec4570d7a1aec2a6855f0e594a9627084a098e3187435b4c6f98de31c437c51ed85a247b2951c043254312fc09e464784b21faa0e7c1cf0c8d4a7e6d886331d753816823843b1c094a7623290c6a18705fc86185a70a394a6e76f89930db94a6626f8670a52f05c47cc41c1808e070294ac4bb0c612d0694a8b4104e22e0a94ac26d04de2d2a949c62109414a460de81b90c1b010c6ee4609808608a223ec60d08fa182291dcda7247638228c9c59d23254a3e18683caa51b0aac0cc528b83fe09dc0075289a19208ba00cc019002202a2943c2b90c56114c35f5285807a06b21c6c451071a10ec1fa5283a4c600fc114519d8b4e4672940c06503d949fe2cc8fd6a3630adc8d883f4a4fb05a46ab4ead876e02640614185830a028475642d785860b5a0c6c18d0d4d49ee25f84bb045d49e613e92778c4a3ba293ad0ff03cd49ce1e8904785ee411a938c4ed0cdd49be7fc86caa4db0614766526b822a044c0f2526986a6367a933cf451d5206446d35265856e003c8d352638452495c09d51af898a15a28b1c1ff0c46184c8b151058d3e44122d2c59f0b4a1282853c69d235d4096021822e89d307a40f184e918a936ae15c861f214d364e22890249a7334e46c980b9017a36aa930c61f0dbe3dd292fc459056e3f7292ec3d90881496e16f925985560b723a4c0990a76112c3a447fd87520d4c3fe400fa4ae003a73ec2d11cf9495e11484c9045949562348595069a0f1488451f3869a0f141d4858b23e5494e22b85590d7d491692286aa9b370f146cd5251858e0b72927c1790325493632a8260a4971444348524986ba02ba923c4510709491621086caa487188c3099154a4830acc739909722b53556275866c9aa305bc7854d419aa235040b78d54a3e70f141d485910942155426383849d6310f421983f08cb319643474749876e0b342bc8748902347cc75888111ac147ce8f9816b02e23a623eac7e10fa948fe02c805b03c539060748e40a47b0a8410f81b8a47702e46ac52399ace3c440b18ebaa3e7350c0b28d4e825f0ad409791f2a46f13a42d452359e06071c7a352338a0a1a3a918c3d70c9a184c8ee522f9c7e48b68ec84a0a187169c86187eaa4570bac7d352298286353a8c4d1891acd489e40c8fed0e35364e69d8d93017e3832912cc2f198a05cc6684d399a7634e405d8d5ca44718bc1155221998a32bc0b38c2ea43f385484281bca39b18bc1185133a39a355a71bc2b51c6e069c899521d82e6310a78fc5151e3e137c36b521b89be19b290cc059010e004c05b521787b61102030c0611445) (ReplayFast.packedGroup 6 0xa6c160914b176317ec5c9c2ad22ea46ea5bfc2b70b2a1b3c27590a7245d086e01886e304362be2580c031135e07bc0ca8ed30bb62c0448b8a1d13ba281c4d583b502863c8a580c1950dc22d0401889af03de17443718b010ef21dfc7f7879708e2117c52d821b16fe016602f805901f92dfe15b85951c2a42148ec91e9020a0c5c5b2842f040619742fc85fb165746ec537421b863207bc2e882b70b2a3854842876923b247a40828317043638dc1128b65085e1b3c2fc49af806206544d782d3218526be1cc89ae96030a040fd80930d6a26ea57cca5b081e29424d7c031135e0a7409782c10dc2065415b86e30742018c46c8ac1243e041429785c91c0e2be257ec281144d2be65228af9124a0ed451389b903f63cfa57cc26901f60d2c51390231376249c51c8a17165627b257acf5f1aba3c1c3c68f3e935f11a42ca82b7006226bc36e4ae7876a3f8a4d7d2c109d6018c70a921f214e38fa4d4c49f0926488a0c4cf551abe0c947a7403180620b4c14d82b70dc21b8c0c48063016e004c93182691276289a0e4c34d1672116492a838a826b253448e40318b2a11a436e82b70d3640440ca86e10dc600c42eb81f1167207440ea90a7054e080486581350392251c49d894983f620a24a3cbb9082a2e9a49dc2810ef23fbc52289d30f8229ba09ac4690b2a1b740558193026a20a40fd8f171f2205940b58ec1007e35a2414c9af121a269c308d177137507ee1378a14826b07ec31d826901f6086c0e481348327271448b8611143904d614087770efe1d843cb8475026a26bc1da890c826b04d48e98d52826b04d40c982c30485064e0b1816b1dcd04d650480751229024e4d4826f13b500c62ca84690dba065404982a1040604d401886e30392064a247c7c1124d0a3e76c89c48327443484c4089858a1ad492c89d480630adc0ca80930542080c09a81fb0b2a11a436e86e10dc6082c13480fb01ee086c10e91b503ca062401881c90eda02244a489e1137e45dc4f640898c7602ac044819283930c348e14193858a2a041408777051e2be2044c2c5015605e414082ab0eee1de463787570392123c1cc8051021613ac031866f016e0c3404483050326058c414832f127624ba414ce8510523d3249dc32f0fef0ed4557448f985a30ac0714031a3ea02ac018848f128e2ca45738611876a02647f1448f960224420c4d255222100c631d91f500620eac23a87bb0f8a1d843c082810c2226ac16487f6806313ac337830d060a00c40c4893b15ea2bf45958a7683132c044874031831218447278dad0062393c6af8f091eaa3d3c7b48eaf02860c94870418982f20b1414082ab199a332c78a41358b2a004c0088c09016d024e2ca84690dba0adc34d9011032a1b8437182a71646024c07d80f7026a062459c80b52106041421780de8313123c24d8188826b0adc34d82a70126004405b839902692dd63e2878105012d062248447088a2fda3c1c45f14b504d62ca84690dba0adc37086e3026a010c11887830bda18bc25d87ae826b0adc882925f0b2a11a436e8b2304d21a6c153817709d604d48f2856f0bda1ebc118912d0232289c0c989d2961b103c5dc419385021de43a78193148903667438e4f1ece031c06c80d0826b04d411884c70091065615b859508d21a6c0ff82d1054e404436e865f0cca2d048d38b75032a0734586419588d216547eb82b7234e2dfc00c819496ff11a434d8455056e0b440ff85950dba404421d8353232218b48d84b7583fe0a9c047901116ea09dc12e860900be3a725a0c59508d20b4436e86e10dc62dfa247c189091e2d025bfc1ff056e09dc5914b41827647320cac59508d20b4436e86651f160ea41e3831c83270aac0ca819306ca0d847a64b2b80ea48a2591c22d0bda495c8184b0d856e469c0d182310c5a1282580c2811abe36b43bf80bf15ef1e5c23a4a8397622aac1da80091f7e0594791496187760ed45e943fd88be0ff23b6c6e3205a2c044ba8b2b1db22ec2353c2ad150518465918b8712c22dfc76c8af48b371844949434188a631c209ed11908d204f42a68de082b30b1c533413d8d7a4a9c14986d881033dd40408f36823f018408f876d05a22c6416981f70d4e047c3b682d305a244640ac846903ee2bdc7ba860f0c3604f433b86830daa166c25081111612225209ecaf71eea186c08f860f1e6e446409e854f10ee128209ec11f0eda0b4458c82d303ee44640ac8f0315ee3cdc14992dd1d5226d409e81631e8635641a090ac95ef047c530876d05a607dc168911902b21b0457b8b0d22f226d478880fb163e2e4c6b383b702d63d847f883cb0562471a586caf7023e1db416981f7136a3c4407d8d67247205ac1c78f7095ef047c3b682d116320b4c600476d936a2bdc5a0811f0d36336c15d9011208611a40fb920b0db61b642b9859b0b4230145308f4b04fe45e4880867d0cee2c2426583f714ca284451182ad0eda2c3257bc9b5023e410c23481f70db239f457b82511e962b5c4fe4cdb83f2336c4da8b41023e410c234920b0db23d2c13f867d161218cc09b8013002200fc05b91889bbb03a40a9826299b7047c2348e7d14c5091e153824703c51a2625c84c10d11301622d8dde96f311548024b7583ba09625b2d2c109412c76080838521052c6e57790e296332d0454c8a9104d62a9a589c45507e1))) (q (q (ReplayFast.packedGroup 6 0x8046e14b25891a41b2586c449088e2632580c013002202da12bc3ad0776095a54bc46b152e2c044b483b517412c065928b92952f26041da8bd49507057c1f4493b9ec63c247aa8d5f066224ea4d4c8d7082a23ca4a5d0ab061525262618302927705ac4d648e98986468a3d3ca2703f626e206fc0f901bd1e0e02e803f010d1da611b81b0844308848cc47258d3607fc3d346198ed20ad40f8440188021c9430c816502e23502392c40102e605a46a046199a8a05ac74d4401880218640b0816d1a81186678c81631ad510067618ea302ce352a1f6c3bb075a24c21b9c37307da05940b88d5287db35240b58ea086e73b9c6c081631e61095e4b5898d12960b145c9424d856a04c425d91bf037107260e48f031e1605cc6a741c9839235840b48d58839305ac0b38f42832b2c345df4177898a08ba0bac401049902e60bf915124d648ba018c6e10dc6165415b81950062469c05c85d10bb607240ba818f03de067c56091d908760adc234845520f20fc42fd862d0c320c1c187830d09422524160817710c62e4c44141778892111c4744175856e469c22a859508d205dc1d4843b06aa05d40544177856e469c22a872481b311242238a468173165405c8031032a1b8c06c8177078e0dcc12b843b07d91db622491ba8e47027c15b90110aae068c90243ed88aa0adc8d3907907e218b41a74257856e469c04f818f08d21a6c22a844104ae0f54114811112de45b407e4373832a00c405c80d902ee165437182b7234e11549328257087605d41b9425785420a6c234869b1b3e25220bbc4690b2a3f5c15b91a70dc60ea421d835502ee02a4234859502ee1a6c22a82b7234e41e41f8862d225a0fb418385e101fa0c3418881b51c5e03ca0bbc455056e469c0228609200a0a6c150894881b30adc01884690b2a02e47eb8455234e065437086e301f603641e385cf0baa1e0c391817703720a8414e823104ae1b720bbc01902ee1fac12d81e682ef41040bb47238d360e446cf40d9856e03ec23485951fae11548d383a908760d5487f907907e218b430c8225008a44b418380a90bc20c3c71f8811109d02e6234869b0062115415b91a7032a1b8c2ca872301b2367c22080b907aa0f144d4818f0eda0b4c49d49a987aa42d400c8a9681b30adc8d3869b08aa03640c7876d05a646dc49dd01121951db602c90848e470adc01891a70156025c22a81950dc609a407d872322de1db41d583c70b9e17548d28ed30f06289c14088110efa402449c47838f8e08941fb476d856e469c22a86e30e4b165405c47238dc21b8c2ca80b9078a175484191f500861fac8da817782ee289a10dc449088e2eca0bbc81112722b8c56291771501036621d834d25a60fc205cc4690742470488440318b2a11a401880b90bb60ea421885d71fae065415b86e10dc604140bb819f034e028c06c821b0452481414d83191291036687f835516820adc234869b01ee03ec391893b12920a6c16082310bf61db43c1857f128e03645c987248edb2d043b68a8312e9252636e90a7238524ee15b83110696155c185829b098e08c23b6c0d90f0611c2391c3550d360c640cd86cf0aad05de87f846907520d545a080a903e2010c16987eb03da05dc1508b23046209a42fd87228e4b11cc1da83bb17a91c8e39189c5122e28749208a288e470a043bc8fef1655155e15b81b3a022475415341899c1e06247278f671abe3c247aa802b02b903663e280cf8f0245c205cc0d90dc211a42ca80311fae2d040ca86e30aae02e406783c70b9e251c15b821b08d229bc60086dd16460a8410191d9037204c4250866315f1033e2ca904908d23f5c46c857f144e412452283b51c1a3c1c7ad8b7f1e7d02e601885950aae412406c86e108d23f5c0ca86e304d203dc07d80cf07560f1c2ea89471682291453782ad05021de43be877f0f263fbc38e879723761aac23988d9084e1c940d981350e4602e41b28d5a8e470da4061832907c228ba0d9cdd71bee371c7058d3b21e6384402b81b2819f11a415b83a9086204140518a27168209a40678fff050115fe399830d0269033e1aa843b0d3629bc57c82ad0d56066c18c852f0d9e40448cd80250542033a2abc5950062065493a86e108d216540188fd7032a1b8c2ab857f0b9e1db45228a6f1292274c29e8f448aff3f5c15b83a908620d5408289a90151155e37084690b2a3f5c371826912761db206cc0310b2a2c04824818b0dc211a47eb81950dc61b042d5820b01b2155c1e385cf0baa3d047278f671eca3d8c28f84a509a215fc3f487df0e461cdc2a180051b8a3abc1bf8f4f05d628da2abc595209211a47eb82b70752236421881050aae17848968f4f1eaa3d9c7078f09180a3d941ae81c71651155e15b8557036a3bf49444c059e823d9c7078f0916ff071c04940d98b2a16ac36088d901f6393c6af802b01b12c062ca8031032a49d458083ab0062065423a87c50f021b8423485951fae1b8c3b6894905012c06234859500623f5c0ca82b70dc21b8c1d4843106aa041405489a924ea009c36085ab0416236406c49a98c12409485784c10976178206cc0f71c1e3c2406c81c71ecd086e0888117135100c6018821b135f15741e291d084371b8c5138b01135e1b845a0803103de1b84371859508d2086c5378c010dba48541508059258242148f48b7e9803) (ReplayFast.packedGroup 6 0x10c4374873302092ca602f80311bc210b45944de1878e00c41d48431165331c43744131856a0744395822d02622ca26ebc32b1e792b265648ab1081e2aca564c41508262b22568cabd082a2b426e3d231062e33326a5c62302621332666c4a1030648ba665c43b08620fca637c34b057231bc1bf80172356400a638c2b90d7d30b68928472902b20543dd4c0588c238f2600cb4107da38347ab8f591aba3c1c6ec8333094a0134165814e925f3d547b18d5f1c1e0cc405e892e97430adc0808c05001d2ca6101915495032b945408b1b88c20b1c1558dfa95eb003c0824a979e82357c784878d1ed52a1e37482b90442008c2f7497f88c20b1c6fd493383ce3d9c6af8f4f1ec6383c784832b038e05ac54348fd96ea11d2258c37303e20fb40e180091f7e3c8c7e08d790ede12c47fe4829803e005405447339fae17541d4835306aa138469d80a883a304440e8422184421ba2391c45b0d7d017e1d3805e8c330724414422188b6333210ec27d03c21ba2046c81104423344617816b195d017e02f808d043a1ccc10e861900bd087602f821d018a332a10ec08d00be00c410e83c50b9e064c3128a9707250876046805f043a1c8c399c0b50166189483c822f07ee0f5482a472380be087430cc08d0c4a03f415b909523f62c6a10ec08d00be00c430c821c87370e6c079421d843a17841c986e90c56156454b46198062017c2e48192874b0a840ff91b287370054100926287270adc8d3421d8ba2064e94386e8811b017c018827d011a1ba209ac32b1f4d03162ad9286811b0adc8d392870c5630b402283f680bf0e6402f827d0dca04d41d2808d0ba2175c0f780c500b21862062d2c1056a45bc5a0827d222a082c0d3819d020a47642198063165202dc07e87290d1a184c0628b65062e064c10e84150826292a10eca391802286a0c9c1931af23c8c7c4878d1f8d02e64dd912b142d02361d28135056a017c8b7827d222a0c0c05c808d0452016414d82a105461c8c0db40b9826a044402f82b522de0e9413e9115041602e42f0854b165208743948af4843b09f407e40b984fa0ad4282867f0b9208b402c829b040602e490f408d8146012202fc135056a0e9401886e90ab6017c1a683c508ae494c638838b0c520114184405f826a02340f780310dd2156c15a845b020a067c842805f01fa078613b82d50439023609a82b500621ba422d81050146023404b83a50ab61afc47e862920fe02ac39980fd04520164088921f0f3e07842f0839b07262f5406590ca83c3175428c831b129a0782399c135056a00c4374845b0ab640f4031921e83c325fc4a3873312c224ca0e8c115037104d61d2813504fa07842e885db03a224ee1a68ba1056e11647f3822e83a304d41d286e503c2175c13e80fd12760adc0f8882903b207440ea8401043e003c82841e187320782414c8291355078609a8d4b03c1370e15692509a970adc22c8105011a09f402c925f04af1dd429a41e1826a1b941d28b411a961b9459285c904fa082c12b80b5056e2c9413e820b01fa24ec30986230ce615bc34f8af518aa07840ff866095eb2bd40e483ec92771ca4346425780c60c7407e872901da1a3476985fb1276095c57a4d53898a15ba6a5c13504fa1784282850b0cfe452c14d82a103fe080c8ec91e316c92e8637991c4965313bc40e92310941064e0c9891b075a246254bd0252105095e12b8a96930b1414285867f0b9208b408b82a1245925361ec8b288d670b1492c419387760ed4516413580620e9409a86e9078a2e8209ac3a50d660eac05580310dd20ae422d8105012e4a2c0c98947026a24ce6d680c0832711d43e287810f7e1c740608193121907ee22384451309064e0c981fb05011ace1d280ab19961acc6a585d10bae07c40ec81d103aa0ae434c845b020a0a9c35f80972516087c20083ed1aa6251c6d680c1129a24ca6d6c71d0efa35a63d382809aa73f8c4864d4b8d66352c6654d4f89c214626a5c2b908b60414007928b210647d414d82a1204a07948d986af09c61782359cccb0d6617440f881d903a2087615c869908b60a9c10e86be8d67332c1d28d4b0bc21acc3578277057230b40828b0123920a6c15090ff03c9352e2e482b908b61afc27090b292ff25fc7aa47f78652002a1f6c3ed0fee24ba247c48f121d35263e38303098e08ba5d0c2b908ae494c2ac8fe695cf12ec25f822a92ff25fc57383bb17a525fe5d0897e9a8b11242228bba9a830b1c5c948fd856a48f2479c8f3081e23f269dc01719b70ae4666cff30d7d2c762309128874b2c741868063074a0adc2eb85d1078e09f41a580fd1856333405981ef0eea498a666c2b703e218648e891a89857005461543a5856e2c742e8830d061e0e941d080311996116c2f786bf00463fcc7be852d030607c2665c0310dd131c622b8384980b0804602449189224232637c5530ab20c2a602c2a30406485a58ec30d061e0e941d083c700620adc0318b1d0bc230141a584c31c0e0c2c1c18104985b116c2ad855921060412602c2b7002a005c60286e904fa0d2c07e8c2b808e074c0794c05856e400c22d86af0406472a58ec2b70a22172489685ef002a0adc37485ef08b61afc01181051fe645cc58e45ef8dd22f5422d85ef0d7d2f56374907f20c12e861d6898a96ff0dcc4274b2b939a297429e8a3e9653)) (q (ReplayFast.packedGroup 6 0x19d433e850f0a1612e425e8f3716522b4c55b8ba504e20fdc9658bda95a72b4c25e867507ed2b4e33c86750a1612e479b8b29170a2aa4566860315a62a6c1358bc895a7196c5fa8ad2970b19e433a867d0a1612e479b8b2917422edc3018bc304da2e1432d8bbd17eb10447ed4bc39f2a10545e14ba18cf219f425f827117422f2633c86750cfa3e925d0cec9042e397a5bfcf9b1f263e14190832906ca3e346b6896f1b652ca625e850b0a1e19d45948b7f07ee302a5bfcbe9082a3042594c6790cea19f42858bc915c212fc7ca8271045e2dea543ca871aed2c965928d4d02c235ba592c81d242125f6592897d075a2622592c3bb076a2f42497c92f1fc92bd60b68eb295a300ec0b08ad11e761cec1f0907105e92b46096816104263cea564d00b08352a5e2308c2c950f3b5c0b68f86950300247d78fd1135200ec1f08e8305e925e61dc83bf12f126a60048fd104263e3a4c2cf9f1df6058479c494b903a252632d90fe8f0f0f843c3493b9f2a3bbc0b68d84926740ac17a492f9fb20f847dd48f3a09e11f2463c2970526143c1cc8b9903da196c40e481b88c20ab416384730f761ef43e28fed1fde1e0471e86a905b618ec2fd82690d1908b60ff827704591ed610185a50f69205615685391a8e4962399c61f18e104f636f813c8deb2bdc3bf42ef8a9a0bba353c55f0c4e1afa338c279241d18b631291668c331a0486945ef857a206a2e1c2b72129167e01b90f08b1702cc93645358b3e3b82286c02d0011089e0b582268493116c8a340bb8176092224dc2af1cf1120617184808817112482243a3881e28f21cfc461102a11c21cdd2590d4d0e566b983231b01095e15986a8849b11844de422192960d2a10ec6710d190786503871b1455067e13e9136832735740b18f068307356c78281671e7904c6230845f14bd032e230892880bf10e421f83a88033017c07e81310baa176c00c82b50b9e07442e183c70062082c39480cb1c0644546e3881d0e65032e1c883950b9e0ad4374907f17aa031422d907d019617ba02fc1310bb6006415a85cf03a217542e183c700be00c413e86e9018a116c638903d03c23f840c182250e4e3fcc18b8193126504c600c82b500be00c409885c50ba207bc37a8105033e069c10e80fd036a019c90241b5856a04440c4c117045104c60c4801900be00c412680fd036a0ad42de81d10b1616440989243044106d615a86f50bc2019c08281b5118d093600c82b5006209f4374855b08b607442f085910b16336a0c9cb091591062600c805f006216fc37a84e10bae0ad42e481d10b7e093466682230936336c37486850cfe452a00cc1890062006407e8193078e173c94386e90c4a47ec8a582b70536095a0c9c189003249dc00c803100be0e6c2de819287371bd423d83f30c4a18ac37442578e52019c40e8c5d073500660c4805f0062143400c85730b7a170c2cc85910b8a095c37280fd073e24ec1d180eb01da412c0e4892f18022b421d1c59100ce0c721cfc0fd056e0d2c186831107460e7c615862d08b22e841c5425780320624018858b0b22170c2de82b70dd2116c6388d3b020a18a430b8257127602a4010915484af0c341d1839f150d006628681890a6a095c1e285db0b9e006437280fd11e603b491882b7062e102c3468623044608a408884a11dc2236430c48f381fa082c40e87290e6707245648a968033062412b83c500620adc83f86e901fa116c082801910521ccc83e80f28e670adc94542578a6a14340c4805f00621ccc37a82b701fa0414394806712921ba434686130c4623cc92f80a104ad23ce59288f306392526357928891d313bc250473380be1bd429a850d03120adc49d80fd020a20a4394806711d21a34309862311e61cca474c6f5056e041449d80310dd231c4314861711d223ce23291530ffa0d5400b80a891d3019c37a82b7020a20a4399d28b01e515fe223844517e914d6286805f078e1bd4188830d06960c3c0c48031056e03f40828c2b06e615fc31682f90a6918b61bf91db061515fe1a586f5056e04141b9830d062203f4615830f0dd231c4314830b0a6b088c29a450d8312017c018850d0b7e175423d86f50b920adc2bf86e901fa0414033873308ca3732286c5bf00be175427086f50b9206242868223056e2bd2111c117044515fe33c867f23ba2612295c3f307e218b402283068963454c18e4373870623a2111c2a1040648b20c4c27d0312017c01886e9250e18ac2e785bd20f2332c21a83a8831306242cc85bd00621ba415c845b020a14ac0f0418980be00c40c485d10bae176c37a907f0dd2088c63882250572082c0828fe704ee38c404b81f106e6251c4d4857f1b5a3df44b080c3062e0024564817102c63c921b9c37309620fb4004802d1af1088e37a830f061a31c411282b91c6207c47be88f316fd06260c485cf0b92017c01886e90ab21abc11182b912921bd413b90ff020a432458483ed1501088e2ac830f18dd062602f80310312088c1e285d507561ba4594862906060894540c27721fe24cc40889471502111c2228abe9653116c63842238312017c2f086f509c200c437490b318e1062602f8031078e0c3c18685e106722ca411182251bc210b46fb811311e606226fbc6e91efa1c9c57c81899abe3c247578163031137865948223078e178402f80310752) (q (ReplayFast.packedGroup 6 0x26a20ddc4df01620a4432d92070a1e1ca402984bf0cfa19d433c8f111d163d2c75d8f7b046e084c13941518cf23db426f80b10522196c903850f0e52014c0908a93097a12e428584bf0cfa19d40fb81f903b6200c013803d071206ec0a88f8883770ef41d7893082a300247e28e910ed23c8a0a2c03b035502c625e867901623ed433c80b11b0a19e433e850f01623e5402984bf0cea00bc7778fdb036208d459440b180a6048454984bd097212fc28784a30cfa19d433c80b1028a05446c88d4d1ade00ec1f0821311e606aa0a8c6790cea19f4251850f097e12f4549812100a612e40588d77028b0ca476b8fbd1f0e00b4109812b03621cd439c82351ff6200430384850e5243fc7908de51d1d0476827812a816302c46c683291f7502c605883291f0e3ef476b8729005a3a3c0d88235046e43fc79040b18a7214dc6a68d911aee0f8486f803b1265014e09084bd097e143c33e84df0cf2014c0588a8712760ca45928d4d0cb60584908806918a902c633c811d00a612fc26f8eef02c202c4799411d80a612f425f84df0cf2047476b816101623c8208ec11d1526051429c853700a6048425e84bf0a1e128c33e867509be19e41908a810522196c9038ad11d4e1ca44b78399072e15146d28df51d02015c77f8035046e071c26c82f5201a05420a2c4b9097e19f426f8679130a02c602d848718a9014e08e8121097a19f433c8f951f0e0ca46b781210cf219d433e84b91f2a12f47c38321152612fc28784a316b63e3c7648f9f07321ca4148896f007614dc70d8e8d072e196c6da82f500a6022c7d190ff0f0a3c7438a81c7016104760a281210cfa19e40dd811d082235bc03a8976882304740dd8145024212fc33e8679127610645e3411d828a06ec08e85310821106620a841317762f040cf865b16a209b45c344118a1607e425e84b908222ecc20c8389007a076a20cc50b125d104609084bd097212fc33e867516fe0fdc53c8bbb16a21b1c17582171cb1047633e86791e9606ec0a28121097a12e425f867d0cea19e47b6811d16061cac5a8826d170e196c5e0841107ee2eea08ec4bf097a048433c814503763db420c811d0a6329e45a8826d170e121e32d8290823b12f425f86751a86121c08e441982da0ca475541bb828a048425f867d0cf214c42bb81bb1e9609c41378af315f6067c32d8b11162a10447b641bb8aee048425e84b9097e19f433c81bb0c0a10644b78fb8883312e42bb8675097e19f43958531028a048425e84a30cf209c41378b450cb62dcc75d8f7b1ea63db40b683e1025a104c6b384190e7118167a98f6d06423d822bbc605028a048454984bd097e19f433a857724f60fdc5b7827107ee26541de80091f1a085c72d45778cf2142c5498121028a18142bb88c68c0b19e433a867d097a05143028b5b04e209bc09084bd0cfa19d433c927b168a196c5b984111f6a2e147ed4a79897e19f433a822e8c0b19e433a867d097e12f40908531094618144a4c50b03f224be40181f6918f047c4cf480382fe12e425f896f072e231c0df412d807604b220cc7ab08321e1e1fc82908c0b2a1c49d83291a9a35bc6c8803b04e211f4827812c8aef0ee420a8fc88a63142c25f8679031614c42bb81f9023b048454984bd097212fc28784a30cfa19d433c811d1e8a2bd40b08d631e1a2524148411d823a046c29d8191100618143c38f5306423db23c3cf5d0f0e3d32401cfb902da356c6b2878785ea200c23e46058c0a3cf46d48161007a06b4782460585ea1e2c400847d12de36ba2bbc1f91d75151676b8f0107c23bba298c4bd0a1619d433c85311eda3dec1f08f528a63062c0fc44879ab60f846b24145897219e479b41218972143c33c814502423cdc5d44121828a2a4c25e84b90a1e19d433c812115760d042f791ad156229e42988aae824319e433a867d0a1e12fc25c84bd152605142bb82711d9219e433a867d0946143c25f850b097212f454981450aee121c1388f95024212f433e86750cf23e943c38f86890f09c47ca8fa51f0e3e7c7648ad30076046c17987890f161f844008605090e15141ab83b3079626a2363cec51d7a0f847604577845e2d7c1a085ef235a2d545758b530a6314ec4974145952612f425c84bf0a1e128c33e86750cf208bc50d8b57028a2a345b8826f167505165ab86790cea19f428784bf097212f45498a1b055a128c31d8b4d04e205147c38fa51f3e3b2416382e30bfe14dc29881091c5602bc3bb87851fda3fdc2bb86c6969b2a541358f871f3e3b2429b853921b905165ab8a930cf219d433e850f097e12e425e8a1b094609c47c38fa51f3e3b2417185ff0a6e14c408480af0f0a3fdc87f8f1d028a2d841fc8b4c96c3058c1488d6e96af195432d86750cfa143c25f822f143618ec5d08b6116862d5a5d0c50f0caa196c33a84bd143618ec51d82c707ee2d0c5eb8b91889a180c5c94b719f0e3e7c76485370a7200ec8194b5b95a63e525a6cb4d0cb619545ef4b4d9716194c5c84b43858e118c7718dc296531ca487f8e95046e3cca549c6750cfa12fc1178a9295a747e47d24a938cea12f41fb850b15a62a4c5a686790cfa143c25e8b6b16522d0c8fc8f9496872dac5ad826f1686196c5b884111f6a2e161f38e689653142c2878ad316b62a4c5a686790cea2f241378b430cb62fd45b84ad38cf2) (ReplayFast.packedGroup 6 0x62c40d84cf09ce0d5c27a8d130a1a133c265870d09f618142d587ef1d8e3442386c7c706ae107c0c587d30fa21f7c7fd85870e1a1cae28f85ad0a851c363868d051d8e3322386d0d70e5513d63908cbd0a3e16b4957860489e7181c18f869f087e10e42198111094613d4252881b1e4e1c84679829f054607043798785044a189412f8ce31a2e122611c8a9c84e7181c463831f187230cc20f81c10f8e1bcc13984f5094a129c2798c3b187e15743128ade84e7231c61c878f04e612243038c330a1a139c61e81110996206c614831f0de60f7426781c10416107c4638c39054a0a6486b834f119a06f43f187df0e1a20043e984fb02d2182c6188225187d09ce08886071866132c40d8c29021614342738c3d087210cc34f843f1e4e310426781c104160c7c02388c718721e1c61a90d7119a30ec3f187e10a3e418c3d885eb187e120c6188169047209ca474cc3b1d8e30ba466c50d09ce30f43e38357083e062c26588c718720a9414c90d7069e06f461d870d0fe1181e303832706560c7c3c18c368c0f231c18f86070f0630e2463c111097e1d9244ac04f0c19223e1cc8c64911700bc71a481b8d3e1a74474453f8fbe17f429f48038892206a3f7c69f0d32334c8728cc88f9716c466a47b38d3a1a6c276866a8f531a7434d8d548f1f30d43c3c32d186d15162868545094e335a2a2ccc90662151427e4785894a129c69390d71a111d7e26a80510ebe331a3b4d01b08351d9e5c78ba68ecb1a7c34e92a48e8f010c0d390828dfb174c37e470f8d3e10fc21c84331e4e33f2014c02900563112322ccbb000634440288333102d161628684cb0d3e10fc21c843302223c9c27385851a5e16b400145858a1a139c17485851a4a32f425280510c8a0ccc387458589960ba42d685b10e42341488b85850e8e314485b80291a220ccc839475f8ebe12a427f475f8fb242dc306474386ca38a239ec5db0dcd1ce61998cb68e570e646314721996a32cc86b8cba8e2b32f4389c5c519851bf634f86990df915de273850d0aed1c3e6798d1309ce1432386c69f0d3216ac2d68c3b0dfb06a48d746c7872e30f2306c32b2179181e1948d0e8c0b12942d684fa8b83190c6768cc1046e324a191c5c119e60c8c68045e5865a333a2e0c327065a33c22bbc39719e115162d8853189ce3352286c69f0d3a044426584a089b312b41f0835d05d912ce1d985370815121e24389a30a7a2622243c53b0a722632214c3e10966182a20dc4d509fd106633a90908823135438644058af23762068c2b30a72102a063c34d210100de063803701a21c8437e8ffb0e761f2c0954343844a183219ec7130e8506ee19e81bb008219f418f909885eb48440b381611a9906ee19e801700a6137c18f8517000a19f433a867903760d0c01f82910c9a196c20291550ffa128417a85cd0a6a2c0217ac22f07ee3d847a9831f06423f6c7348eef1652084c1f38b3c83770c7c4a5833d05ea0c7c01f802703750e261f28a8e8377014c26f85170bb2001433a86790e523dec7888ebb1d1608dc0dd42f580a6137c18f85170bb219e417a433d80a6137c18f85170cf2076c19e83430bb20bd617a8f5306523db217ac05309be145c2ec82f486870d0c6bb8d85064235fa1a1c343065e0ca47d743439f6a0c947e4433d8cf2137c33a8053000a076c18f851706120c1c228833d1b0a3f6c68c8e3b0e523ccc74a8167046e0e241a183ab0e7a3db403c8eef005a06c21c4c5cd1ed90cf618f81db067a0cbc1a1c34300a60c1c26f85170cf20f147b0434380a60c24183845109be145c002867d0cea19e41a185cd1a1a3f4439e87291c7601e42f28f2f0a1a00240b381b0867b014c184830708a2137c28b80050cea19e46c88c431c761ca46ab8d3f00ae08dc17a83430496170439e8d8f00f213646a6821302c209cc3b290f885eb19e46b341f3912a10a446641bb82c206c20a8c88d111e09ac445414582c23c42002c6790cfa33bc00281451d4a35ba0a2c67d0ebe001419c8728824300b48624079834e107a002c67d0cf23d2c33c867d1f0e3e5433a8fa5028a35bc8a4878f0e1e00bc09081bb1f1e0014746804f00fa01e405e80bf1c3636d464f8f1d02c63b240d391b8800b19e433e81bb1f1e3e1c7ca86751f4a05146b791490f1e1c3c01781210e5214448818f1d00a200147d183a71c3602f403c400580a23e1c7ca8fa522921e2c81087851ff62b4c26c81511d9207cc10580051cbd07ce7c78f9515a63e1c1c792a3035236d41c483f71f3e0d7c2d78bf28377014c26f85d9067a145a0a8c1630f6605340c581c303e5051609086790cea19f47ca8ad31f0e3e9402984df1e9605144ab8f8e828b1e1c20d84b30f5240d417690cf06ba0d7c01d8f9f1b6a432476441218cfa19e47c38f9500a6137c18f83211f1e1fbc7a5405382a202c40298121152612f425f850f0cfa19d426f86790e520a440a2865b240e06ec190800900760bd42f281b11fa10bd609081510cf219f425e8a9300a6143c394814501620a4432d84df240e06ec1908f8e83773a3c79081bb046e3e1a0ddcfaf07722a620a2c145129202c20a2c053097a12e425f867d0cea19e40dd87670e6e0bd47cf8efb1f7605147f242f5816219e433a867d094612fc25e812100a605440dd87670e6e3d4c1908ebb007604a40958db112de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2eb45a18ac884cb0fbc12ac3e117e50436342851481bf176c4974003821a000c46380df0d321a6c69182338bb61baa086c8c719a2000e001810d0aee33e2086c00301be043411986c6821b000c06f810d0c0e0e5c69682550b5624bc698425584ca32f426a825484cb43fc1288d2f09a6095687d8d12829305ac0288410821b000c06f839719d205cc34c869b021a16ac3758d30821b344c139869f0d3a044408684c9094232042678de2821b344c69681492291000e06f8003094a13c413985ad09a208cc1328255198e30bc6629225005e0d8c27e90350fb242dc66790fb0f6e41cc0868cd684ab037c132823309a2000c2d6825506c640d423b8003094a09cc088847d02e613f43e887d91ff642dc2a08cfb0992206c3878785196515062528273005e1d0c86d85411a2a1324390454184e600bc86d835702e61edc839860d009a0434629874718c9043608884c9021911f666f8ce30f6e31d223bc0df000609942d684d1046609541b190350a3e09cc23b8cdf2292338a23bc5fb094a13c434c817308ee2b8457185db0d2111de2fd843d08660fbc81a870d0bb622642fe436389a216b428f84a504e61f4c3f484fd217e05cc2a08cb084ab000c252827304aa30cc00184a504e610cc21e903520de1d0c60f81a70dee18cc2648c37041630fc1f0847d07de0bb429e8c430bb62c3a132c23309a2000c2d6851f04e60d8c3e987d1206a3fec3f384770c0e15041328c33187e04960928c228a83201c39342658c0e40d413982650b0e32cc65f812518d90996001860709a209cc4478265021605ac02890f9046a1502303c69d0d3225222a0d03509a216b428f85fb0a821ea433d870c8a8317ec25284f10a8217ac897889b1132176c34345418732319a23bc273185e043c657816b0ebd0d8e00184a504e613e219fd0bf195d0bce81a87d30ee509961cc8c58821b206c6364003918e1e1c1cb810d0dfa33dc69284d1000633dc688806d18fd04e6867901b1c39000e37e8233187600bc139869f0d3a04443f1816b197613bc87f8b89116a08d41288c8f1a4e000c68883fb04c90436152829f02720434657816b0c0e08ce19f87828273331c09c84a904e6335426884fe827309cc3e9903519a64324623803521b60d5c4d185cf19b9043e152829f021b413439340df89f6037c5498d0481bf04e467888c71a0612a413980df1a0e11dc3b940df81be33844638d03027233c425482730d3e1a6c2738acd021a16ac2d48cc9034e075c6258cb50ed21d0a086c8c71a06037c6708acd0f9a342467882730a021f4c81a812518f1037e4638d030f9a342409c818b19e23064139869301be32d487f8069046a0944685810d1a0e3704664410d89a617ac25482e30a3e16b43b986390fa61f4436286c30fbe40d489791310e5615040868007021e19241ac83630d4608cc17940df8f9a342409c80df19e111de3e990350e862a0462540df88ee04cc4638d03095209cc152843f054610f40888c79024a40d43e987730836341c0b58cc9186a0e9c0d3805d012a037a23bc8c71a06135408584a905c609cc34f843f0d3a10e421981111e4e12846858c7909ce17ac09284771a0d1f364638d0319e21a7c34e86990222132440d84a118f2133c49d8cb519c205a40368d00827333c44638d03095213ec13982990d320a8c08887cd18962afc68283650e8640d43e98a7d1a12132453c81390e0e206c5638a7b250632d429c90bf186929f667884a90e8640d43e985fb153a33843b98d0714fa2b360b98169199230d46cb8cb4957f1a7c34c8d52953b33c41b28a9d0bf633c42198699087a34041f783e117ed2a7667884a90e8640d43e987731a0e0d942fd8433087a343454e867b1a1634041f784d307c213e429c8b06953b2c2c29c8cc90b8a300a3e6c8c71a0633c427d82732192010c3198d050276082c2648d09153a31e41f381250f9a12143c585eb1002342c686847d0cf614dc29c8b0a94fb342467884330d3210f468083ef07c22afc53e853d159d121625481250f9a40d42428254953b010c09d863305320a8c92b4a938ade3322543d0150e852a060d38cc894f3132409d8139007e33840b98c349353069c0fc49a38d3e1a64961456f8d3e1a6426281a90add262668890c918991d0e01a8742930b0d741af896f98fe4324622495787c2320a4a4c4c9127708947588636912f365c66345fd912e17f456645c78b8e2332390c43f087210cc21e86fd0e4113b634e869b09da0944336493395762ac43018a8c8e43344437b8720926318fc897492f8d321a6c37548f3997218ec14f82a319ca097c0b382391535233634f869b03ae48da303c60718751fbe07c8c428fc7339c0b98c3a8f0f346c37e8cd08f0b059c88b472186ca3132386ccff1a3243dc69a46078dfa30ba27dc43f08660e1c8648384890713cc3e34273863e120c3c1827289eb231c66844f3887e10cc76380790715120e24188c70c0e33d421c811108661a7c21f84cb1e4e348440d8cb9063e1bcc3e381c109e613d468f44f38416089427944f5887a17ec82e44f38f1a3392241c607063e0cc419984f309ea13dc0b9816b19e61a7c21f843908660444023841f0996070428687c70de6062c40d8f270416139c1ab83dd0e4232c46608cbd09061fc465f87e30bd6434227ac11119e6107c265850d0f8e) (ReplayFast.packedGroup 6 0x1f2c6628caf00a2205c66c4079800e000c265869f087e10e421981111d8e30ec67388c710363c9c68d864502e6161201fc4f3007e0dfa015c007017e334c8648c46805300ac01490c918fd001e0038079185e02ee001833b0f0501e64638078811b0ed4601407980060eac279837f00f2120c00381c109961a7c21f84390866044440d8f27067630a401f8c1f187230c4701836102d22b12003c52f0756000c2868007011a0c3c241408d8756000c28688c709ce1782003c08d09ea0eac00181c104161434279837f007e02ec2d7812509ce001a092c4dd09be138c6978ce90f1a32f205dc003075613cc1bf803f011a132c08888c70d3e10fc21c843310363c9c4798d20811b01ac29783ab0006143427885b3061e000c139843f086610f43e386f309062adc1c592250686417201fc0030996011c219843d218100e603582a5053e023491240078b6616bc68e400380060eac01f872700d211dc4638cd1022200fc40d84a321fe00e4463800700d6000c1d584fb04e616cc663835d111640d43e9813b244a094466c84d309f100fe01f8cc7000600e41398007118e00fc66885b3111640d43e9833e807f00e44638007000609cc01f8cf5005e12bc1ae8e290f121e7405d86990d360f042d586eb1a4502ee463800700060eac27d80bd017e31843a38c4e807f00e40038003075613ec139869f0d3616cc252803f196605ac85f81490fa2070c7fd80bb06c2312437b8747091a316c2c38cf90b52171467f40bb918e001c0358003075613ec139813a807f000c01c85b3000e0eac27d827306ba222c81a87d3217e00fc0b98cb10c0e32fc05d82f3196d02ee2688265197900fe13980070072000c2d9888b206a1f4c85f835d075613ec5618e1909a21c5201cc8c7000e000c1d584fb04e61a7c34e8111007200fc67b8d1b005e0d7c62880bb1a4a139c25084c91a4e049465d84d502d60144669874718c602f403d90b70fb23b92092c03f017634940348dc119a502ee01f8cd3007e000c05d8cbb0e4e15cc1d5805e817700fc001803919ee0d7c62888c71a36001c01783ab09f609cc0b5815d18c61d1c669403f8072000c1d584fb219215bc01f835f188d00fe00183ab09f60bb201cc00700d6231c00183ab0696231c0038003075613ec139843f155e00e42b78d1b02d632ec39384ef00d237040ea84b08073231c003811119a2334c0b584c5103632ba01ac5af0fe1001e4638003075613ec0038125006a30ec2b78c2e806b095423e8cd304aa0e2423e803518a202ec088869d0d3e349427384a10992349c254805d007e000c1398dc1034e32ec09b8039041612144c240bb8b5626a4669403584aa0e2423e8d1102221a7434f8d2509ce12842648d2707c23ac4254805d00060eac27d82730d3600d41af8e13206a1f4c1b185ab0b52334c1d381c31b82318c65d805501750d8e13984f909aa0d8c65d447d80060eac27d869f0d3a0444262856f0a6212821c4c69f0d3a044467b8cf9098a139c250425580060eac27d825519ee0bb62b78cc684ab134400185b104e612a427c87d3206a384c12a87b712dd095621f8439086610f44c44125800e000c1d584fb1a3615bc6684007800609cc34f869d0222001c092825519ea347427384a10992347c68784d90f16408407a80fb191a31f467282152241095612a8cf902221a7434f84e70942132467d8433087a33cc1f78897196603ec66f816919be0a641518c7724ae08541c44255800601741d582ed0e4e095423bcdc100bf075402f425582220bb440d84c919ae0444176881b099210f421983ef00060d742d9852f075613ec23b85e104aa344a23bc36307ce0f8463d43638e4e16645f942ed800609cc34f869d02220bb466a84e70942132465784d519ae333c179c47d09b10bb613982ed197a03d407d8c91101a33a2176c00306ba16cc25283ab09f61a7c34e811109ce1284264803904cb32fc219843d07de32dc1f0871317e500e626a81110d3a1a7c27384a10992000c13980390de2388a01cc27300721bc413982ed12ae31ea092c00700060eac27d82730d3e1a740888c39187a30cc273835d0942132461f82650e8a1f4c81a812484cb30e426a84d3185231040348dc104b6489409dc34b155d001e0018273000e30e461984d1185e04ec60f847d1c2504ee0018573075613ec3a3805e800f0d8c26884a5000616bc28f83ab09f609cc09d84c904ca001c3b987d30fa21f7c3f382f318b61d1c62483610fe2062c4cc858285e7160c0e181c70e4e32ca003c273000604ec264836309a211dc1398003000e0bcc81a87b719050bce17984d8800f000c1ae84d1094a09cc68a800705da11f681a8476800f0d7417184d1094a16bc28f82730ee61f4c81a853f000e38d2132c5af0ae614bc1d58433087a331c2f08cd706ba0994667413b86c600fc00185af0ae614bc1d584fb04e61a7c34e8111094204ec23e81a7198e17841ae830f17a111f601f813b03161294001827308fa31241b087730faa1caa23ec03f0276062c26884a5000609cc1ae872b0fbe11de3e9874486c700fc00185af0a3e09cc67a84af06ba33441b1813b0dee062c5438c4e86c7132468f800319ea0d74257803f0b5e0eac27d8273086610f468783ef07c213643c4878b0fc220043f8818b026e082c305869b07c22fe434c8bf70bd6)) (q (ReplayFast.packedGroup 6 0x146c85490b307de0e142eb8ccf1992334c6638cd706ba0c841f08bcc813b0274090406d8baa24ba002c0bf000632b421c843d000a01b40a68d2302ca330c40e8edb0819053664280051a6e02fc0018cad053210cc34c82a3087a13848598d350462085c0a68cff07ea0f9c5b788b10eca12e46958d19025b17ac25a842916da201428586ff16d614e4096414d990a000c6568d35042e0a8c14c82310d3e1a74219843d097a128468c83f307ca22c208ec4c7103501b668c80051a6e10e414f82a3087a047467f806d192a10341fd881d1986099c1208b8b064e0ca46918291188501b608e8cff017e01b419487ee80db001469b811d00da348c270869f0d3a053444884a0829b33fc219843d097634d41f783e1156101b667f84d300da321208ec005023a13bc2708d23029a070419980f518850706002811d09de13840a68cc304ea0704621414d9a6e348c6618c9507f609043978c84823b001469b8003195a10e421e811d1a4612ac0a6908b0fa23fec2408c95081a42ec40e8cc28903001408e814d017e070462182751712330a13ac003195a34dc69184ab211600b43ec90b72281070607c80be829b001469b811d1a46134c05f8439087a0ccc1968c431a1a01741cb908707320c746988d2b18d210343028edb0fa2330c7fd81c700aa053208ec0bf0d3e1a7425e906709420c7400b8309225a10cc3418ff4800b02fc134869d0d3613ac3948c9504ea348c00284ed0d4619ac66183f900ae047489682351a32000c6568cff096e1204642411d817e09a413a8d23000a13b46618d19000632b40e08163225a310c66e8cff023a18e20e0c0bf04d209d469180051a3213ac0018cad053210cc151843d225a42cc67f83ef1a6a321411881c121dd09d605f827501f6310a13ac0bf1a321ca464a8003195a00b41998171009e01f485b87d90956106c661806904b502fe0018cad19de19c4621816d04ea02fc69184ab09121ea43948d19192a0ccc02790eb1296330a244c0bf1a6e1a3c13a867121fe33bc0018cad188605b42448cc2817f33bc0018cad0ce2310c0b682990546346433a8d370d8634d4115868b042617ac45e878d017e330c67f84bd10351b0e25d87650cea34dc3388c4319de000c656811319861e341088c848ceb09d46778003195a1a7c34e82990546137c35180530cea06ec2508d350456084c45742758ce2310c3628d230d86044c40d8003195a33bc016816d046a06c469a84c719fe0cac40e83f9053e1a6434d82a301da325413080790cb61c2c68c8bed17d6418c3d58275083a1b1e2248d408d8b1b0c089881b19de000c6568671188605b401684bb097a34d467f81ab0e7641c48a48d188d870a7c151825f0e520972351c69d0d36486a338c05d053210cc6f981048c930a6421992850209191614f82a30c76097c7134639864234321bac10507e20fcc02284c706ea0c1a319c3bf1bf502c628d84df0162145a303c56d09860e1a0cbc11b032d0d961b992c50d7d0d8630383611b720d746db436186c20d947d346079f8236ec1af8fb28bfb187c11745b3877e23f226cc2c708c2112426c45938f7203143764587877e11d22c2c4611be115de1df8405859a10122b7ce1725b63de20eac46103a91516899816302e23cd22a0c17302de3532298cbdd0a6205846a8453f8006328464e83e1195113f615284fc8327064c00445319e0605947a1450d858a0b7227ec003037113ee7db8f9c89f30ae472144f58a6e16da0e0c3e1038113ce1568ebe89b30ab4211435986b21c5a267c97d076625e21a1c27b068512be23784a98f2a1efa1b1c2d306c512561b782da890b00c45f344838ab23cda23ecf750ba21afa23bc55b1cdd0f062ac8e6e873f0af42ad86b887130af43ac43798ef244fa1b1c59703d10d262ad8592868b0afc082434383fe0b44926433f855a367219bc2b1200e1d32179c2cd073d0bb61638b1c84e70efc23942658f7a3fbc3a6425584e20a02128c3b51bf50896168867083ab0ed423941c187c639b20aecaf710450526233844082771ef423a413783de3722092c79506cd04761a485d90a35035624684950ad502fe25a803b023a10a203dc04d017a0cc403d4079809e01e205dc4ab09f901e60169074807f18ac1164039856614e422486aa80570de42e783ca800f2b6460784f717c5000e0018007005600fc1ee8038807f00ac003803f118e340a01fc02b000e000c286803f09ce341a01fc00700563324003802b18f2000c0e0820b04e63b1c682877301aa1f4a01cc37f09e63322015c003066e01e405d803f0056000c0e084cb083e09cc15282990de643541a78625037a2ae401c921c817702ec01f80030382082c265869f087e10e42198111118e206c7938c3919721e34690403f80060704015822500f200fc4638ce480f3000c1a28782807f000c0e0802b044a132c13981111862206c19b8cb10de605ac3128ab880731a6434d873c8057000c2658433087a0fcc0238f2c805332bc0b48cc4800f02ec00380030052231c27a8ec71a3500a603c83ab000600fc08880030996206c65780030a1a070405f81110996206c2788039005601e411280070756133c1398051005201ec85b87d90a8902fe001800711d101e603c8c2f00061434277807909ea01e4001850d099609cc34f843f087210cc0888f2709ce) (ReplayFast.packedGroup 6 0xc21f8433087a1c6412583ef193a14fc1c28ca506ba2f32038c0030d321a6c0388233001101c62eb871900e21a6434d816d04663382038c5d70a3619fc00182a3053208ac34c869b013a08cc6808d090fee33c2027c00d009e1a6434e8005000201ec03b8433087a01c405d84bd07de333c66b8057185e331c1f0832916a9027621e843307de1a64675809d126502ee33c807b053e0a8c3b2811304be044c662922102a101c60028001087a1a6434e807b00ee10cc03884bd07de146c2ea8ccf19ae332402b8cc7185e0f841978b54813b338c66f8329186101ee0018299054608ac573867f00e31d9424c851880af000c6628c990426335a027c00d00020014001869d05320a7c34c82a301ea08a402b803d035a0974027807100da01de33f929480e310f421c840d00060a8c14c8229198a333c14f82a304ba322466c823b07f62cfa036c00300da326c654821518d501b640f8213042e31d202ac4b900a9015e219905880ab17242b4404f8cf21a8a006ccd10006328c0008ce5000a1a7c152869d053e1a6c151800d187205b4016804f1972014402b806d1a42097c11c906b111a2a843a087370356347c03884a109ce347402a8d030bb623cc2bc8a85073207b2038c699153e000c651802d0946131c2608e2519ea346c19285391a06176c54d406d9972000c651802d19ca05b434e829f0d360a8c39484eb191a097411b866d0ce606c468f4057800a0004006804f1972000c6728ca3187205b414f82a30c8a34843948c8d04ba37b2027c003194630e40168ce502da1a6434d8113009e323402b80790e1240d439b82330356340c68f881b0006328c26384c119ea492468d40579872037c6818055865e343a027c1130006328c61c802d19ca05b4084829905461ca440d8d210946343c0278329065e33d468184c70986171c1158d1f0d1a346c68e8213035617ac45f84d70a3e417a027cce51a1e000c65182990546013c67a84c70456347c346821316b9013e0018ca302da365463e400d8006328c0008ce5000a037c07a8c7d191a084400680379b2e017a006ccb902c200da000c00d00da001400080df19a100ce21f8439086610f46268327189100360008005009e00346578033054a10e414f843d103a1034826824f11b100ce33d84ec801b00cc084800d0d3613540b280fb185e41fc340867b19ae336466785eb0666224c55e84ff0fa61f448978ffb072e1dbc2bd8cd4809f001406f80008067000c06f8c98801b000c34d800c80030014001869b04ea0004006c4ab094a02f464c8619194900060008005029a01b404e825b04ea013c019800d00a208d4001805508361f6485b81c700e232aa02ac275000a0534036809d04b600040278033001a01543e9841a80ab01dc02b8275000a0534036809d04b600040278033001a1354085873700aa44ba03bc14d04b609d4000804f1125015e002814d00da027412d82750002013c019800d047a08fc26a82690d261a6434d85eb0c7e13fc5f68bef0fa21a047fd8c1d1a5a2eac3b781c5055a3c5416c4055800a0534036809d04b609d4000804f0066003434d8abd09aa000c34984ff0fa21f647fd90b70ede15ec0be8d07194e306c016812b0f8601ec1578226801b08d402780030d321a6c64b8cb5197a32bc08484ab0b62015c26880bb001a1f4c0e38cc100aa44bc28f8cbb0ba21baa02ac69b0bd618fc65f868117d9013e001816b02e2325a019c00104ea096c002806d029a02740018033194e32f42558051029d00ce000827504b6001400186990d361344027805100aa43e40198ffb1932002465587d10b6219ec85f86e70ba23292027c2750002096c0a68cb500ae013c07b8c8680af000c64b802d09a216c485c80ba80ab1344001869b00a243e47fd87d1229a00cc64c8009195216c430c90bf194900ce255814e800303ec13a825b000a01b40a6809d00061a4c6178c35185230f46138c1709aa16c4255816501761f4c3e887371ff61f9c02a8c2100c600cc04b83810002015c09587c3184a1ca462080770522052a03bc2af001a042c0a3823f03fa01dc498858080ef148428f80768703000c613816509aa02ec3e987370066018c25584110523070c84241c78cf61ea2019c003184e1a7c21f84330d32307c01981290f8630ec0c585d10c0e15a202ac1c700aa104213ac06d04ea01b40a68003194632e40b189ad04b701b412d409d813a334466485e5013a33241c08cd1195e1a7c152869d08720a7c219869b11ae0a4466b83a709ce078c2d484a123e616f42638bd319a60d746634291800632640b284ab09aa0a4427f438199a2000c64c84ab195e059426a868109fe335c148c7d30e6e167c639409d8d321a6c2e286e70d0219ec07d905b013902f600184ab094e32a204ec0030d3e1a6c27385a90386096c04e80bd1882309c6108c2909a612ac02a8165070102f605e84ab005a05c41fa87d105223fec3b78cb487eb106c27f84d319810a463e887d91ff642dc3b7807b18b102f60018c97195232ac0b5876f1e56453204ec0031946340c65c8d2118c2136c02a8c3902c602f404e425b84b6340c687832f04eb03ec61c425b81f607063c78331066634020a6c069103a10e421e8edb04b6103202fc05f0e4d0486219843d0a0502fe340863080db001403684e10d0a10fc219843d225a))) (q (q (ReplayFast.packedGroup 6 0x1c60bf809f01663b32036c4a906cd017e23386d480a316848bd404f823e210a026c0850106009201dc2bd259217bc81b854f094100de27290370a46377a019c44508e100be17d80a5070d00b600c86ec80570a8c34c8299000608a431b4029808a0dcc18584c70d7d003626a805102da00b403e84ab21b1002e23386530da90016020805d06760c7479490f5060d00060028029001a13c4000800b00e2252c346400b800a0004001869d05321a64151800b098e08a4318400b800200ac00182a3053208ac0368b5c800b00ac0148113001a00040028003001632846718cf3103600bc38487d3006e1ca46458079006500de0018ca119c605bc255908b1a2d00be0018ca10076338c0b784ab0d3240d439b80af21be04ac03d84c11a2238d429d853d199e34042ed8be8801700ac014800d00020014001800b193a32640018c9b103a0fe4089881b094602ec6138173005e00dc28087d30fae1f6481a87ab216e38a420e860d00fe01341da902718ad00de00185ab119a329c26885ad027232942608ca8801700a4089881b0056003400080050d321a6c01b80bb009e017c2d588cd001633e42d8823319e1002e0b784a30076002c05890df0e761cdc85b87d31c3a422c2688c3d1a5e22543948c90816316ac2518699031602c4260856d1a5a0d5c268901d21b502c621f84330d3202c41cc8385021634942d88d04821714e476740b1887e10e434c869b04660ea202fc113103602ec027816f09461a6428087d3206a1cdc6e2805f17d231dc01d8e2921be0d5c29e818b0ada31fa02fc5db0b8a017a027c4a319be30c401d8171009e02c42e885db0b8a339c6708ce906ba13446f340b18076013c251869917d2233467484d1027238646f38ceb0fa6130439b8ce70a7a437a027c5ab119a33a426885ad0272339c2608cea806f0004662802b001a05bc4d6402b80520034002802b006e0ccc1938c330176331a01bccf3065600ce0588c3680570014000800d005200cc0158113006e206c2618d11009e02c605d8cce809f000c650816f038230dc1cb802d1a2606ac26890770c0900de1968333009e02c40e08037199102c61cb8c3d01763352027c1131036130c199804f187602ec669404f89a20cb41998033005617ec00182a3053208ac2538699009e0704613816f042618143e987370252049c60f818b185e0dec2ed80b0809f02ec0858cc88067048405d8cc48057044c0158ce319d60c9c40d84c719bd00ae019832d009e00ac089881b0216342426383228217043c05dc6990d3608cc01b4033809e00ac0898003194234540b78071064613bc40d83970982344c68884d10b5a147c05d87e90e6e04a494280328177016c2c181c302b501c6089811c809f044c199832b1a2a0474679402b822630dc61f8327023a30ca014c00d0002001400182a505320a8c027802900e2070408581210176051c6138c37187e0c9c61984c700560d3c1148c231876307c0df812c828f000c152843f053210e421982a3087a0ccc1958ca11a2a33cc263802b069e08a463d8d11037e3134096c211032229d2090cce3066630c2085c739185102ee00182a3053217ec115804f053e042c613821301761ca412e8c25046e2a2a085c00305460a642fd822b009e0ccc650802d00f606ac08587350e523fec2938c8a8213118440c88231fda1e5c36585b108e5037e2fd8d4080e30014000800d009e000c34c8abb05460a641148a8d00da17ec14f843d0866027412f8a950d362af41658ab515461124135833e805301c400280290b8a176c2e8800d054a10fc14f843301be0c8c020910d03da04840f880a70715037e0028001001a013c0018299054603d483f80df045219cc0368a8c809f000c084804f19350426001816f02d2325a014c0f50002000c0068029000a0a6414f86990d360a8c12e812d152a2aec55e80df156a2a8c31d8109180a0ab4115882b151a1e04954412d8002003414f82a304ba000c0148299045233146678caf18e6322458c841309aa428a084c6730f51037e34d8abd053e0a8c12e8a95087210f420685c1156502763398571211e0fc2038c92f0009013e0b78165196100360008005001a013c2eb851b0cfe01b4038407b99c6084c68a4071801a013c00285d700e2146c33f8433087a027425e804100f502f68868072813b0034002804f0bae01c428d8679000219fc324809d049610f421983ef00060a8c14c822b087e1a6434d80df01790276151829f04be000c14c822b0a7e042408583e119d632fc04e8d3282170a8c14f825f19c632dc04e8d1682130a8c14f825f19be32cc04e8cfc81bf2dac5b7853716c608cc1c240bd887a10cc1f7800305460a641158d1119ce33dc6938ca519760f840b08a8e816302c405e8aed0a6e2bc205ec53d0a722d9a058cb6915e614ec5bd4071801a001402785d70002000c14c84330d320a8c21e80711862309c61b851b016219fc620822b187e084c05d84e3219a145c61d84bd07de30cc1f0812d16dd02ee6208003184e30c414f82a31852097c04ec161207501c6006804f000a0004038407b87e60c22038c5d70a3619fc03883ab00f6027419783250e3233ca04ec00305460a64115843f086610f438c824b07de0e1404e816d02c632c4466805e813b1a6455b8abb12662abc29b8d2680f7000c650832f0756) (ReplayFast.packedGroup 6 0x12b4083846112fe1b2c602851f0b5e135c2f5882f0a65013e02784e70dd60c8e34d802304430b4c11081f8836720c4441885710c621ec42f83bf1bfa11245c98871036617ec8fd885b041e21b2011c02303ed0a7e34d82d12021008e011886284430aec808402389ce07c401188830d360aec80882c105a208842808b930bf60a7c42b884f10be216c43f814308a21b8c5ff402383e2139c01188d51152212c48583230d6a1de47f7822111d6113c5c980850bf614bc2768101053e23043a688f71fea23fc4828385876a37f2011c86309ce220c0f883230046045c08882bb044214046a085fb04620e12280c44911c10886053855d09d9008e0f885ab0316139c00b8107003a008c0108849105a20e435a87770ef21dfc7f68fef0f2e210c2308449180a1db4365808508e618ec26b85fb095a17ac2b9857b0a5e0eac4228ff70fba150c1ab83ad107e1444276868d020203ec11083f3199610d488444ff876a25fa27ec595173d13be1df80d088db1124236874c8367005c08a801d022e044401082b7036608ac1608bb085231124018846905221de47f792d5114214f4473919d25823f5a276c11502220aec0df44eb88920212273c0cf10611396054810e8323044c088819089b719dc8fd44d58d1a175c34544d38b3647ea25ec9931dbe1b5225bc2051da912c63f087fe84c3193c1038260818f0f4c06344ab88ce0f448938b78894f187436944a583de403a24ac2bf0e451226233848888fb1b8c900827b0caa16242c7859b0d150dbe1b7925888a30aa423e443984f210e20e2c451038900ae34e802a805f1164017448981da4aea23fc00308fd051e370814682c3114c0b0413985a604e201fc2b9007d121e22b86a6883312ec20c4299853213f2240c55123150836157820c848f0b3c123447d84d61d8a21fc2b7001d10e61679162886f11943fe4429858a255220ed15519990e9614d83a48637126418d441b8566456a208c2791661050613e8140881709ec95643fb88ce373c08e80ae87eb119c05786d887df1b7c87443a98dc22e521c5c61d057e37e48b383f71012043a1c3c44913750d260bf917c86771254238425f822e044c12f415b857a056a177c699258d07ce08b81110d561a9415885fb046222b20e3c2d3054d043624c84930219056e2ad81d082a30af40ad40cf819e05420dac4610f35033e160834910ee218c0e381f302220af40ad82ef067621ec443886908c2111c6fd914505521f1442d80cf03690d260e381f305820cec16a8349070b21dc431888710d2216c2308447068f0ed41a34381888e0df61548632869309dc0da433b838e0af434c8115022e0a9c0f9833b1e6e156c087804f05de0b4c960811325ae3d841cb856f10ad0d1e1548dfa86771b7c43f429186760a020f9c2bd022a04442b280a7037d05160898111247203ec0a241c7802e008408780a9069a040407f84990926007424f81c7172a156437283c51bd20d2414887af0a320d1c0e281f28523043c00b80210152071c1a480ff172a040414885bf06cb044c08883808523127424c8493093e2d941484349802e008408780a901fe2e540a88101003a171414881d9016d0a462ac83c51bd22e54372834d0932124c00e849f0962071479481f386ca006403041c783f2044c0888381002e00840878151038e0b3c05484990926145c1e1884f0932124c28a8113022207cc1488111069205140b7867f1e7e392c7548f49077e085c45d41f38932124c28a811100c2227c45b804f03e6046c3428ea8838f005c010810f02a202a408080ff093a1264249811302220df423485a905aa213c17d85150a2e09ec1e1834903b6064c43d885b077e071c453857912090df600b802101520d340a8849d09320e147ba86bf06fa0e1a1c2c017004202a40a8811302220e1442782fb03b648e21c2c34d093a12641c28387a0ca44221c2c499022604441e1810307030bec427435d855611144bf434f857e116c23e416f82de22b413788aa8693045c08890e6868b48d4704433b919209ac45e4323858e0b1445442fb961214c20a5c113022a052a177c3b5077e23920b4c27b02d1097e13d825e854b0b1440a429f822e044488d42978c862d0a148c68501f648e213ac26b04bb0ab48c286a884b7103c211424f8f02370a125c2c310bd08fe2248470847b11843654239877e37f211bc4491725089e162842284230b4c10842158dea4962108c113022a42920f4c2171c95051608981111d7605147a541e3856614e41dc840a838f3ad472982111e8d07161e4919e83831b2c2d78472835706ac6a141b19d6e3c3c0b18d64835b19e412f41ab82ce3a620c8cea91ab2058c7814187904220943a88781251a0a2416c417d84d60a020b8c2c7110d05be1368271118505a607690ec82c318747fa415b83de0d220a8c699057e40420a7c6ed206d053633387ea82970b3c0f641478a8e051c36d842d086e40dc14b852c828f0a4c14e9037086214b2037d19100dd017e331805e8273165c36e412d8c563fd2094c487127a250429b8942824f07a480f81e2824340643e3819e823b061c177410f88b60d12085c41301770eec23a40b188be00ca057c6630cba1282042c2ad23bd01fe15f845b1fb901f61a682bf08b615943ed80a722fe3f84814407b88c21114380874c80f3194c307805100bd)) (q (ReplayFast.packedGroup 6 0xd5c17182e705ca39bc25386d3017e1b9429782150bf60a341f487a30f2a0d9c14388fb01b6241a146c8ef01b623e2143c3ad050e4464480428781b60c4c46d40db8b1e002a019c879006621ac419845f01b60ed422382e305ca10e40874215842a23c422588e2842b111422388dc806700cc06dc88510f2117c224869505ce0b9443282ad0e2e0a2c211407d889a10da019c87910ca00cc03e845f10fa0afc17182e70906494c37285fb11ea1114129847080fb0e2c440403388be0afc22c82e700660e2c0828097108e0efc2d9847504d21eec3df87a50e3a0ffc60980c2806701f422f803305ce0b94145828d0e2e1114437403388be0b8c17380db109a211c42086df088a00cc7ba87bd0bf62a0a06dc45f05ce0b941df85b308ea1eec3e287a50f020ff41ff82dd01b608ec143828505521dc422288f5118a23e41a188b280fb0b1c22f8215077e211c1c5807d108220dc22282ab08450856163821500fa0b1c23a87c50f02496442a4215a2f20e2c10a88a289270b9c172847109261eec14382850ee1124e17382e506760a2c146871688fb1bac08f4029857e116c014810e8873025c2578368886f0b8c173874d0c061e82215c2ad089e0ede17182e5076e14dc6948ebe883b07fc13b8ed088231a5417382e5049e10aa0d1c1a301511026943862b23910fee7cc8d8902ce3cd21fac17f052a08140dc84a5008600820c2c34d057e121c03f84530d3211040638191023a0f540118117030a0c6a1b2c17f03de4a421a2c55b0dc23cda164c2c91cf5005e18b8455061a00046cf8353002d056e17b8b1302b60f4c1878072864714441e4834a80c7018c6e6430996ee301c3018c1485eb137c28a866f1c4219b42eb84090db50a7e2308a54852311cc2308a7084bf111c0ea424b9ace059c78842498536404a0e0c77f0f2e1ddc7f682c708c211240e084ea84830ab44bf42318fe61fd47f68fef248908868fb8494810b14dc042412b842e2e740954213898214940114017802e134a108c01707e907a600b847c83b7005c1fd406f802e01ba026c0170099014600b8050815f005c0574037802e00da01dc017007501e600b807883b3005c3da41d1802e10720d9c01719b504f600b813c8363005c2cd41ad802e4b420d5c0170d79064e00b84388323005c2d24189802e464a0b7c017086d051600b9154822f005c8654115802e1042089c0172321044600b9100821b005c71f40ff802e092207cc0170b19033e00b915c817f005c3bd4077802e400a039c0170aa9015e00b8ff280ab005c30a4025802e377a011c0170941008600b8024803b44e435d40178046044c4278111004214c400b807300ae007414980550046044c4278111004214c40a2811704e205bc0d688bc80e70adc00e405783b6064200ec14500aa008c089884f02220084298807300ee19fc00e80cf107609c475481e91e9100764188055028a0074375869b00460084427807302260a7c808816f04960b4c36892c103660d14453401d8046044c4278111004214c40a280770cfe01cc00b801d0baa1444043819300ae22dc1dd88ae80ef2114067802302220454089884f004214c40a28499092614542e481b90b7e01cc83f90110dd20844168816f00ee229c960834480ef0b4401184990226213c08880210a62124c28a80cf028a16fc02a8291110501ce08880210311015e4278023022604440c881b1042606aa02ac0230226213c08880210a62051408b805505260aec15b889d115a046c754816f035a234202ac021002e045c05f92630046044c4278111004214c40a2883d019e234c05f889d093a015407c85d5093e22b403b8057023640447548e9902de059c4688169059e350c960807281f3008c089884f022214c40a284990926045c28a88cf0cfe14e41158f451d663dcc10988ac817f20f406780230226213c08880210a62051424e8493022a07440db85c9014e159a010c0bf04fa051408b8111056e08c424c80f92152124c28c810d093e0084273862e8043044401181151fd6005c010839302b602a207cc02306c902fe0a280ff017e1a1446840bf81fe22b411081450926127c05f884f0046044c088881103b203e412f88d1042e19ec13d8e991ce23ae412088c284bf213c011811302223adc78781651edd088607f80cf1079056e0e2843b208d03fe134814505021de43ad874f109e0444089802301f6204408685d50d0a126485480ff019e056c24a810f107620d42fd809703e7046c24d40ff84fe008c0a286e904220a7c42292c101fe34e20ecc84f0046044c0888e331c8e05947284145909e008c0a24171855225fa0b1c5d70b9a3cda0a5cf9d09f63f341958d7e820f0bd478e8ec902c635ba042c44f0109013e2a291331d4e05ac77b402390c607cc011804f020e07bc0b8814b110d05c6156817105ba1de47f788690f82214a0a5c1071b861ddc7f6804f004616641e2814b03b2088443f887116861c6c31d825f10bd088622c84990926005c24f8117061a000433090f501fe0c246cc414b869a052c8a9887710be21c43218c0483e7008c02790430dc621fa083c4e71105013e2738883020e20f4110804f0646041c22483bf1f9e07e415d84730f7a3fbc0f9853722f2232a110c8cf020f013c01181c3020e1a6c110410782e2221c15682dd0eee3fb422480851726) (q (ReplayFast.packedGroup 6 0x247c17c84e5070228841df84ed0716297c4e6835d149513b648f83811442273423f8a3e8703296427291791442296c48f84af02620be427389fb070228fa110c4f10cfe0882273c45b0c3e09f4399918f021d139617c8a5b09bf0afc1f7801e897b028c087442b88b61b7c215449f80a24422249c3d5208d11fe15583bf088e026429d8493228a109c1b687990f021d5423f449385561ef43e2874f0f0211fe22e828924b1117604c853b033111462b0854f0045096612c85f524e10d8e37191191b961654325810d0bbd0be652e803594ae112401a891f14420ab417c8131095e37ec275823707560ed41dd836308ba2cac2978a5b08b237a42fd84510bf613948b38a3088bb0d2451f4363895e0ab422481310c66296217cca21006a11742cb836305f2124c9008a5a85f30be4275431d8dc6492a17cc52f0fd611a429a8b2b1672116493f83c50cca044c6f480b505f20c721b1c59705a61a6c0bf81ef057614741b1864709250d8e0bf81ef06c602ac2cb82d30a3a258c15d82ad123e13ac16e852f0efa12940dc871d012e028c060847f22c91176510803508ba127c2248a59102a273222eca21006a117424fd1870925117626f8a20806b00d452b444b878a107a01aca21123e112415684e7093e08dc27582dd0bf614bc3bf8797006a112c0988dfb08e20eac1da83bb147e11646f48a3102b6139457c845184fa455a225c49f09d611242254035923e0ab424f84490316117452d8451026237ec4d7803488a31b8c8f68dcb0c76279450789fb08a2050c4d9445d8576247c156849f05ba1dfc3cb82370bf611248ca822d147e0ed412f89e51366283c6fd8a5f04de050c22e8031097a3c7413e8a5a89cf288415684e7093e0b743bc8fef14b200e44e644e79442127c26fd17909bd13964fd86031495137e52c8085147d134e84b87f889730b4c24241a5889211cc81787c082e705cc93e419d833a069415344b18a7610a2019c5830e7e00ca064c69d019112be1638a5e895714bc214403380661ec2250c033225d122e019848a893f0b144f2441b82f2106a24ec57322110f6e2f98aef07b511ee23d83d5022d08367f7869525aa3924212820c869307bc1a4403580660ed42248b2d17f6237c16286b508c235042758777095a3fb436586c90afa15ec01a85eb202d126e297916b0181126615884b289270b0c50744818fe212c4305441f8dc6107a225c4690a5e279416289cd165620541a68a5908b216541e292b087eb04341fa44398c960742170c27d222908c616382e11be1042611881090b6910de1628dfa8857446401d441f9b9616543259119021a074428585dc8823180c11b43ff821a12921f4c63b24250ede3838e44838307046e140a785a2199c053421188ce0a4c36d852904210da622980550d6d0d9e10390a086af48c488e861f04fa01dc32b868a824309f480c819f0c4a132c345924b022204842c48481083d0c8e32b864d00450bde2fd822c85cf0d348c142e587ae47720a3c589028d0b8e2b086be851b199c09c40a788d2029a143c097021d00ce019887880db0bdc1914033806601b414341a18dbe06820ebc2bf1fc2075c087428b81d6084e087807d8142029401040378d9a00da03cc4bb0972125200fc46908b61a6436f813d1eea3cdc88c803b0c1e186c109807908820f6c00f801509c901b603e88810516221415f8df90a5e0fbc25389090c3a0e2c8fd88ed026201b2145c88100fa0a2c442406d85c60b9422383b300da4512145c38b021e20cc04b846110d60b8c1728447076a0da4254847280fb01f40198287089222244328833055a0a34439845f08262204433828b237617ec83c9167086a21ac1da83b708e621f43e286e30f023bac35a885885170ab4224869505ce0b9440c88250ee21e0414582dc851b11548fd83d1091217ec430825d04d6220488f885c850f0a341ab407d80fa1184224803306ae0d9c209828705160a1444088671066219436386330bf621f48b3851110d60ed44014287850e21921b3c07d10e50d5e439840f10dd01f6019807d051b21bc20a830d10cd0a1e2308449082101f68fd85fb0d8e2192019c07d10f200cc26c88648067219443c807d00660a1c439888510de05844404287858e118434b82e705ca1114249871710e622144198269050a18cc43e8881042b1b9405f86572465075e1b9849480fb01f4440415f8b1e017a096c6990956043a092c45b0259029e36c86dd0b2a1bba03ec033024a222443288851066057c03e887308920ab443582150dc621f42c387bd0f8a3fbc3c092d500721ad416e852f10aa216416182bb014e1ac480781d702d2218210ac1eb05a6216435a877f1de21e5c2c3887c80fb238c47d806111721a6c03e90f511e1057e439842b02be3bc4481415f88560ed423a87c50f021ad443e865308ce04e442c4125824a1b7c4444125824a0afc17182e71e6e3dd487485fb042a241c47688f9088a15641f4890902be1ef448385871099085643981a19eea04ee1468f36824b0a1c15f82e305ca049436f89071212111c1d981a111f237e4297813b06cd068622382e305ce0b9409d83670a5e12542fd83e9034211d209dc7930275049614382bf1e6e3dd4874852f0bf604941468872824b0d5c10a82e305ce0b9448388f912120fa41d981250f450a362608078850f) (ReplayFast.packedGroup 6 0xb0419d810306c214bc0fb921e86c30d8423684151cc63e9c1f38fc488db287c2758a5286c3286c2758a3886771a342fd81f703923d5419d841513610cee50d823714710c5607584e501ea0c0e0fb8d3880631494018408d861a0c2a018c031062a01a4233810f06c2023403480310606043c8bc83150cce0c344a3896104fe159438e877d05021d9c20a8b6d04d62e5a046c06900620c0c046810f062a119c19d8361881a0f642b3433ba2f20d1422d86a10d820aec0c5865d0cc600dc0578451094601e418683cb099e3f0c7e08fbf2112147c2688b26862b03ac07384e5021d0c0e2b48030811b153c0258494806301a423382bb006211540c7917916f247ec18582fd020a027c28190c721220c5429a4031806201ee1868a37082a294202fc3bf011900c603482bb00be09a403d85150676289c01883030f8a1e044f582c50d6a14fc16e4031806212146e5829b16450cee4d7807a85db0efc1da8a4280f70bb4034405f80be01ec4d78b75060711d414ec3b5148901ee8bc829c80bf017c2b8807b1fb61bbc7c980691f1609fa14ec5b314860ed447e405f929a01a417680310b2a12146e5805f053a19740e8856723d10bb6377913b03ee3db203dcb4f1796180c5dc406980f624a403482ed02c201a4176845b0d3215146cf8353062e0152176c06908b601ec15d830305da08cc779859b062a1572119c45b0cae08cc01d42ed80d20c0c23b9179005201ec0fd858105da18ec23684651de60cec0768317081a0c3418c83d707961394228836112350cee163846112262454154826b067511b603484e7060501a68bc807b061a167c034898f13060eb4257895f134a265c20a80cb08d901a62cf830d060601ec8bc856f095e2c34034898d12ba26041d6817080d30aec291865b01da05a428780691de615722b7c4610b3e0c3403d9179161a25dc4b4895312d60ac41d684730f7a3fbc2b791fd0d51167e03d892900f6249c181807b061a45842c0859b09b116364ca898d13020bac20a858c8b37246420a891c8b1b0eb47d34523923a245429189128b1724743a689128b0301ec48b457b8d1a1a2c28886ea8adf25b44bb874d12a50c2e1858b788a6b0aec4a6855c8a1f10bc6e94509a00a423c8fd44af96f2063c185cc5f23f50c0e03d8924849f450c3a6417382e60fea11dc5090a1e008a119c64d0ce604da0ecc4750e3e030a0eac003037d04de228849480f701ec8ca81d5046629241da8a2b0576295409b89ef058a29c413e84e705c229cc35a82370efe17ec3cb8e93045a11d41858a1911b226f41f0826f02863c4a09bca2b137a29c413e84e705c204545398a19055a0b0c1378535046e408c53685fb0a5e07bc749914b03b204da0eac07b232a075422384490a66049452341d580f646540ea823387a211541c9830d0a55075603d8233232a28740ea87bb1fda289c91882e1047627742c28a25062e074211dc27d232a28741da8a1f08c2045450389ab05961b241868a1b1a9210541758075095e3e046b981ef047603d4743423380f646542b7827d09ce48c4170857b0b021eec7f6824f180a18ec4f68a53148e16141da8a6b061a074451c83030a0a1054175868f1f4e08cc7a7457b89ce04542bd858184be44f451e857f882a15f61868a2c8af71f143c08dc3017115be8ca85290f8a1e042b48dc314dd15a64a6810f0acf027c0518319004114a612f8a4480f7149403d85291455159604b91588a5345e403d8a0514920ed452a85290ac30a04298c271137914a63bf879708ea1054208c30d147501ee292807b082245e42bf452596f245e40c791fb098e0c34183407ba2f201ec20882c708c229141a38a008823005c208450381d6140a208c41122f214ca208d17900f6104429289f713f20ed418689f5082a0bac26c8a0308ee00a41e58fa68a4b0b1c23082a90c6614a429283b50a6110462b0807b058e1184208837d13b115860e18577082101ee03d8a268abb0414272c09f09c913fe2ad84a480f727cc03d917923f628740b085fb088e075451487bd0562203a03dca1f061a286c1dd841500f613fc51485ab03ae45e425745559de601c4272810e840b08141774551821a07442858d4a8a8f01ac00c45459eea12542ad86ec849f093c3e2454382fe07bc0db453f8552280a29aca2b0b5629cc37580851fe20b0c278840b143114ce2228447147914c60b889ff073e280a208c41109fe14941da84470a5a25fc15489ff08ee280a296ca7308ee29b2292ca4708ee290a27fca2508ee28a2208c44909fe149451589ef14aa0b1420845258a4a14a61638461056211246fd8d41076a149e3018a3c89ff27cc4fb8a05055a13fa292c449143e28743a6902f03a9148e135860304b914863018a00895f287450d83cb095d14560f7817f08ce0b4c2cb81390e5a198c8d9450381ce0082280c98b0766268227dc181054d12be20a922a8957044c883439f8dca0af42ad8365073d0e061c08a56895317bc088446f888e1054175846f06d712a41b5438189560e0417c83c114b512ae51084ab095e247c51f8447076a2c6c4e644af87020be423b8a5a895728841c084fb05f2247c2558bcf17f62c5c09884af088e0aac12844ab947e297c4e689e50dc202642558f3689f70be41a28477181913b62c5802087030e0452b44e5814600821c0ca5914b6))))) (q (q (q (ReplayFast.packedGroup 6 0x34440a845f058608a44f2400b84fa036c889800b0b1204fa20ec3ad08dd087610e89eb09ce27b210ec9eb0a461072023c62504fa452c10191610b860adc0cf9019008e0fbc943838b01aa368410e452393ba27b44df82b907de049401f89ef0ad227944ed925b0e3510764f589dd13da26fc4f184450c3e1b4c93084dd163627ba114c41d13b5068e13b81ff0572043c39282290c12023c0d1451f803e07d47b6435d877e0d7226ec911077e27a226bc2b9172908262fb820884f31b843dc40d784f2195406b44ad925a29dc55484ef155907165df8413174d000687a92730001018e1e2834d028a07147eb80630bc105162c8834d018e051403982ff248d128620a85ac89030aac927425d858e112426c8241081e0ed412e442d88c211245c984eb1b8609042fd84ad0eee0eec7f686cb180a147c31d84d70bd6160c8ff87e9114a12820a0c27d0c4a050411686910d16080c94c425d855a117c16e8b9309d61ddc7f684ad16861b2c31e8480831b0c341c0403388c20b0c156844920460b5c12e926f095a1ddc28f8fed180a17ac320803281c707f4157877901c61d6c95a40e38d2a1ddc3bc80e31fde06321f8c0e525550e5629c817904190c9e19083948023005400880f286430c8419385dc86430c84196832f1ae90e561ca8d7886d31be44e74341939e1be44fe42e5a57a0fc20a3c3091f4902b6281819a80df1b840a3806f01590b8e54881fd15310a5615c8733029d099e36f91ad07de18741a082950526376c2a6811100461b5c26e868682bf10b45bb403785a6119c01b815f0db9076e15381df04cd057e2d1859d05c6015c2af82e503b500de15f845b0cba198c01b81db023a157c1714043857e116c73b8042815b051c370836900aa154c0568076815f1b840af80ae8953051c3708565213a19942914371855a09ac106837084330b1c10c413b8dbe04ea168c2d1257d10b656b8ad881af0b4462e80d723d61b721b3c3af17c107ae36f911d0c3e09f42a784a90d1504ee73e8655213609ec21a842d0b4616741b380230c361a2435b411383d6194c005813b05261a1c2dd86b8815b044c05645efa44e1f022f2c6e31cf90de60cb82710e9e0de22eecfa91f7e0ca46bd420582fe0b3c10244b59ac23d441948f6286bf3cf479f835f1b4d00c615d8030825712d4095458f88924b522b2c6e1028e1594037c48d00dd148e32f811300ee148a037c58f00dd0d0e1df891a844b426c11291eb068512ae0a386e10956154c81b45c7876610da2e0c6e30b2e48043a545bd885a04e22dac2d1090916c64eb86b313dd16be2fd876c8b5b0ee423a41c795aa071c37745a98586282a2d2c2ad096506c618b81b08b430ed40d2459f859e40fa103c003040d0d86370836088f3111c23c450194e61f044eb443b94d61f044e841818a6e14ec4ea40958302025202fc05f0a01102615c840886eb10ec1ba44a98dbe12a21abc6e506ad02c620780b082431b8c090428b81ce0a2a063c69d018d13fe13e85fc857b0af427f439fa3420e7a01ac6a10069163600f838081b71b8c06d43678c9e0d9a0c3c2ab030d0dd6218837482771b7c09d458b857a156c35f4581858a27822b7c2c513d515a616282c713dd159e16289e8815f1b840a382b90aca015c21786b90aa601dc05791dc8acb0ae402b86ba839b196c0e6416f828a05ba2aec2c50a4915163c086b28a7f14dc27545358dbe002a23cc1a50f8214f421384788a4b14f42754523857218a435c42418892090209fd2310c46008a021c13f0086043a01ec03d021d145623285150e61081e0bf82068037006c274424b84963d2a1f3c44707cd0bce2bc82f289f715d427d45138d3e49a2257c0790a25007634c8f3708b60072228c5411b11007600e8450809303d40248502840f054c10382a687eb05542574207840e05541fa45158d32114c6cf41498d36052225bc4670e5912be3348262887b11941d3872c872f01041f8435388ca0e5c396418386a64a3a077c4e501de12da0b3c18302ce0f8c21e41679abe3d040b38f08887b34f472581671c8d0fee153843d0aea1032191c68f06461a421f0c3fb07c20f8c73243fb9f5a0f94730417387f605cc6b7816b1e390c8e264832289470c6484241bd837a13140db40f182a603c4876443d887a4ae415340958042139404a41cd864615d40e6446d877e0ed456144578eba1ab2193c333064e35c2202c7050f890f9e1d9840486c3119c775433d85860b144a2433b858e0b0c50c41b5877e06d218ac14522110b8e22b81b2851b09ec2bd41db8312076a0e3c467051906fe7e88f8f1e5e3f4c73387cf1afd040e15e861b05c5026e30d802280d31bcc6df81be803f149400f40318d3605fc0e340278576157200fc01f0062249200fc06900623bc4776830d004e022c00f9195099e07dc2cd8f548117194c77982bb01da0c52013d1790795007e8bc830d00d2007c7788031099e009c182858d0b3611d43de8fef0b15009e0348ef1099e194c0818eed00620aec0c5802701462c04082850f01ea23642cd8f891f8e3c8c6dc8e1f1af21e14045833d0135040e77982bb01ee0c52018c031002e01a4018865305763bcc08183158a1e0c642ae4103861a01a401886531de603ac076801f1dda3bc423382bb22f20f2c26780f701ea0c5c46c8315074e2c0400586dd060a) (ReplayFast.packedGroup 6 0x8b2032c94d056e497c22c9263020a07e414d82a1014201f4281923f01f900de22d810f09fe4324399402b949e103c52c401984fa48c432986b10b4616740c4813f24f61a32007c33b05b900360068019057200ac08780fb001e00dc14d82a1040648240fc834f0c5203e45cc4037807a134a015c1ff04ee4a0a00cca27124a006415b800d00d600dc14087790efa3fbc38e802b072603ec04b8ee9018617ec23583b507760efc8dd8a3914d6056c523402b80562be200cc2b7001a00dc2d982810efe1e5c23a83bb00f6108422f82f905021dfc3cb801900c901ee238823f01b211bc535806782b628e201bc2690f4e07fc941402da2ee2492008c0191f9d0036008802d024a0034134803700f6019a03bc415061a28da033ca27024a0a043bf879714a21114032c30d05e500de0068011005a043c04b827704d200dc05781f921fe015c51382810efa1c7449280c101563bd202bc30d099d00b6006801104d20e0402b8065005a1ee2032ca2705021dfc3cb80b114a1015e087827704d2015c1698279250e18ac20481f907ee0a8410180450706130c841812680af0e0457c80570f8a1e0457e405788be11c48ce8532802300342a9801108aa0e4c13b805705f20f4418680010a55015e5388a27142a0a5c5374011801a09dc008802b94de289c4e9892522ee08a4522401185f22be4008401985a6121489d401188be11bc23887c50f0235a4513400d802200ac006810f087e080c00c8f751e6e087c03b81bf020d0036006801180ae00ac07e80b30022043c22d828b0dda07e421f829501020a6c15080d52365004615b81f900c9003601580fd01660044092801909ae00a40878f751e6e10fc3148617043e01dc14d82a101f243fc0f281630ba60c3c0a583ed001a3e3a008c0b3056e019400892630536080c100834f00ce18a407c40b3856e07fc007810e80cf00440799263054212a2015c02b00ae1ba403381f9039e03f415b802b00ce07e403280eb00ae1ba41c3824d095a24e4094829b05420a8c27480b309ba11b40d9847280cb0044931829b04020192033c0570dd200ac033817721fe041c0b984bf061a353a0e7d0ff049506fe271816d82da11446b7416d82da4a5c764416d82da150477b41b38f8a1e046b4417781fa019c0bb839324ca11545bc82a3008a140c0488d9e82ef015c01580fd00ce03ac37482b702ee0e6c2cc81b305360a84151820321fe07b405984dd039e49ec2ec85cd215e0bd40df82230a0e0fb20e7c6e9061a0e6455c8557029506ce1c3926324be0c344a383ed15ca090458d8b2082ef015c49c86e90b3204a415083a50536415a094c43f25660e648c4406781fa00ac15b801124c6080403380f2805707fc72082cf056e015c374914b087e499407e925724c600ac3178b2301da497c2cf92b70922073c0ef81dd231205dc0948f7682ef1ba42f18dd10bbd015e0d9855305a6043c22d80fd087e0a84101820102ee015c0fc84a9015e03ca032c01101e6498c02c80652071154e25c91348953016494041b3856e07fc007810f230e07fc25492650aa505de60480578b4616740c4805702ee06ca1cdc24d070e11c43e2878115560cec1cd82dc8aaf3f848ab4553856e10fc59185bd020913a60fc84e884a7111405883cf04a5148e35d85cf0d7d05ae7878d6502d63dba28fc45f0701140619d925889a702cc05a84d2845707fc2cf8003045500367978fcd001200346bf4193a20a064a26ed25f0aad134e0878775087d131634d84690fc90d5e527803913950b5e50980391385060e5128a1f030628aa148c44705220ed4492428f869a0f142329109062e01cc8854181904e00e20b7ca6b124e15dc539408982f2134c01c400b87020b5c0c0821d02de0a3c26283570016007c04487790efe3fbc3cb848f04be1402147c4c506ae0a3a262c00b14920d5c5238a1d22c228f42bf84d882df08740c082d7144e05bc00f8a450aba274a0b7ca6f024a14cc05782c5003e043c04b91f513a64964214877f0a5e1e5c24a82910c52185c1d5816e851f28a400f828f122d12c604b82e685ef272c20a89c685e744f423a8929077628ea005c6e3001506060c0838083071114179418185ee08740c08a250452290c223801f124627441da8ed9055625fc535926114d9060617b8229030609f48b0801f03ea0c340c0442d8a0229220c0c56d0796133c6a48f591c9a3d547a6818107c628f21a1c473228a0d0a0c1c27d0c3e10b415c84e709fe116c24a84c5020a03542b591f52126060a237c449088a294a216c6df22250f961868a1a85ef08741c0801f03ea0b5c17b856d0dde3ddc28f8cdd1cae04a41f2839316f201140548091259d0f9606c8a6f144e1ad41628b930ef20f943a789cb083628f217bc10f012e29a400f8a2713a612c452242d7870208a615b8459020a253418c807c844b293c1df891c843b2764049c09313d608744ee856913de1184156844904fa2444319842d13d1024e4f5821d0452277415682f702421b8c00589e313ca02c43e28781044a276c04982d685ef27a44ee82ad003e279422f84b3232a2782114c9eb043a08a413e89dd13de15a422489dd137e20544f4842d122108a64df89dd04521b8c005838105ee04844f142f788be0ab4224840f0162108c3de82c31fde0adc4ed82f70ed908a622484dd13d2)) (q (ReplayFast.packedGroup 6 0x19203fc44507ba0aac22f80b1081e1ef403280b31fde461c0bb89ec80ef1114375807700fe0efc5358a6d0197180c6a0407f963629b4539881503020cec278840a80ef11141558381026202c420787bd08463fbc163817280b30154015800b140601644fc80010702117c27789ff078a056c4fa8129077613647e486e3140901660058a0308920f7402c8077140a3bc48c68381043a117c20780b280ef090426c83bb081e06344fa4059940611244ff81dd09de04ec776851e80ab00ac155800b1226249c2248055123a00041c0845f00b224a423480771246056c2f2918d12320cf4209842280ef112401c881503c6208414489190ea212c43fc40598016244c015892700aa2474000838108920b1c40a892302b6246420984d880ab1d34412878104aa2432028c59908f500ae005802b124a01441d583bf07760154534805780ae294202ac2bf08b229a41ee834d0ab2494c6f485fb05d2131c28a838115f2094a028ca01124a0afc1a682ab00ee015423483a914a2000424380c7030a043c1c08051028a44243bf8a6907861e5c0e0858680ab0afc1a6845900aa0f142ac92531bd2131c28a838114e22944163815b05ba070437a4055857e0d3422c86ed00b23cdc7ba83810a9a29c4528807b00fe015450a810f01ca028418d4077837e0afc1d483dd14d2032c03b8af8819716cc017c271137100ae155800b027a0f041c581dd019600bc22281df077e0eec5368a3508c20b1c211830d005500be09e83c10716032c1a682ab149e0a7c52a82c7046249644f187770efe3fb43cb8c05047a161c31d8573023a026c1c0807b08262834517827b059e0f0c6ee83f1005e01f4276409b8d320d3422c8465062e110407f83d70135077e09e83c10716002c0ee8043088a2c6c0ef8a3b0786002408d89bc83bf04f41e0838b0196111458d8a6d0016077420a85310b65032e15580cb1252247416384450846166c207818c83bb27fc4fc891306ba28120e7c7bd1fde28043a68a6e8383104c51b41bf888a067e58d8a7081830f04155819f089211bc539815b058e28e406082dc833f2c6c23987c50f0215820c9cb790706043a0c1c26d256905de00580390d520d5c30189fe82e729b401c8a7281cb039440941458ade0b720a0c9ff140a161410e41078586041c2b3413f84f603a407e413b938208741528a02825327d420989fa824f1ef43e28fef0f0200e435985b113da099c4f541259f9e04f4089410984e21fea083ca6914d604ec50940f38276282a010c27b1bba0b3c1f8802081ab0ecc0b840c18efe104c57b40b38016427c1134089858e0dba03dc71b05be05f202cc6ed0d7640dc2608514806b29ac1d98a4680230eec1d6891a801b0f54262400b84160034005845f00b200d42218449002236ac4ea80d908de18b42e18121147228a42098036802300d4222844300b2082c006800b07f2024c00880d908de0adc082862522464064665814106f61bac0a29108802313e4372807b021e13fc02380970232004450f407b808e272a01ac07b0416016413e800d0016117c049803524c202cc209840f0182067c1c981210232025c0088a2901122892060ca1f123a28bc52982c5172613bc2fd831d149d02ce0bc84710f7a1f143a78fef0f021acc51482b304ae1f042fd8a1d045e116415b8eca806b082c006807b00b209f4005845f012600d415b80c108e202c493c84130166287c52a8a2f14a60b145a18b930a220fa2060c7bb0f7a1f147f68fef0f021acc5148a2b04ae1c6c2fd822d140d00d603d8059041600340058093006a043c6f584ff012e04640088a1f081e060a059c3f9081e00ac52a8a5306ae14e42bc82cd0566042203dc05904160034005845f0126243c4e282c500f6275c93089d5055a108c319840f13a204844e5407b8416003404989c5121e0164005857713a209746f589d480b3082c006800b08be024c03d80b30726025c4e98a6f124a289c0bc84490566202c04482c500b237ea059c07b250e14bc00680930726025c4e98429144d01ee059820b001a002c04989d307f22be422f84710f8a1e043598a2680231acc8588480801b004493c800c80b3291453483bb00af056c51b403780ca08fc493858714d500d625380468067285c539871b14b900661618a168023003401b807b002200d401980190702015c0588a53141a463414b8a5480af01ec8c680568033004401982ab006a003401b846f00f6006402c800f01821de448d8fef091d030628087791fde030458d842c81830eec1da857c80af0cec1b74033806a0044006803700f627544e589c300660e0405887bb1fda1c6c8c689d6806701ec4e188510b56070c00c89d7006609bc4d340358022003401b846f00f600d402b838108be0194058822508e501963de87c51fde1e0492c82c305ae285a02bc00d00f600dc008803508de09f400c806500ae14043bc877f1fde1e5c2398461085900d64ea890f138627441df82c3038237f44eb801913990046006807b006a287c50389170022288405887bb1fda1c6c8c68a2a8023003401b8a29138a004402c85a1143900d60068037138a28a448b8a2509de117c00880348167111452840af8dc63baa02cd23100f609f44a682b724be1164931810505360a8403e80eb00b203f4904805b03da17148cb80f880f70adc0ff82cf0326) (q (ReplayFast.packedGroup 6 0x3fbc3c0925908fe10ec160918080cb280c8c6855d0439018e5358a4f00aa27fa02cc2ab08e637ec3de8289058a1d3c0cc8099122100ae4fb8a3f147a00ac05887c50f021acc0be80f313c100e60008039070201640318065058e49643bf87970a510196524844700c9018e03182c724b21ddc3be877f1fda1c0c3cb871b180a097c085863b141628b413d807701b2291c5d8857a80ef0afc253861d21d2290c34683bf0441018e524917708fe29cc2538a6c80b300e4000800b070204c4299806314920164032c3b5033d018e29982ab058e2c6c21183b507450166299838102620aac5248a0514aa026423f83b5016202cc5368dfb0f7a39bc1448f7e807304c401c8001123624a4163892500b2129c292892680b3248c044914480730e0409882ab0071015e13d86e5017e141432c4039800207ec494891d058e096a015c9f7147a0154523400d8f821db429389f68003000401589c48003019422c8001014201940008057007200ac1c0800d02b601640858a1a80b3117c4bb89690892104c238400d870202c422c896d00fe11a426284fd0b2a1b8c8c683db0da9000600680010056003401c830d144a287c2508a1a801b00e4032802b08b20e0422f80b100b201dc08580ad001a018c5d284ef175102b66a28273176d01de22c897312ee25b400681e300c625a202cc039070202c4032802b00ee04f4056805907560f0c0e28474815b2edc0ca858680ef02c44b6838b12e900e60328459007201dc050c4c50b2a3e2c1eb8b39051d026e23380570d3647ec5bc8d931de20c048478351015901de1c080650072015c3de8fef0056002c4f98a29055e015422486a9143e289c2fd85ff02b61b8c1fb8a1b1c02104c7778e690236048c09540398f7a3fbc0158077144a00e4514407780ee019401581a1144d01de015838108be01dc04d8a2509de28a204dc02b00ca04f451340778f7a3fbc032802b12e600e44bb813d12e9019601589c5001600ac7e78065122e01dc04d89f31452112423983bb1436056c50f805507ca0e0204dc9170f7a3fbc3dd8fed08b227cc51484490e9a095c50f85fb144e056c8fd83f307ee286c51083cd05d20eec0f0827b08261efc3c887bb0f4a0ff477c833480ff2ee40ad8ba7038a02ea03bc065078200ac513406580ca00ac5128a271f9e13bc51483bf14560e2c50f84450aee277403b838100fe0b041658a0704f6196c07883f1042501fe1c58a1f088a37642b9811d013501de7e7838b143e111423987bf0e061eec7f681e100ee186c3078191023a043c06780a50142008203bc27b1eea1254110855f0a9a033c3464065922e00ae032802b13a5019603f80c104ce01dc1ee802b13aa11240888001139a117c11f8473082603440324111805601fc060826713aa002c4e087c50f021ad40be89bf138607a48c340c18056274c060807700fe00ac1c5800b213e275c4ea8461058e1124239863307762744068c15b138d030601589d300fe00ac1c587c50f02275c6e189d480ff00ac03f80c1139602c41c089d3061a3bc44e384a113a103063e287810f7a3fbc00589c113960aa43a6850d13aa26fc80089d280ff00ac03f80c0818f0d3428a40c19396275c22280b1227a0e0418682f680ff01dc01587bd1fde002c4e089cb13ae274c15484450e9a1184163863313aa0f044e840778056243a02cc469018e0d3415f810f030a121c24f4057857e0ea202ac265016100de18681d7063201f4814402b88b2002c015803700aa1314492805909fa165405580570702029c1eb919d051d015e22c845f00ce29bc03b83bb00ad01de22484730f7a1efc7f7871d0936163a02cc00b005600dc02a82ab0dde410c0fa80590702000423785711ef629bc0bb8521104a15144f14059801600ac01b80550dde410c492845f00fe019453784ef0ace37f202ac92500aa0164000846f033e0eec5288a6f0a4235042084059924a0e0402c83bb00ae019e0e780b080b3067c2248a6e80ab249402a800108de01640cf40558262015402cc3bf14d10156068824114dd00de1a6845900b200dc1e2918d0dc62b046e5910b1dba1524088403780b201dc02a802b00ca00dc1c08001227611bc5298a4f054a278a032c459077e0eec5278a35001a018a01bc45f00b201540158037089213bc6fe84730ace461c032403788be016403b802b08b2294c0068037082628e4031c2e7062201f201bc02b00ee294c53580590d8211d401b9187024d016603b8055005601640008a5314aa09041dd830d145d016603b805900aa00ac22c8381026204a406083bb00ce112409d815b14760b1c03d8b431a8213ac504863b0bf614bc13d83f30d161a3421a85d700c504ee5178a5500f62d0c6a08a0d0c7617ec146406780ce294a094c129077e0eec5358a4f14da28d422485631a8104a615580d1058e090403d925914d6294c50b87770efe08c413d80e51fda1e5c4f68c0508ea18ec2098ddd147201f417340d194da0344539407780b20154015845907ba01dc09484c51de2463427e86e315de3a7c6e54129888a0aac059830d02520eec51d80cb147104a62228b1b14e628ec3a6841502b902ce2228381026202c420784230f7a0b1c7f7874d14e501de222805900aa00ac03b807f070244ec0fa830d02520eec20a80b2825328d451c82a513bd02ce23a8f5506a6) (ReplayFast.packedGroup 6 0x421580638032087401682c5000216340318073124a02048ca82ec810300042c68dfd14dd01ce10e82c51226280c11c89fe80c7000401c9195007200042c6802d00c6068c0d940638142291201cc019140100be00c895a805b00b4078845f005e006400080f3144a245c1df84730f7e1c0c3de8fef0f761d5c51389f304fa08745148a1d096614dc27a82830d4a16e42b985fb09e211a4168914b045e479c8f08a0703ee26ac14d8143059213dc94d8f0d0156286c0e490c91d9a0132017c4df144d00b600c89f3232a0002015c44b0055006600c800080571b8c8c68072803300ac2248019005a0aa401780358b1a117c3718be7083e0b04060402b800200640178063005600b415491790b82163401c845f01b2249c1288a468033000400f838108be018c8bc802f005600b4154820b0032112401a82ed08e61ef43e28fef0f021aa428685fb019a41e48c38081006100d649184991235006600f838108be018c8bc802f005600b41548a6b006a036449384370c6627b48c3801880c70444017802d0552018c1c0845f00021b8c5f382c109be26bc20f8b4101830eac6fd406380020e048bc845f005a0aa403180550181018e01784df1682117c01682a90416042c8c38019124e18cc031410b9682117c01c80630c6626342e38950805b04441c0810b005a115400082bb020a289401786e3083e372c88c83c71436192c0dd841303a20d8c7348621034e3f6c10b8eee805b00b4017810b005600048bc8a2909322872085c02f09be042a091c111070202c4239896d076a2eb2085c111070228a402a8a1e805f044c0858a2700020d14017805f888e2912017c1110702017c3e28781005e0a0208ec2d30d36199c0ed84b6822745e40004111803e0002085c001003e042c15d8031226a0036169859701a200343f5410b944e29bc000801f070215bc8bc8925020f0e1452240f3a2f2086a02fc45f00be11ca078c58d0001036e48b87bd0e9e106c4e282e101b501ce1e285951b9644648e7864b00e5036e6e59119087102fe006824880db0c3c05f405d879201b4249805d00fa3812068c1ef0a39033e52980b114b903364f484b313c1030651e84b3149d02ee29b826b1b1502ce2078252808f139c023401d85760072006c7b3001902b6001819c8113062c0004081819a0822033c2bb22f2041422a837f036d006e150801a80cb1154284400d85420962000c001001a289a000c00d138a0034032800100ce0ed448b406788f2026448b400180020034514402d88be2882000c065088e003400580810702058400086e51cde02fc3698215024a14bc06d85fb04f6043c04b831300ce0eb420e847316922a945c087bd0eb600b2033c96916fa2eac5a38aa3005a101412f40018002003403284df050e002c7e7844713e6289429d806706850206032800d0102129c3728e6f0a5e117c48b8a1f01320ed4207841d14360f1c7e4408188be0afc032800d0002020430e8df9021e0fdc297809705d2111c48b8a25076a0dac1a140818016019400689f3122e287c5128099016214ec033c7bd0e9e065c4d54065801a000450e4059862e02fa016c2af0236060a006c00d13a6003400089c9005a118422f89d70702137c7788eed13aa27444df82c5010900b600680011392243c1da800b13820aa422384730f8a1e040be850d138626fc0b889d7200239ac4ea84b313a100360328059005a002c006806500b2280415f845b088e019c04c83b51636020404487790efe1e4c3cb8473084e0db429790370dc20a42044c2ab04aa05141b089bc81030194033847f00b229a2033c92500b30194006800100b2019c04082550c222432040c7790efe3fbc3cb87c1091e022412f8ef114e5019e006800b00860004032805901020c5c05f81f900ce02b413d87fa815b0034032800100b20204005804303f2019c08d87fb1d7603ec34290ff102102061348271042a019e486847f136d0166223800b122611fc1da805913fe2c6c37281131409019600680010016019c06c89f7148e02048fd80650bf6122413a8a0a810327dc51e86031a8208dc5248581029a16a203bc5350dbe0202033c00d0002019c522406f8152024428a406789be01940b0853280cb292458d80110af90036006806700ca00b60168a6e80b3280c8bb891280730b144f6400d801a0e0422f810f012e0afc033844700ca115401c800b140201bc05680b30dc23cdc297842900b20ed4488406f8d4208d403780a10f8a1e0403b40b3979e02b615580a10f7a1f143a7878124b205f4144891508ba284a050c45f228a29a2033c001148a01961c08039001a00ac00080d90556117c0338065014245dc2ae89108143249c4f683b5086d01960058039001a117c033806500564634044849922ee248a044ca6b08fe249a032c02b0556280c259806513fd019e22f8039001a00ac00080d90556291c0338581102a108c2758dfb1486104c29783ab0dc628b428881f10bcd019e01c800d00560004523845f123613bc8c68a4280570afc1f7400d8702002c00080390056291457c853308be11c43de87c51fde1e04006808900ce294a044c00b08b60afc500817d00ef1acc49289eb142a496423f84ab020d00ae0008039001600ac1c080010a66002c22f84df00ee0ed4489807f923a0154493407788e606943de87c5124e)))) (q (q (ReplayFast.packedGroup 6 0x82c22d80010576004400cc0190065003e089800e803b09dc0e980030b3d003e007801d01e200840068a1d03c2375412f4021800200c4008401d8022000400e80f108be05fc15d800d05da11cc5128a1d14521eec3de84990a6e3fb47f789f31c5a078413b85fb0455003e00091790022000400e845b057600d40a8858b057a2874264809f076a00840074035803a0bb4019800e803b111c50e400f81e2117c00684730f763fb40f0400b8002003400591791491002e078845f002200040bf82bb003e003422383b508e61ef43e28fef0f0228ac0058a730b1e46ec279852f0bf629b425281ef013e0a640dc800f140a1e7c50c912b1379003e0088001057603c4006817d00aa286452a802109960fda005c00d0002002c23b8a708017003400880f1088e117c00f83b508e628ac3e2878100162814154801d001d00ce00e801080630aec018402182fe0b3c06480f90041007622d8001005a040c00e403180e21664010c1ef02fe0b3c06480d102aa081c08681b8803b00040bf800d059e00b424686ed0039007e4928011000203c40bf845f004200c400f8917058e244c4939195022a1124156891b122a12cc3218923152e07bc01a83ab025e2474028914e8063000401084e71225008600f803101e2245c163807b0066044c586891500020aec8d3809f031e044c22a801102fe0b3c0728021004e18ec09f8a97247e020c0f784ce806701fc07840318416004400082bb01e20e7c22d810322f2007c48b807b006218748d3818f1bf20fdc04f90790a9e43f40d78dff07aa0f4c011823b009a009c0ab813f05f624aa018c0f1000200448bc801f03f601ec016896501aa284a016c45b02fe0aec167820501920bbc013819102a602d4124401f801a24a200cc55b06ca162a008c011003227b4488800d13de044c4ee801f13c100660008011003211dc4f5401f876a0902008c031059a118400880190002163415d801f0892017c22a8113234e00cc01686b5046e09043bb85fb07563fb41f98ccb0d9610d424e402d80020aec8d3809702260b3450e83b504be2a5c3df86430e3a281c06180e500d600b202fc01f000216344d784610d2e017c03180b10f8a1e0435a80b10f7a3fbc3dd8fed00aa103c1e7844900020aec00681e1143a27cc13d8def0bf61aa471680b3050a0d62031ca3d04be1f143c086b5143d017e1668033820e289a00fc0010b1a0b3400f8113006603645238a2914de0ed454b81710c86280c2e18a168067129c0628a0100be0b342308a45068e289a00fc001135e000415d801f0b1a0034299806314de294c0678a470f760ed47f6803304f628a40b88a03045a074c2fd861306fe02cc2a882eb061e28e2031c2cd0b1a14cc00f84610d2e116c23b83890b16289c5228af914a217ec211913d076a0f3c059828505521eec3b8835b1402151c0ec403180220034000858d0226292451583b50ad237f400080190b5600342968a708023044c00c800d12520b3401a891d122e000401889270892249406f891700020aec8d3818f001a24a400c907907ee332c21a83d3007e246418380110a16200a01fc3c705fa0c5201ac0010b1a00344948031124e112449282bb0162103c02a87bd163a244c7f7864304fa24546f785af122d00c623b8924805f0ed40b8402d827e139200cc113005e0034536801913d2290c12f87c50f0200b453586b5144900b6017800d14da290c534801904be1f143c0800113d2139c4ff802d144900be089802f001a04440988019006229244f78035088e45143e2878100c6003401f8a19137a44ac5154031806215dc03980d8806308744f0844700622772039c453001a06d429782bf1bf2053a01ac00d140a29242238031145500be00681110262006429983430f761f147f68781005e024c2bb803500c705bc35a8a2a806b003400c8533022204c41a187bb1fda1f143c0802f012615dc005c00b001a139c538402f801a05042998031005e37c44ee4031801a15a41be402f801a27bc515802d8552143200cc00d1246244449483e70226246a006c00d005a12e4006800b232a006410e8031058a0034005858d005a00bc22482ad00c600d40834063806200bc1568449001a002c0168035124900be018800d0016007c016802f00c646840908a17019e1f143c080aa80c70d145374031801a002c8ca8019043a0034005858d08be00b40188449144e1b8c090812301b62872018c00d001600b451391a1145100be00685b5005900360178001005a170400f82bb001a00c201cc2bb09ca403a017c001007216340168019043a018c01780a1005601ca050c02d003200e44ae8449055a00d2017c019043a00042c6803900c600b401789af00e70b14501838513ed00e61a2802d8072002c016869b00621e7c039800b02fe0b4c2a990430fd6169c170827d0ca219cc8d9822f0352088a039c039001600b434d82d3236e00c400f82b503d612f408b8072807300644ff80010072018c00c858d08be45e4040c9f70b4a280a01cc02d200200e2039c7eb0b4e02fa031c01913e500b600c802d000216340408073232a0064016821d0002163404080a100c601cc22f82c501b20bb46fe84730f8a1e0423480d7017102ae89589ba8143117c1628923124e1124156853f1bf613ac211891b07560ee4297840f069a2464829891c8103) (ReplayFast.packedGroup 6 0x5fc2cc8399062e074458c8c5523660a6c2fc85fb0046009c0b3835f17e1009e0008adb15220b8c1568456804700045a58bc717060ac40fe845680370aec13d80ed01de0b3c1fa826107fd0056000801f0016004c00a847d124100560068eed0701004e006838106321554005c0010006007c15d800d07022c04577800b0ca608cc32d801105aa11f40d6801301d6483484281d509f5004e000800d0702007c005865b000608cc329801108fa0aec57782d5039a26bc0d68575160202341868305243203f4029867b0cee0e7405684cc801700040018aef160200341c0801f0576128c8d38319016e38541aa8013002a006c23e800b01da03dc16a810508660a9c2f8868b0d1a4a848f7400b8576002a00dc00112b2253c4b8899f049e264200ac4650d32116c0818441062e0f5c1d3803b004604da009c001057600341c08003003e128c8d3830d16020c6470a80691de210f400980f7062e2c640fb8031037a145a009c00d0702000c15d84a30017143c08240038002007c15d800d070200b401980130cb6004423e81ad00aa000c0bf81ef0035000e0008055005a00cc0068381003e004c32d82bb05aa41ec00180f701ea039c27281cd234e0414029843100160254099840115b62a645448a91041e2b2a001c00100aa004c0068381003e196c019907b005a004423e81ad0c9a195c01f80150cf6136c33e80fb0cee074400580030266013c4da4003800245e418284cd0006110c53389fd14ca032c526400380060aec08287c9034e0e442f3401580020154009800d0702007c32d803320f600b4008847d035a193432b803f01fa07440298b19010e002c3c1801500822ccc26680270bf619cc22180011e3a2e4c58f403180023d0c7258f3d05e23d02009c001006600b40068381003e0aec02a801108fa004c0f7803101ee03d407384e50072150c69c854b0b96173c1914013800200b4019800d0702007c01f805500ae004423e82bb05aa017407b80f501ce13940828431012a004c58c923b09aa0aec8d380e70be23f84056804880bb00341c0805500631194018405781da05a48af8030806700fc016800d0702007c23386530116015401880f501ce45e42728ef122760f2c181800112b2253c4b88033133d0156006831907010146000814b009e2ad200dc4a5007206e4051801b01ce3b5200dc1ef0536006a01ac00112b200d44cf403f801a0632018c40d0a1e0f64013402d801a0e0400f845b04660c6477980268047183c3579173004500ae226833e801b000401f800113fa0004018801f001600b4158800d002200ac0288349237a28444e7826b066e016c10c8a4d0bf6299c82e8435015d0146028918d000228444e78a410bde299a028c0010b820144533402b80021a8400681c308fa00ac8de805510ea298450889cf03fa09ac0be8539066e016c3bb877d06e229342fd86010bfe1d84381817b07ee41e48b382ff086a0f4c5198189077a373c2db85b90c76134427b82450486122c06e876a80ab45e4015c001056246f45308a1100562902018c001003e09ec006800b005a0fe402e8e6b02b200c41a489cf136a0da41388337149a0e340848ec90ba20152018c001001a002c02e802d002200c44e78a4100ae09c44da405d8002003401686a10022461c23e405b85620b6419f842501c5015e29e8099030e1f0202ac0e500ba0f146cd80a500fa02f409f40478a7a02646de402d80022994000802d0016011c028c07b142100b6005801f04f600b402180570002273c0fc8109136900b6006845b005a007a023c001003e2994000800d2002299a016c103005900360068047009b000401fc03f1241011e00089fc807f000403040358e9a2642019c001058a0ac44cd898712ce00ae22780ba801b000400f803313ce002c4908b33006a003401f89cf1db229040158a6700f62844072827b02f21ad45a187790c7608342978d9b00fa03a409f805b04c500fe00089e712422ccc15d9179234e290404b86b5089e1df45c9871d0bf641e41fb8ccb086a0f4c01f8a330762030c03a89b4806b002c00680011666279c53080010d6a02143bc8a4122f20e544e7403380160034017c001166600865c88a4c803f0004531401d823e267200cc00117890036000801d003200340058b3716662cd41e08e6f08ee2cbc2978ae901320de4544401d8002253c00cc00114ca0004006800b0022298c1e084a71cde11dc5208a4d0a5e273c04c8e7500da1d4c0e58a3280230004490400d801a0004532400d801a00044f3400d8002002c154800d08c608c4530400f8e922902006c00114ce248408f86df14c5002e5118001803e00040059179001e03c4044800d01b20064008801d0b5600841da825d148d00862d582c7152e190c12e8a16803b0364163845f05da2a5c23986430f7a285c5058a131fde13ca008c019001e03c40088001001a117c0bf82bb01120074501808104b9006600780f10002003406c807b003200bc5054019802200c41768170801b0004010800d0032111c29980c513ed0066000800d08ee0064010800f058e0a74019400d8032008400782c7000200341768033088e14cc4fb80470b2500ce00080f1152e190c50a84e713e1006622d86990022000415d879f0031008600782c701e2117c008800100f600845058a15088e0e7c1be8a128043)) (q (ReplayFast.packedGroup 6 0xf5c346861b0322273c5338a4d13ce003c5304013800200341c0807702b20b743bc8793079600a4003801b1465001e000811f0cfe12542978001139e29345198a61148202641b340058002000c0068381000e0054009800523f60c241c780391e0100160068381000a03dc00a80130ae2106494e40158002001c00280fb04d2004c00a803f003a15c41848fdf1b223f6c199801916b22f645f28159066d0076009800501ee00341c0845507a20b942f440158002000c003800504d2004c07d800d07022b5401191fb061200fc7ef8d911fb60ccc00e4013800e00341c0810f1e6e004c5bc8193008a0232009c0071eea3cdc2608005057e116c07b800d07023fa40258024800f000400280fb01ee09a4001800d0702001c37786e908ce00fc00a85710612004c2ea85bf0bae12dc00e8d651ed20cbc7ae401588aa47ec1e8809d218d004e000803f000e1ba400280fb01ee09a400185710612004c00a801d003e009c6c3832d1af9009e199832f1f95007e6c18fd506623f1200ec00117462c145ac8be5171a46f402d40158dde173c2ed8015004e0f1400083090ae2007c8de801d1ede35941998f68804f0dec1f5401580020c242b88015078a000400f909f237a0b6c3bc8fef006a00741cc9203096a0ccc6b2401f80022bfc4b88bc7008e2eba00ac09700020eac1848019213e46f416d87790efa3fbc38e8035002a00760008b0516b22f9402d8b8c802700341c08235038e1c9c0f88f6f1caa3a24787816b0e5d001e006838108b6043c00391fb16f2189c022803f018e0c2a003c0070dda001407b800d0702004c03c85c900921252009c001000e1bb4002810f057e116c07d8013092a148c1b9801b06962f8a009c007000a043c04b800301f609a42fd803f03ae00043768019005a056416d87790efa1d3c3ad871d002600cc00d83ab0bb6005625a80c306660cac7a7401380022c145ac81f31569001e002810f057e41fc07b8003001a0e04233800716f204b424490c7008a1b3c01d40078dc200fc00384e1095d001e000803f000a043c00a849506e61b8400683810006010c07d827f000e0534009401b864e0c8400d85dd064a3ec200dc3310269005600086e1000a000c02182bf20fe03ec07b800d07023fa401f81d7095e09fc0fc8007096e0e9c009811d0542091a009c00103f21c9c40884b51569001600f80150036004c006838119de00748fd8b79098e18c424b800480470c34027401d8002010200ac001002600341c086e9002a029c5cd401580261ba4377801b001a0e0400e801508aa0f441cb809b0615005600080130dde15c418480150002006c0098571061200341c086e908ce1bbc0018f970046198c3339207126a3c6c762816515b1008e0008139178a30546038b3300550076006838100261ba4233801b01ea000c18f801d00ca431a00ec0010dd21b0437785ab0ae20c247c980230386165c7d080e101a61fb200dc001001a0e040188001002600341c0801d004e00740098003003600341c0802f007e4a5425d84970a3100be000802f1f2a35bc56e8f98809f119c34d857108aa0f445bc86fb098e08441ba402f800216ac7ca802f008315c40a3402f80023e6418f83dd16f2105c70087ad02da0dda013d1fb028d00760008013001a0e0483f86ef0dd200fc00e85bf0bae00bc8fd8026805f119c2b8841916f21bec36e829306e90076000803f001a0e0400986e908ce1bbc00180fd01da00742b8845507a22de404d83b7013a43fc263830b02721004318804503e229fc2489266803b000407e80ed23f60c247c98d6d1f2e39741998ba316b22f645f28b8d07be09d200ac5d71e91004e00f8013021e00f400a8f751e6e1304001845b001a0e0400d848300dd006e000801c8027005400d803f0026058c7a540139eea00341c08f37021e20245bc8fe901fa039c07685f101d6000c02182bf0d32004c2e9805120d2412a009c0030086116c34c800d070200bc0094025804a066c28a401b8002007400ac01f003601e434c800d070201042e48495002a03d40248ea516f1012631a83d70bda17a200ac01b00f20afc0068381007e00540eb91a701fa01141458306802b00fc00d8041001a0e045bc80148083000c0fc801b0a360ce4006838116f23cf40008f411c960f8c526401b807e006c01e8da2807720a4054808f07f500e60008340806700043ad874f12b224fc0f9893680370afc22d800d0702006c1e891a716f203f40228503012205242038bd4803700040068381003600c65cd80ed01f9006e0068381003600a414580fc803700fc00d80310bb600cc0008a3280670c9c1908f9106563e02018c003007e010c00d845b0d3200341c0801301fa00be0768407080643fc2cc84410742079a00dc003008607e4000800700363e446b583291f0500b600092d88027007c0f880131ab2375c00d402786123d22011c1f11e91007e000815e8013000457f897116962a9c5d7811b0762002200dc00117462c145ac8109156900562e48079092a3fa428c40138002057c7a1400b805e2992001c001001a0e0400f82bb0006002c00986530466004423e81ad03de129414c810102e9004e005817f000600341c0801f05760c640098015135e07bc00d805d01ee03d407384e50072469c2a181bd020a019c297842f0886000408c81ef0632) (q (ReplayFast.packedGroup 3 0x27f2007c001001205644fe802114c90026001800d0702001415f83170356058434c845908ca0d3418b925d01fe1abc01b4003800a00341c080170005001e8fd85130361000e0088001007e001c001800915fe2d2c5da8ba3178e2ebc30180990a7a39cc3888bfc8013001c0018001139e47c45324007800200341c08005000600a401f800713220164000897b130e0bac49f83cb13360ebc29d8faf1f563e9c35783e0800f00341c0800500b2000401f800300860f2c00380091745001e0008003001a0e040028077007e0f2c22d8699005a056416e87790f26004c07d803d021e02a4841809108ca001c8a984410f92) (ReplayFast.packedGroup 1 0x9a0004511800308b200140068381000e00040048005001a0e040078eed0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34350 : (runProg 6 (evenMask 217) (s34350,get4 s34350 0) p34350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h60 h64 h74 h76 h78 h80 h84 h99 h103 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s34350 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3847,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1286 93),(R (R (R Z5244 u15 15) u60 60) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u99 Z2229 99),(R Z5810 u112 112),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z2964,Z7101,Z2964,Z2964⟩⟩,⟨⟨(R Z167 u12 12),(R (R (R Z4243 u15 15) u60 60) u79 79),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u29 Z1468 29),(R (R Z5324 u60 60) u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2494 49),(R Z6220 u74 74),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3091,(R Z7319 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4691,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1756,(R (R Z5461 u60 60) u96 96),Z1756,Z1756⟩,⟨(R Z2653 u60 60),(R Z6604 u108 108),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3331,(R Z7565 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4866 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1968,(R Z5656 u96 96),Z1968,Z1968⟩,⟨Z2809,(R Z6863 u108 108),Z2809,Z2809⟩,⟨Z3619,(R Z7690 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1344,(R (R (R Z5262 u15 15) u79 79) u96 96),Z1344,Z1344⟩,⟨(R u45 Z2297 45),Z5960,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2986,Z7146,Z2986,Z2986⟩⟩,⟨⟨(R u78 Z282 78),(R Z4358 u60 60),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u93 Z1493 93),(R Z5362 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6376 u108 108),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3158,(R Z7494 u108 108),Z3158,Z3158⟩⟩,⟨⟨Z897,(R (R (R (R Z4779 u15 15) u72 72) u79 79) u112 112),Z897,Z897⟩,⟨Z1829,(R Z5506 u60 60),Z1829,Z1829⟩,⟨(R u49 Z2694 49),Z6668,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3412,(R Z7596 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z1125,(R (R Z4898 u60 60) u72 72),Z1125,Z1125⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z5708 u96 96),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u103 Z2830 103),Z6953,(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3710,Z7727,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4023 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1380,(R (R (R Z5280 u15 15) u79 79) u112 112),Z1380,Z1380⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6024,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3017,(R Z7211 u74 74),Z3017,Z3017⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4466,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1553,(R (R Z5385 u84 84) u112 112),Z1553,Z1553⟩,⟨(R u113 Z2553 113),Z6444,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3211,(R Z7515 u108 108),Z3211,Z3211⟩⟩,⟨⟨Z936,(R Z4809 u72 72),Z936,Z936⟩,⟨(R u99 Z1854 99),(R Z5593 u112 112),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2756,Z6793,Z2756,Z2756⟩,⟨Z3500,(R (R Z7636 u24 24) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z1147,(R (R Z5209 u15 15) u79 79),Z1147,Z1147⟩,⟨(R Z2053 u39 39),(R Z5741 u96 96),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2873,(R Z7037 u74 74),Z2873,Z2873⟩,⟨Z3762,(R Z7798 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4207 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1409,(R (R (R Z5303 u15 15) u79 79) u112 112),Z1409,Z1409⟩,⟨(R u45 Z2385 45),Z6148,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3041,(R Z7249 u74 74),Z3041,Z3041⟩⟩,⟨⟨(R Z536 u12 12),(R Z4602 u112 112),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5413 u84 84),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6504,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3292,Z7543,Z3292,Z3292⟩⟩,⟨⟨Z991,(R (R Z4838 u72 72) u96 96),Z991,Z991⟩,⟨Z1940,Z5616,Z1940,Z1940⟩,⟨Z2778,(R Z6823 u24 24),Z2778,Z2778⟩,⟨Z3572,(R (R Z7666 u24 24) u64 64),Z3572,Z3572⟩⟩,⟨⟨Z1191,(R (R Z5226 u15 15) u79 79),Z1191,Z1191⟩,⟨Z2150,(R Z5779 u112 112),Z2150,Z2150⟩,⟨Z2889,Z7064,Z2889,Z2889⟩,⟨Z3813,Z7844,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3852,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1304,(R (R Z5248 u15 15) u79 79),Z1304,Z1304⟩,⟨Z2234,(R Z5846 u112 112),Z2234,Z2234⟩,⟨(R Z2969 u60 60),(R Z7107 u24 24),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z194,(R (R Z4251 u15 15) u79 79),Z194,Z194⟩,⟨(R u29 Z1474 29),(R (R Z5335 u84 84) u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2502 49),(R Z6248 u24 24),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3100,(R Z7340 u24 24),Z3100,Z3100⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4719,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1762 u97 97),(R Z5476 u112 112),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2662,Z6620,Z2662,Z2662⟩,⟨Z3352,(R (R Z7571 u24 24) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z1091,(R Z4872 u72 72),Z1091,Z1091⟩,⟨Z1973,Z5665,Z1973,Z1973⟩,⟨Z2815,(R Z6873 u64 64),Z2815,Z2815⟩,⟨Z3635,(R Z7705 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1354 u74 74),(R (R (R Z5266 u15 15) u79 79) u96 96),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u45 Z2305 45),Z5980,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2990,Z7161,Z2990,Z2990⟩⟩,⟨⟨(R Z296 u72 72),Z4418,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1501 29),(R (R Z5369 u84 84) u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2525 49),Z6392,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3181 u64 64),(R Z7501 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z906,(R (R (R Z4783 u15 15) u72 72) u79 79),Z906,Z906⟩,⟨Z1833,(R Z5533 u96 96),Z1833,Z1833⟩,⟨(R u113 Z2719 113),Z6684,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3420,Z7608,Z3420,Z3420⟩⟩,⟨⟨Z1134,(R (R (R Z5194 u15 15) u79 79) u84 84),Z1134,Z1134⟩,⟨(R u103 Z2027 103),(R Z5715 u96 96),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2835,(R Z6972 u24 24),Z2835,Z2835⟩,⟨Z3726,Z7742,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4042 u72 72),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1390,(R (R Z5284 u15 15) u79 79),Z1390,Z1390⟩,⟨(R u45 Z2332 45),Z6064,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3023 u60 60),(R Z7219 u74 74),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4502 u60 60),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1564 29),(R Z5397 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2557 113),(R Z6464 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3234 u64 64),(R Z7521 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z957,(R Z4816 u72 72),Z957,Z957⟩,⟨Z1863,(R Z5601 u96 96),Z1863,Z1863⟩,⟨Z2763,(R Z6799 u108 108),Z2763,Z2763⟩,⟨Z3506,(R Z7640 u24 24),Z3506,Z3506⟩⟩,⟨⟨(R Z1169 u24 24),(R (R Z5213 u15 15) u79 79),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2068,(R Z5748 u96 96),Z2068,Z2068⟩,⟨Z2877,(R Z7045 u74 74),Z2877,Z2877⟩,⟨Z3767,(R (R Z7802 u64 64) u108 108),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z4218 u15 15) u79 79),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1413,(R (R (R Z5307 u15 15) u60 60) u79 79),Z1413,Z1413⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6168 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3045,(R (R (R Z7277 u64 64) u74 74) u108 108),Z3045,Z3045⟩⟩,⟨⟨(R u76 Z546 76),Z4614,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1712,(R Z5426 u112 112),Z1712,Z1712⟩,⟨(R u113 Z2614 113),Z6520,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7547 u108 108),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z998,(R (R Z4849 u72 72) u96 96),Z998,Z998⟩,⟨Z1946,Z5623,Z1946,Z1946⟩,⟨Z2782,(R Z6832 u108 108),Z2782,Z2782⟩,⟨Z3585,(R (R Z7670 u24 24) u108 108),Z3585,Z3585⟩⟩,⟨⟨Z1198,(R (R Z5231 u15 15) u79 79),Z1198,Z1198⟩,⟨Z2157,Z5784,Z2157,Z2157⟩,⟨Z2893,Z7084,Z2893,Z2893⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3857,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1321,(R (R (R Z5253 u15 15) u79 79) u112 112),Z1321,Z1321⟩,⟨Z2244,(R Z5864 u112 112),Z2244,Z2244⟩,⟨Z2975,(R Z7112 u24 24),Z2975,Z2975⟩⟩,⟨⟨(R u65 Z227 65),(R Z4274 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1483 29),(R (R Z5347 u84 84) u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2508 113),Z6280,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3104 u108 108),(R Z7370 u108 108),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4770 u15 15) u72 72) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5492,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2671,(R Z6636 u108 108),Z2671,Z2671⟩,⟨Z3373,(R (R Z7577 u24 24) u64 64),Z3373,Z3373⟩⟩,⟨⟨Z1114,(R (R Z4884 u72 72) u112 112),Z1114,Z1114⟩,⟨(R u103 (R u99 Z2004 99) 103),Z5671,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨(R u103 Z2819 103),(R Z6882 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z3656,(R Z7712 u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z3982 u15 15) u72 72) u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1358 u74 74),(R (R Z5271 u15 15) u79 79),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u109 Z2315 109),Z5988,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2994,(R Z7202 u74 74),Z2994,Z2994⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),Z4442,(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨(R u29 Z1507 29),(R Z5375 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2529 49),Z6408,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3197,(R Z7506 u24 24),Z3197,Z3197⟩⟩,⟨⟨Z927,(R (R Z4790 u72 72) u84 84),Z927,Z927⟩,⟨Z1837,(R Z5567 u112 112),Z1837,Z1837⟩,⟨Z2736,(R Z6700 u64 64),Z2736,Z2736⟩,⟨Z3428,(R Z7612 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z1138,(R (R (R Z5201 u15 15) u79 79) u84 84),Z1138,Z1138⟩,⟨Z2043,(R (R Z5722 u60 60) u96 96),Z2043,Z2043⟩,⟨Z2846,(R (R Z6981 u24 24) u64 64),Z2846,Z2846⟩,⟨Z3733,(R Z7748 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4193 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1395,(R (R (R Z5295 u15 15) u60 60) u79 79),Z1395,Z1395⟩,⟨(R u109 Z2360 109),Z6084,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3030,(R (R Z7232 u24 24) u74 74),Z3030,Z3030⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z4542 u60 60) u96 96),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 Z1592 93),(R Z5402 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2576 49),(R Z6472 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3246,Z7527,Z3246,Z3246⟩⟩,⟨⟨Z962,(R Z4824 u72 72),Z962,Z962⟩,⟨(R u109 Z1906 109),(R Z5606 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,Z6807,Z2770,Z2770⟩,⟨Z3531,(R Z7646 u24 24),Z3531,Z3531⟩⟩,⟨⟨Z1177,(R (R Z5218 u15 15) u79 79),Z1177,Z1177⟩,⟨(R u109 Z2110 109),Z5757,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2881,(R Z7051 u74 74),Z2881,Z2881⟩,⟨Z3793,(R Z7816 u64 64),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z151,(R (R Z4230 u15 15) u79 79),Z151,Z151⟩,⟨Z1424,(R (R (R Z5311 u15 15) u60 60) u79 79),Z1424,Z1424⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6187 u24 24) u74 74),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3051,(R Z7308 u24 24),Z3051,Z3051⟩⟩,⟨⟨Z558,(R Z4655 u112 112),Z558,Z558⟩,⟨Z1735,Z5439,Z1735,Z1735⟩,⟨Z2628,Z6540,Z2628,Z2628⟩,⟨Z3317,Z7552,Z3317,Z3317⟩⟩,⟨⟨Z1005,(R (R (R Z4854 u72 72) u96 96) u112 112),Z1005,Z1005⟩,⟨Z1951,Z5639,Z1951,Z1951⟩,⟨Z2786,Z6840,Z2786,Z2786⟩,⟨Z3594,(R (R Z7677 u24 24) u64 64),Z3594,Z3594⟩⟩,⟨⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R Z5235 u15 15) u79 79),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z5797 u112 112),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u113 Z2928 113),Z7089,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1329,(R (R Z5257 u15 15) u79 79),Z1329,Z1329⟩,⟨(R (R Z2265 u12 12) u60 60),Z5922,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z2982,Z7120,Z2982,Z2982⟩⟩,⟨⟨Z263,(R Z4299 u84 84),Z263,Z263⟩,⟨(R u93 Z1488 93),(R (R Z5358 u84 84) u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2514 113),(R Z6356 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7489 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z883,(R (R (R Z4774 u15 15) u72 72) u79 79),Z883,Z883⟩,⟨(R u103 (R u99 Z1809 99) 103),(R Z5499 u112 112),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R Z2678 u84 84),(R (R Z6652 u64 64) u108 108),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3385,Z7582,Z3385,Z3385⟩⟩,⟨⟨(R Z1119 u24 24),(R (R Z4891 u60 60) u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 (R u99 Z2010 99) 103),(R Z5698 u112 112),(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨(R u103 Z2823 103),Z6948,(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3679,(R Z7722 u64 64),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3994 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1369,(R (R Z5275 u15 15) u79 79),Z1369,Z1369⟩,⟨(R u109 Z2320 109),Z6008,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2998,(R Z7207 u74 74),Z2998,Z2998⟩⟩,⟨⟨Z354,(R Z4451 u112 112),Z354,Z354⟩,⟨(R u93 Z1533 93),(R (R Z5379 u60 60) u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2549 113),Z6428,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3206,(R Z7510 u24 24),Z3206,Z3206⟩⟩,⟨⟨(R Z931 u84 84),(R (R (R Z4796 u60 60) u72 72) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u99 Z1847 99),(R Z5580 u112 112),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2749,(R Z6719 u24 24),Z2749,Z2749⟩,⟨Z3493,(R Z7626 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z1143,(R (R (R (R Z5205 u15 15) u60 60) u79 79) u84 84),Z1143,Z1143⟩,⟨Z2047,(R (R Z5735 u60 60) u96 96),Z2047,Z2047⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7009 u108 108),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,⟨Z3756,Z7761,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4199 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1404,(R (R Z5299 u15 15) u79 79),Z1404,Z1404⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6120,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3034,(R Z7238 u74 74),Z3034,Z3034⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z4579 u60 60),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z5409 u60 60) u84 84) u112 112),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2588 49),(R Z6488 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3260,(R Z7539 u108 108),Z3260,Z3260⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4833 u72 72) u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1930,(R Z5612 u112 112),Z1930,Z1930⟩,⟨Z2774,(R Z6818 u24 24),Z2774,Z2774⟩,⟨Z3540,(R Z7662 u24 24),Z3540,Z3540⟩⟩,⟨⟨Z1182,(R (R Z5222 u15 15) u79 79),Z1182,Z1182⟩,⟨(R u109 Z2122 109),(R Z5769 u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2885,Z7058,Z2885,Z2885⟩,⟨Z3799,(R (R Z7826 u64 64) u108 108),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4235 u15 15) u79 79) u112 112),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1443,(R Z5317 u84 84),Z1443,Z1443⟩,⟨(R u49 Z2490 49),(R Z6204 u74 74),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3083,(R Z7313 u108 108),Z3083,Z3083⟩⟩,⟨⟨(R u76 Z599 76),Z4671,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1750,(R Z5451 u60 60),Z1750,Z1750⟩,⟨(R Z2649 u60 60),Z6556,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3323,Z7559,Z3323,Z3323⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4859 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1962,(R Z5645 u112 112),Z1962,Z1962⟩,⟨Z2796,(R Z6856 u108 108),Z2796,Z2796⟩,⟨Z3615,(R (R Z7684 u24 24) u64 64),Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R Z5240 u15 15) u79 79),(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨Z2189,Z5801,Z2189,Z2189⟩,⟨Z2942,Z7096,Z2942,Z2942⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3848,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1287 93),(R (R Z5245 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u99 Z2230 99),(R Z5811 u60 60),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z2965,Z7102,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z4246 u15 15) u79 79),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u29 Z1470 29),(R Z5325 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2495 49),(R Z6224 u74 74),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3093,Z7324,Z3093,Z3093⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z4695 u112 112),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R Z1759 u97 97),(R Z5462 u96 96),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R Z2654 u60 60),Z6608,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3335,(R Z7567 u24 24),Z3335,Z3335⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4867 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1969,(R (R Z5658 u96 96) u112 112),Z1969,Z1969⟩,⟨(R Z2810 u39 39),(R Z6866 u108 108),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3620,Z7691,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1346,(R (R (R (R Z5263 u15 15) u79 79) u96 96) u112 112),Z1346,Z1346⟩,⟨(R u45 Z2299 45),(R Z5964 u74 74),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2987,Z7148,Z2987,Z2987⟩⟩,⟨⟨(R u78 Z290 78),(R Z4359 u60 60),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u93 Z1495 93),(R (R Z5363 u84 84) u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2522,Z6380,Z2522,Z2522⟩,⟨Z3176,Z7495,Z3176,Z3176⟩⟩,⟨⟨Z900,(R (R (R Z4780 u15 15) u72 72) u79 79),Z900,Z900⟩,⟨Z1830,(R Z5521 u96 96),Z1830,Z1830⟩,⟨(R u113 Z2708 113),(R Z6672 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3413,(R Z7605 u108 108),Z3413,Z3413⟩⟩,⟨⟨Z1127,(R Z4899 u72 72),Z1127,Z1127⟩,⟨(R u103 (R u99 Z2020 99) 103),(R (R Z5712 u96 96) u112 112),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2831,Z6957,Z2831,Z2831⟩,⟨Z3712,(R Z7729 u64 64),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4030 u72 72) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1382,(R (R Z5281 u15 15) u79 79),Z1382,Z1382⟩,⟨Z2329,(R Z6028 u64 64),Z2329,Z2329⟩,⟨Z3018,(R Z7213 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4470 u96 96),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1554 29),(R Z5386 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2554 113),(R Z6448 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3228,Z7516,Z3228,Z3228⟩⟩,⟨⟨Z941,(R Z4811 u72 72),Z941,Z941⟩,⟨Z1856,Z5594,Z1856,Z1856⟩,⟨Z2757,(R Z6794 u24 24),Z2757,Z2757⟩,⟨Z3501,(R Z7637 u24 24),Z3501,Z3501⟩⟩,⟨⟨Z1148,(R (R Z5210 u15 15) u79 79),Z1148,Z1148⟩,⟨(R u103 Z2057 103),(R (R Z5743 u96 96) u112 112),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2874,(R Z7039 u74 74),Z2874,Z2874⟩,⟨Z3763,(R Z7799 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R (R Z4210 u15 15) u79 79) u96 96),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1410,(R (R (R (R Z5304 u15 15) u60 60) u79 79) u112 112),Z1410,Z1410⟩,⟨(R u45 Z2394 45),Z6152,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3042,(R (R Z7265 u74 74) u108 108),Z3042,Z3042⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),(R Z4603 u112 112),(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5415 u60 60) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2605 113),(R Z6508 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3295,Z7544,Z3295,Z3295⟩⟩,⟨⟨Z992,(R Z4839 u72 72),Z992,Z992⟩,⟨Z1941,Z5618,Z1941,Z1941⟩,⟨Z2779,(R Z6824 u24 24),Z2779,Z2779⟩,⟨Z3575,(R (R Z7667 u24 24) u108 108),Z3575,Z3575⟩⟩,⟨⟨Z1195,(R (R Z5228 u15 15) u79 79),Z1195,Z1195⟩,⟨Z2151,(R (R Z5780 u60 60) u112 112),Z2151,Z2151⟩,⟨Z2890,Z7066,Z2890,Z2890⟩,⟨Z3814,Z7846,Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3854,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1307,(R (R Z5249 u15 15) u79 79),Z1307,Z1307⟩,⟨(R u99 Z2235 99),Z5848,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R Z2970 u60 60),(R Z7108 u24 24),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4262 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1475 29),(R Z5340 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2505 49),(R Z6268 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3101 u108 108),(R (R Z7342 u24 24) u64 64),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4730,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1763 u97 97),(R Z5478 u60 60),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2665,Z6624,Z2665,Z2665⟩,⟨Z3355,(R Z7572 u24 24),Z3355,Z3355⟩⟩,⟨⟨Z1095,(R (R Z4873 u60 60) u72 72),Z1095,Z1095⟩,⟨Z1974,Z5666,Z1974,Z1974⟩,⟨(R u103 Z2816 103),Z6876,(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3637,Z7706,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1355,(R (R (R Z5267 u15 15) u79 79) u96 96),Z1355,Z1355⟩,⟨(R u45 Z2312 45),(R Z5981 u24 24),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2991,Z7165,Z2991,Z2991⟩⟩,⟨⟨Z300,Z4422,Z300,Z300⟩,⟨(R u29 Z1502 29),(R (R (R Z5370 u60 60) u84 84) u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2526 49),Z6396,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3182 u64 64),(R Z7502 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z907,(R (R Z4787 u72 72) u84 84),Z907,Z907⟩,⟨Z1834,(R (R Z5539 u60 60) u96 96),Z1834,Z1834⟩,⟨(R u113 Z2720 113),(R Z6688 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3422,Z7609,Z3422,Z3422⟩⟩,⟨⟨Z1135,(R (R (R (R Z5197 u15 15) u79 79) u84 84) u96 96),Z1135,Z1135⟩,⟨Z2030,(R Z5716 u96 96),Z2030,Z2030⟩,⟨Z2840,(R Z6974 u24 24),Z2840,Z2840⟩,⟨Z3729,Z7743,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z88,(R Z4046 u72 72),Z88,Z88⟩,⟨Z1391,(R (R Z5292 u15 15) u79 79),Z1391,Z1391⟩,⟨(R u45 Z2334 45),Z6072,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3026,(R (R Z7227 u24 24) u74 74),Z3026,Z3026⟩⟩,⟨⟨(R u65 Z447 65),(R Z4518 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1566 29),(R (R Z5398 u84 84) u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2558 113),(R (R Z6465 u24 24) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3235 u64 64),Z7523,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z958,(R Z4817 u72 72),Z958,Z958⟩,⟨(R Z1870 u108 108),(R (R Z5603 u96 96) u112 112),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2764,Z6800,Z2764,Z2764⟩,⟨Z3512,(R (R Z7642 u24 24) u64 64),Z3512,Z3512⟩⟩,⟨⟨(R Z1170 u24 24),(R (R Z5215 u15 15) u79 79),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R Z2082 u72 72) u112 112),(R (R Z5750 u60 60) u96 96),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2878,(R Z7048 u74 74),Z2878,Z2878⟩,⟨Z3769,Z7805,Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4219 u15 15) u79 79),Z141,Z141⟩,⟨Z1414,(R (R Z5308 u15 15) u79 79),Z1414,Z1414⟩,⟨Z2446,(R Z6180 u74 74),Z2446,Z2446⟩,⟨Z3046,(R Z7285 u74 74),Z3046,Z3046⟩⟩,⟨⟨(R u76 Z547 76),Z4618,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1723,Z5433,Z1723,Z1723⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6524,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7548 u108 108),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z999,(R (R Z4850 u72 72) u96 96),Z999,Z999⟩,⟨Z1947,Z5634,Z1947,Z1947⟩,⟨Z2783,Z6833,Z2783,Z2783⟩,⟨Z3586,(R (R Z7671 u24 24) u108 108),Z3586,Z3586⟩⟩,⟨⟨Z1199,(R (R (R Z5232 u15 15) u60 60) u79 79),Z1199,Z1199⟩,⟨Z2170,(R Z5786 u60 60),Z2170,Z2170⟩,⟨(R u49 Z2895 49),Z7085,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1322,(R (R Z5254 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2247,(R Z5865 u112 112),Z2247,Z2247⟩,⟨Z2976,(R Z7113 u24 24),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z232 65),(R Z4275 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1484 93),(R Z5348 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2510 113),Z6288,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3105,(R Z7376 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4771 u15 15) u72 72) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u99 Z1799 99),(R Z5494 u112 112),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2675,(R Z6640 u108 108),Z2675,Z2675⟩,⟨Z3375,Z7578,Z3375,Z3375⟩⟩,⟨⟨(R Z1116 u24 24),(R (R Z4886 u60 60) u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z2007 103),(R Z5675 u112 112),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2820,(R Z6889 u24 24),Z2820,Z2820⟩,⟨Z3672,(R Z7715 u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z3983 u15 15) u72 72) u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1359 u74 74),(R (R (R Z5272 u15 15) u79 79) u112 112),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u109 Z2316 109),Z5992,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2995,(R (R Z7203 u24 24) u74 74),Z2995,Z2995⟩⟩,⟨⟨(R u103 Z342 103),Z4443,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1509 29),(R Z5376 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2530 49),Z6412,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3198,(R Z7507 u24 24),Z3198,Z3198⟩⟩,⟨⟨Z928,(R (R Z4792 u72 72) u84 84),Z928,Z928⟩,⟨Z1838,(R Z5577 u112 112),Z1838,Z1838⟩,⟨Z2742,Z6704,Z2742,Z2742⟩,⟨Z3430,(R (R Z7617 u64 64) u108 108),Z3430,Z3430⟩⟩,⟨⟨Z1139,(R (R (R Z5202 u15 15) u79 79) u84 84),Z1139,Z1139⟩,⟨Z2044,(R Z5723 u96 96),Z2044,Z2044⟩,⟨Z2852,Z6989,Z2852,Z2852⟩,⟨Z3735,(R Z7749 u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4194 u15 15) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1400,(R (R Z5296 u15 15) u79 79),Z1400,Z1400⟩,⟨(R u109 Z2361 109),Z6092,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3031,(R (R Z7234 u24 24) u74 74),Z3031,Z3031⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R Z4546 u96 96),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1594 93),(R Z5404 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2577 49),(R Z6476 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3255,Z7528,Z3255,Z3255⟩⟩,⟨⟨Z979,(R (R Z4827 u72 72) u96 96),Z979,Z979⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5608,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2771,(R Z6811 u108 108),Z2771,Z2771⟩,⟨Z3533,(R (R Z7651 u24 24) u64 64),Z3533,Z3533⟩⟩,⟨⟨Z1179,(R (R (R Z5219 u15 15) u60 60) u79 79),Z1179,Z1179⟩,⟨(R u109 Z2115 109),(R Z5758 u60 60),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2882,Z7054,Z2882,Z2882⟩,⟨Z3794,(R Z7817 u64 64),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z153,(R (R Z4231 u15 15) u79 79),Z153,Z153⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z5312 u15 15) u79 79),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6188 u24 24) u74 74),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3079,Z7309,Z3079,Z3079⟩⟩,⟨⟨(R Z564 u79 79),(R Z4662 u60 60),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1736,Z5441,Z1736,Z1736⟩,⟨Z2640,(R Z6544 u108 108),Z2640,Z2640⟩,⟨Z3318,Z7554,Z3318,Z3318⟩⟩,⟨⟨Z1009,(R (R Z4855 u72 72) u96 96),Z1009,Z1009⟩,⟨Z1954,Z5641,Z1954,Z1954⟩,⟨Z2787,(R Z6841 u108 108),Z2787,Z2787⟩,⟨Z3595,(R Z7679 u24 24),Z3595,Z3595⟩⟩,⟨⟨(R (R Z1250 u72 72) u84 84),(R (R (R Z5236 u15 15) u79 79) u96 96),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R (R Z2185 u74 74) u108 108),Z5798,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u113 Z2933 113),Z7093,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1335,(R (R (R Z5258 u15 15) u79 79) u96 96),Z1335,Z1335⟩,⟨(R (R Z2266 u12 12) u60 60),Z5938,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z2983,(R Z7127 u64 64),Z2983,Z2983⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4303 u60 60) u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u93 Z1489 93),(R Z5359 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2515 113),Z6360,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7490,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z894,(R (R (R Z4775 u15 15) u72 72) u79 79),Z894,Z894⟩,⟨(R u103 (R u99 Z1810 99) 103),(R (R Z5500 u60 60) u112 112),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R Z2679 u84 84),Z6656,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3386,Z7585,Z3386,Z3386⟩⟩,⟨⟨(R Z1121 u24 24),(R (R Z4894 u72 72) u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2012 103),(R (R Z5699 u60 60) u112 112),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u103 Z2827 103),Z6949,(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3689,Z7724,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3998 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1370,(R (R Z5276 u15 15) u79 79),Z1370,Z1370⟩,⟨(R u109 Z2322 109),Z6012,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2999,(R (R Z7208 u74 74) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z357,Z4454,Z357,Z357⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5380 u84 84),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2550 113),Z6432,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3207,(R (R Z7511 u24 24) u64 64),Z3207,Z3207⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4802 u72 72) u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u99 Z1848 99),Z5588,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2750,(R Z6736 u24 24),Z2750,Z2750⟩,⟨Z3495,(R Z7631 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z1144,(R (R (R Z5206 u15 15) u79 79) u84 84),Z1144,Z1144⟩,⟨Z2048,(R Z5736 u96 96),Z2048,Z2048⟩,⟨Z2867,(R Z7017 u108 108),Z2867,Z2867⟩,⟨Z3758,(R Z7762 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4202 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1406,(R (R (R Z5300 u15 15) u60 60) u79 79),Z1406,Z1406⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6132,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3035,(R Z7240 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z512,Z4587,Z512,Z512⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5410 u84 84) u112 112),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2590 49),(R (R Z6489 u24 24) u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3261,Z7540,Z3261,Z3261⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4835 u60 60) u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1931,Z5613,Z1931,Z1931⟩,⟨Z2775,(R Z6819 u24 24),Z2775,Z2775⟩,⟨Z3564,(R Z7663 u24 24),Z3564,Z3564⟩⟩,⟨⟨Z1184,(R (R Z5223 u15 15) u79 79),Z1184,Z1184⟩,⟨(R Z2133 u97 97),Z5770,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2886,Z7060,Z2886,Z2886⟩,⟨Z3800,(R (R Z7831 u64 64) u108 108),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4238 u15 15) u79 79),Z164,Z164⟩,⟨(R u76 Z1449 76),(R Z5318 u84 84),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u49 Z2491 49),(R (R Z6208 u74 74) u108 108),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3085,Z7314,Z3085,Z3085⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4675 u112 112),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1751,Z5452,Z1751,Z1751⟩,⟨(R Z2650 u60 60),Z6560,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3324,(R Z7560 u64 64),Z3324,Z3324⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z4863 u72 72) u112 112),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1963,Z5648,Z1963,Z1963⟩,⟨Z2802,Z6857,Z2802,Z2802⟩,⟨Z3616,(R (R Z7686 u24 24) u64 64),Z3616,Z3616⟩⟩,⟨⟨Z1254,(R (R Z5241 u15 15) u79 79),Z1254,Z1254⟩,⟨Z2199,Z5806,Z2199,Z2199⟩,⟨Z2946,Z7097,Z2946,Z2946⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3849,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1292 93),(R (R Z5246 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u99 Z2232 99),(R Z5843 u112 112),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R Z2967 u60 60),Z7103,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4247 u15 15) u79 79),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u29 Z1471 29),(R Z5328 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2496 49),(R (R Z6232 u64 64) u74 74),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3096,(R Z7335 u24 24),Z3096,Z3096⟩⟩,⟨⟨(R u78 (R (R Z722 u74 74) u77 77) 78),(R Z4706 u112 112),(R u78 (R (R Z722 u74 74) u77 77) 78),(R u78 (R (R Z722 u74 74) u77 77) 78)⟩,⟨(R Z1760 u97 97),(R Z5468 u112 112),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2659,Z6612,Z2659,Z2659⟩,⟨Z3339,(R Z7568 u24 24),Z3339,Z3339⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4869 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1971,(R Z5659 u96 96),Z1971,Z1971⟩,⟨(R Z2811 u39 39),(R (R Z6868 u64 64) u108 108),(R Z2811 u39 39),(R Z2811 u39 39)⟩,⟨Z3632,Z7694,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3879,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1348,(R (R (R Z5264 u15 15) u79 79) u96 96),Z1348,Z1348⟩,⟨(R u45 Z2301 45),Z5968,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2988,(R Z7154 u108 108),Z2988,Z2988⟩⟩,⟨⟨(R u78 Z291 78),Z4381,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u93 Z1497 93),(R (R Z5366 u84 84) u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2523 49),Z6384,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3179 u64 64),Z7499,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z904,(R (R (R (R Z4781 u15 15) u60 60) u72 72) u79 79),Z904,Z904⟩,⟨Z1831,Z5522,Z1831,Z1831⟩,⟨(R u113 Z2713 113),Z6676,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3417,Z7606,Z3417,Z3417⟩⟩,⟨⟨Z1132,(R Z4903 u72 72),Z1132,Z1132⟩,⟨(R u103 (R u99 Z2021 99) 103),(R Z5713 u96 96),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u103 Z2832 103),(R Z6958 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3716,(R Z7731 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4038 u60 60) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1383,(R (R (R Z5282 u15 15) u60 60) u79 79),Z1383,Z1383⟩,⟨(R u45 Z2330 45),(R Z6036 u74 74),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3020 u60 60),(R (R Z7214 u64 64) u74 74),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z406,Z4487,Z406,Z406⟩,⟨(R u29 Z1555 29),(R (R Z5387 u60 60) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2555 113),(R Z6452 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3229,Z7519,Z3229,Z3229⟩⟩,⟨⟨Z945,(R Z4814 u72 72),Z945,Z945⟩,⟨Z1857,Z5596,Z1857,Z1857⟩,⟨Z2759,Z6795,Z2759,Z2759⟩,⟨Z3503,(R Z7638 u24 24),Z3503,Z3503⟩⟩,⟨⟨Z1161,(R (R (R Z5211 u15 15) u79 79) u96 96),Z1161,Z1161⟩,⟨(R u103 Z2059 103),(R (R (R Z5744 u60 60) u96 96) u112 112),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2875,(R Z7040 u74 74),Z2875,Z2875⟩,⟨Z3764,(R Z7800 u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4211 u15 15) u79 79) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1411,(R (R (R Z5305 u15 15) u79 79) u112 112),Z1411,Z1411⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6160,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3043,(R Z7269 u74 74),Z3043,Z3043⟩⟩,⟨⟨(R u76 Z541 76),Z4606,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5416 u60 60) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2612 113),Z6512,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3301,(R Z7545 u64 64),Z3301,Z3301⟩⟩,⟨⟨Z993,(R Z4840 u72 72),Z993,Z993⟩,⟨Z1943,(R Z5620 u112 112),Z1943,Z1943⟩,⟨Z2780,(R Z6826 u24 24),Z2780,Z2780⟩,⟨Z3581,(R (R Z7668 u24 24) u108 108),Z3581,Z3581⟩⟩,⟨⟨Z1196,(R (R Z5229 u15 15) u79 79),Z1196,Z1196⟩,⟨Z2152,(R Z5781 u112 112),Z2152,Z2152⟩,⟨Z2891,Z7082,Z2891,Z2891⟩,⟨Z3816,(R Z7847 u64 64),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3855,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1316,(R (R Z5251 u15 15) u79 79),Z1316,Z1316⟩,⟨(R Z2238 u108 108),(R Z5861 u60 60),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z2972 u60 60),(R Z7110 u24 24),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4266 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1476 29),(R Z5342 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2506 113),Z6272,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3102 u108 108),(R Z7352 u64 64),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R (R Z4768 u15 15) u72 72) u79 79) u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z5489 u112 112),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨Z2666,(R Z6628 u64 64),Z2666,Z2666⟩,⟨Z3357,(R Z7573 u24 24),Z3357,Z3357⟩⟩,⟨⟨Z1102,(R Z4874 u72 72),Z1102,Z1102⟩,⟨Z1975,(R Z5667 u112 112),Z1975,Z1975⟩,⟨Z2817,(R Z6877 u64 64),Z2817,Z2817⟩,⟨Z3639,Z7709,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3895 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1356 u74 74),(R (R Z5268 u15 15) u79 79),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u109 Z2313 109),(R Z5983 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2992,Z7168,Z2992,Z2992⟩⟩,⟨⟨Z303,(R Z4426 u96 96),Z303,Z303⟩,⟨(R u29 Z1504 29),(R (R Z5371 u84 84) u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2527 49),(R Z6400 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3183,(R Z7504 u24 24),Z3183,Z3183⟩⟩,⟨⟨Z908,(R (R (R Z4788 u72 72) u84 84) u96 96),Z908,Z908⟩,⟨Z1835,Z5553,Z1835,Z1835⟩,⟨Z2731,Z6692,Z2731,Z2731⟩,⟨Z3425,Z7610,Z3425,Z3425⟩⟩,⟨⟨Z1136,(R (R (R Z5198 u15 15) u79 79) u84 84),Z1136,Z1136⟩,⟨Z2041,(R Z5718 u96 96),Z2041,Z2041⟩,⟨Z2841,(R (R Z6975 u24 24) u108 108),Z2841,Z2841⟩,⟨Z3730,Z7745,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4047 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1393,(R (R (R Z5293 u15 15) u79 79) u112 112),Z1393,Z1393⟩,⟨(R u45 Z2335 45),(R Z6076 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3028,(R (R Z7230 u24 24) u74 74),Z3028,Z3028⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4534 u96 96) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1568 29),(R Z5399 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2574,(R (R Z6467 u24 24) u108 108),Z2574,Z2574⟩,⟨Z3242,(R Z7524 u108 108),Z3242,Z3242⟩⟩,⟨⟨Z959,(R Z4819 u72 72),Z959,Z959⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5604 u96 96),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2768,(R Z6805 u64 64),Z2768,Z2768⟩,⟨Z3527,(R Z7644 u24 24),Z3527,Z3527⟩⟩,⟨⟨(R Z1172 u24 24),(R (R Z5216 u15 15) u79 79),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2083,Z5754,Z2083,Z2083⟩,⟨Z2879,(R Z7049 u74 74),Z2879,Z2879⟩,⟨Z3773,(R Z7807 u64 64),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z147,(R (R Z4226 u15 15) u79 79),Z147,Z147⟩,⟨Z1415,(R (R Z5309 u15 15) u79 79),Z1415,Z1415⟩,⟨(R Z2456 u64 64),(R Z6184 u74 74),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3047,(R (R Z7291 u64 64) u74 74),Z3047,Z3047⟩⟩,⟨⟨(R u76 Z548 76),Z4619,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1733,Z5434,Z1733,Z1733⟩,⟨(R u113 Z2616 113),Z6528,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨(R (R Z3315 u96 96) u112 112),(R Z7550 u108 108),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨Z1003,(R (R Z4852 u72 72) u96 96),Z1003,Z1003⟩,⟨Z1948,(R Z5635 u60 60),Z1948,Z1948⟩,⟨Z2784,Z6836,Z2784,Z2784⟩,⟨Z3589,(R (R (R Z7672 u24 24) u64 64) u108 108),Z3589,Z3589⟩⟩,⟨⟨Z1200,(R (R Z5233 u15 15) u79 79),Z1200,Z1200⟩,⟨Z2179,(R Z5787 u60 60),Z2179,Z2179⟩,⟨(R u113 Z2921 113),Z7087,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1323,(R (R (R Z5255 u15 15) u60 60) u79 79),Z1323,Z1323⟩,⟨Z2253,(R (R Z5866 u60 60) u112 112),Z2253,Z2253⟩,⟨Z2978,(R Z7114 u24 24),Z2978,Z2978⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4294 u84 84) u112 112),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1485 93),(R Z5353 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2511 113),(R Z6292 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7382 u64 64) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4772 u15 15) u72 72) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u99 Z1800 99),Z5497,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R Z2676 u84 84),(R Z6644 u108 108),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3382,Z7580,Z3382,Z3382⟩⟩,⟨⟨(R Z1117 u24 24),(R Z4887 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 (R u99 Z2008 99) 103),(R Z5688 u112 112),(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨(R u103 Z2821 103),(R Z6903 u74 74),(R u103 Z2821 103),(R u103 Z2821 103)⟩,⟨Z3675,(R (R Z7717 u64 64) u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3990 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1360,(R (R Z5273 u15 15) u79 79),Z1360,Z1360⟩,⟨(R u109 Z2318 109),Z6000,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2996,(R Z7204 u74 74),Z2996,Z2996⟩⟩,⟨⟨(R u103 Z345 103),(R Z4449 u112 112),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1531 93),(R (R Z5377 u84 84) u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2531 49),Z6420,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3202,(R Z7508 u24 24),Z3202,Z3202⟩⟩,⟨⟨Z929,(R (R Z4793 u72 72) u84 84),Z929,Z929⟩,⟨(R Z1839 u35 35),(R (R Z5578 u60 60) u112 112),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2745,(R Z6708 u64 64),Z2745,Z2745⟩,⟨Z3488,(R Z7622 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z1140,(R (R (R (R Z5203 u15 15) u79 79) u84 84) u112 112),Z1140,Z1140⟩,⟨Z2045,(R (R Z5733 u96 96) u112 112),Z2045,Z2045⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6991 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,⟨Z3739,(R (R Z7753 u64 64) u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4195 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1401,(R (R Z5297 u15 15) u79 79),Z1401,Z1401⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6104 u74 74),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3032,(R (R Z7235 u24 24) u74 74),Z3032,Z3032⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R Z4550 u96 96),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5405 u60 60) u84 84),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u49 Z2579 49),(R Z6480 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3258,Z7529,Z3258,Z3258⟩⟩,⟨⟨Z980,(R Z4831 u72 72),Z980,Z980⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5610,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2772,Z6812,Z2772,Z2772⟩,⟨Z3534,(R (R Z7660 u24 24) u108 108),Z3534,Z3534⟩⟩,⟨⟨Z1180,(R (R Z5220 u15 15) u79 79),Z1180,Z1180⟩,⟨(R u109 Z2116 109),Z5759,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2883,Z7055,Z2883,Z2883⟩,⟨Z3795,(R Z7820 u108 108),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z160,(R (R (R Z4233 u15 15) u79 79) u112 112),Z160,Z160⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z5314 u84 84),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6192 u74 74),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3080,Z7310,Z3080,Z3080⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4663 u60 60),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1737,(R Z5443 u96 96),Z1737,Z1737⟩,⟨Z2644,Z6548,Z2644,Z2644⟩,⟨Z3319,Z7555,Z3319,Z3319⟩⟩,⟨⟨(R Z1011 u24 24),(R (R (R Z4856 u60 60) u72 72) u96 96),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1957,(R Z5643 u112 112),Z1957,Z1957⟩,⟨Z2789,Z6842,Z2789,Z2789⟩,⟨Z3613,(R Z7680 u24 24),Z3613,Z3613⟩⟩,⟨⟨(R (R Z1251 u72 72) u96 96),(R (R Z5237 u15 15) u79 79),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R Z2187 u74 74),(R Z5799 u60 60),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u113 Z2934 113),(R Z7094 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1337,(R (R (R Z5259 u15 15) u79 79) u96 96),Z1337,Z1337⟩,⟨(R (R Z2267 u12 12) u60 60),Z5942,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z2984,Z7129,Z2984,Z2984⟩⟩,⟨⟨Z270,(R Z4326 u96 96),Z270,Z270⟩,⟨(R u93 Z1490 93),(R (R Z5360 u60 60) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2517 113),Z6364,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7491,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z895,(R (R (R Z4777 u15 15) u72 72) u79 79),Z895,Z895⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z5501 u112 112),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R Z2680 u84 84),Z6660,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3395,(R Z7587 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z1122,(R (R (R Z4895 u60 60) u72 72) u112 112),Z1122,Z1122⟩,⟨(R u103 Z2013 103),(R Z5700 u112 112),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2828,Z6951,Z2828,Z2828⟩,⟨Z3691,Z7725,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4006 u72 72) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1375,(R (R Z5278 u15 15) u79 79),Z1375,Z1375⟩,⟨(R u109 Z2323 109),Z6016,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3011,(R Z7209 u74 74),Z3011,Z3011⟩⟩,⟨⟨Z360,(R Z4458 u60 60),Z360,Z360⟩,⟨(R u93 Z1535 93),(R Z5381 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2551 113),Z6436,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3208,Z7512,Z3208,Z3208⟩⟩,⟨⟨(R Z933 u84 84),(R Z4804 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u99 Z1850 99),Z5591,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2754,(R (R Z6752 u24 24) u74 74),Z2754,Z2754⟩,⟨Z3496,(R Z7633 u24 24),Z3496,Z3496⟩⟩,⟨⟨Z1145,(R (R (R Z5207 u15 15) u79 79) u84 84),Z1145,Z1145⟩,⟨Z2049,(R Z5739 u96 96),Z2049,Z2049⟩,⟨Z2868,Z7028,Z2868,Z2868⟩,⟨Z3759,(R Z7767 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z4203 u15 15) u79 79),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1407,(R (R Z5301 u15 15) u79 79),Z1407,Z1407⟩,⟨Z2382,Z6140,Z2382,Z2382⟩,⟨Z3037,(R Z7245 u74 74),Z3037,Z3037⟩⟩,⟨⟨Z532,Z4595,Z532,Z532⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5411 u84 84) u112 112),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2602 113),(R (R Z6492 u24 24) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3263,Z7541,Z3263,Z3263⟩⟩,⟨⟨(R Z986 u84 84),(R Z4836 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1936,(R Z5614 u60 60),Z1936,Z1936⟩,⟨Z2776,(R Z6821 u24 24),Z2776,Z2776⟩,⟨Z3566,(R Z7664 u24 24),Z3566,Z3566⟩⟩,⟨⟨Z1186,(R (R (R Z5224 u15 15) u79 79) u96 96),Z1186,Z1186⟩,⟨Z2136,(R Z5776 u60 60),Z2136,Z2136⟩,⟨Z2887,(R Z7061 u108 108),Z2887,Z2887⟩,⟨Z3810,Z7835,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4239 u15 15) u79 79),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u76 Z1455 76),(R Z5320 u84 84),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u49 Z2492 49),(R Z6212 u74 74),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3087,Z7316,Z3087,Z3087⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R Z4682 u60 60),(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1752,(R Z5454 u96 96),Z1752,Z1752⟩,⟨Z2651,Z6564,Z2651,Z2651⟩,⟨Z3326,Z7562,Z3326,Z3326⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4864 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1966,(R Z5653 u96 96),Z1966,Z1966⟩,⟨Z2805,Z6860,Z2805,Z2805⟩,⟨Z3617,(R (R Z7687 u24 24) u64 64),Z3617,Z3617⟩⟩,⟨⟨(R u29 Z1255 29),(R (R (R Z5242 u15 15) u79 79) u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2210 u35 35),(R Z5807 u112 112),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2952,Z7099,Z2952,Z2952⟩,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3850,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1293 93),(R (R (R Z5247 u15 15) u79 79) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u99 Z2233 99),(R (R Z5844 u60 60) u112 112),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R Z2968 u60 60),Z7105,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4250 u15 15) u79 79),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u29 Z1472 29),(R Z5330 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2499 49),Z6244,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3099 u108 108),(R (R Z7336 u24 24) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z830,(R Z4707 u112 112),Z830,Z830⟩,⟨(R Z1761 u97 97),Z5474,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2660,Z6616,Z2660,Z2660⟩,⟨Z3351,(R Z7570 u24 24),Z3351,Z3351⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4871 u72 72) u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1972,(R Z5661 u96 96),Z1972,Z1972⟩,⟨(R Z2812 u39 39),Z6871,(R Z2812 u39 39),(R Z2812 u39 39)⟩,⟨Z3633,(R Z7696 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨Z1351,(R (R (R (R Z5265 u15 15) u60 60) u79 79) u96 96),Z1351,Z1351⟩,⟨(R u45 Z2303 45),Z5976,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2989,(R Z7156 u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u78 Z293 78),(R Z4402 u112 112),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R (R Z5368 u84 84) u96 96) u112 112),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2524 49),Z6388,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3180 u64 64),(R Z7500 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z905,(R (R (R Z4782 u15 15) u72 72) u79 79),Z905,Z905⟩,⟨Z1832,(R Z5527 u112 112),Z1832,Z1832⟩,⟨(R u113 Z2714 113),Z6680,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3418,Z7607,Z3418,Z3418⟩⟩,⟨⟨Z1133,(R (R (R Z5193 u15 15) u79 79) u84 84),Z1133,Z1133⟩,⟨(R u103 (R u99 Z2022 99) 103),(R (R Z5714 u60 60) u96 96),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u103 Z2833 103),(R Z6971 u24 24),(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3725,(R Z7741 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4039 u60 60) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1388,(R (R Z5283 u15 15) u79 79),Z1388,Z1388⟩,⟨(R u45 Z2331 45),(R Z6056 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3021 u60 60),(R (R Z7215 u24 24) u74 74),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4494 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1557 29),(R Z5388 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2556 113),(R Z6456 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3233 u64 64),Z7520,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z953,(R (R Z4815 u72 72) u96 96),Z953,Z953⟩,⟨Z1860,(R Z5598 u96 96),Z1860,Z1860⟩,⟨Z2762,Z6798,Z2762,Z2762⟩,⟨Z3505,(R Z7639 u24 24),Z3505,Z3505⟩⟩,⟨⟨Z1167,(R (R Z5212 u15 15) u79 79),Z1167,Z1167⟩,⟨(R u103 Z2062 103),(R (R Z5745 u96 96) u112 112),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2876,(R (R Z7041 u24 24) u74 74),Z2876,Z2876⟩,⟨Z3765,(R Z7801 u108 108),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z4215 u15 15) u79 79),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1412,(R (R (R Z5306 u15 15) u79 79) u112 112),Z1412,Z1412⟩,⟨(R u109 Z2420 109),Z6164,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3044,(R (R Z7271 u64 64) u74 74),Z3044,Z3044⟩⟩,⟨⟨(R u76 Z542 76),(R Z4610 u60 60),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5420 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6516,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨(R Z3312 u96 96),(R Z7546 u108 108),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨Z997,(R (R Z4844 u72 72) u112 112),Z997,Z997⟩,⟨Z1945,Z5621,Z1945,Z1945⟩,⟨Z2781,(R (R Z6828 u24 24) u64 64),Z2781,Z2781⟩,⟨Z3582,(R (R Z7669 u24 24) u108 108),Z3582,Z3582⟩⟩,⟨⟨Z1197,(R (R (R Z5230 u15 15) u79 79) u112 112),Z1197,Z1197⟩,⟨Z2156,(R Z5782 u112 112),Z2156,Z2156⟩,⟨Z2892,(R Z7083 u24 24),Z2892,Z2892⟩,⟨Z3818,(R Z7848 u64 64),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3856,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1317,(R (R Z5252 u15 15) u79 79),Z1317,Z1317⟩,⟨Z2243,(R (R Z5863 u60 60) u112 112),Z2243,Z2243⟩,⟨Z2973,(R (R Z7111 u24 24) u108 108),Z2973,Z2973⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4270 u84 84) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1477 29),(R Z5345 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2507 113),Z6276,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3103 u108 108),(R Z7361 u64 64),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4769 u15 15) u72 72) u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5490,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨Z2668,(R Z6632 u108 108),Z2668,Z2668⟩,⟨Z3359,(R Z7575 u24 24),Z3359,Z3359⟩⟩,⟨⟨Z1105,(R Z4875 u72 72),Z1105,Z1105⟩,⟨Z1976,(R Z5669 u60 60),Z1976,Z1976⟩,⟨Z2818,(R Z6880 u64 64),Z2818,Z2818⟩,⟨Z3641,(R Z7711 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3959,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1357 u74 74),(R (R Z5270 u15 15) u79 79),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u109 Z2314 109),(R Z5984 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2993,(R Z7174 u74 74),Z2993,Z2993⟩⟩,⟨⟨(R Z323 u39 39),Z4430,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1505 29),(R Z5373 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2528 49),(R Z6404 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3195,(R (R Z7505 u24 24) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z926,(R (R Z4789 u72 72) u84 84),Z926,Z926⟩,⟨Z1836,(R Z5554 u112 112),Z1836,Z1836⟩,⟨Z2734,Z6696,Z2734,Z2734⟩,⟨Z3427,(R Z7611 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z1137,(R (R (R Z5199 u15 15) u79 79) u84 84),Z1137,Z1137⟩,⟨Z2042,(R (R Z5720 u96 96) u112 112),Z2042,Z2042⟩,⟨Z2843,(R Z6979 u24 24),Z2843,Z2843⟩,⟨Z3732,(R Z7747 u64 64),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4190 u15 15) u79 79) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1394,(R (R Z5294 u15 15) u79 79),Z1394,Z1394⟩,⟨(R u45 Z2337 45),Z6080,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3029,(R (R (R Z7231 u24 24) u74 74) u108 108),Z3029,Z3029⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R Z4538 u96 96),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R u93 Z1590 93),(R Z5401 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2575,(R (R Z6468 u24 24) u108 108),Z2575,Z2575⟩,⟨Z3244,Z7525,Z3244,Z3244⟩⟩,⟨⟨Z960,(R (R Z4821 u72 72) u112 112),Z960,Z960⟩,⟨(R u109 Z1905 109),(R (R Z5605 u60 60) u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2769,(R Z6806 u24 24),Z2769,Z2769⟩,⟨Z3528,(R (R Z7645 u24 24) u108 108),Z3528,Z3528⟩⟩,⟨⟨Z1175,(R (R (R Z5217 u15 15) u79 79) u112 112),Z1175,Z1175⟩,⟨(R u45 Z2084 45),(R Z5756 u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2880,(R Z7050 u74 74),Z2880,Z2880⟩,⟨Z3774,Z7810,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z148,(R (R Z4227 u15 15) u79 79),Z148,Z148⟩,⟨Z1418,(R (R (R Z5310 u15 15) u60 60) u79 79),Z1418,Z1418⟩,⟨(R Z2457 u16 16),(R (R Z6185 u24 24) u74 74),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3049,Z7307,Z3049,Z3049⟩⟩,⟨⟨Z554,Z4651,Z554,Z554⟩,⟨Z1734,(R Z5438 u112 112),Z1734,Z1734⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z6532 u64 64),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,⟨(R (R Z3316 u96 96) u112 112),(R (R Z7551 u64 64) u108 108),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨Z1004,(R (R Z4853 u72 72) u96 96),Z1004,Z1004⟩,⟨Z1950,Z5636,Z1950,Z1950⟩,⟨Z2785,(R Z6838 u64 64),Z2785,Z2785⟩,⟨Z3591,(R Z7675 u24 24),Z3591,Z3591⟩⟩,⟨⟨Z1231,(R (R Z5234 u15 15) u79 79),Z1231,Z1231⟩,⟨(R Z2183 u108 108),Z5788,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2927 113),(R Z7088 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1327,(R (R Z5256 u15 15) u79 79),Z1327,Z1327⟩,⟨(R Z2264 u12 12),Z5874,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2979,(R (R Z7117 u24 24) u64 64),Z2979,Z2979⟩⟩,⟨⟨Z247,(R Z4297 u84 84),Z247,Z247⟩,⟨(R u93 Z1486 93),(R Z5357 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),Z6352,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7390,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R (R Z4773 u15 15) u72 72) u79 79) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5498,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R Z2677 u84 84),(R Z6648 u108 108),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3384,(R Z7581 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R Z1118 u24 24),(R Z4888 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 (R u99 Z2009 99) 103),(R Z5690 u60 60),(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨Z2822,Z6946,Z2822,Z2822⟩,⟨Z3677,Z7720,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3991 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1368,(R (R (R Z5274 u15 15) u60 60) u79 79),Z1368,Z1368⟩,⟨(R u109 Z2319 109),(R Z6004 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2997,(R Z7205 u74 74),Z2997,Z2997⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4450 u112 112),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5378 u84 84),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2532 49),(R Z6424 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3205,(R Z7509 u24 24),Z3205,Z3205⟩⟩,⟨⟨(R Z930 u84 84),(R (R (R Z4794 u72 72) u84 84) u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u99 Z1845 99),(R Z5579 u112 112),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2748,(R Z6712 u64 64),Z2748,Z2748⟩,⟨Z3489,Z7625,Z3489,Z3489⟩⟩,⟨⟨Z1142,(R (R (R Z5204 u15 15) u79 79) u84 84),Z1142,Z1142⟩,⟨Z2046,(R Z5734 u96 96),Z2046,Z2046⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6994 u108 108),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,⟨Z3741,(R Z7758 u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4198 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1403,(R (R (R Z5298 u15 15) u79 79) u112 112),Z1403,Z1403⟩,⟨(R u109 Z2363 109),Z6116,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3033,(R (R (R Z7237 u24 24) u64 64) u74 74),Z3033,Z3033⟩⟩,⟨⟨(R Z483 u12 12),(R Z4578 u60 60),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5408 u84 84) u112 112),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2586 49),(R Z6484 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3259,(R Z7530 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z981,(R Z4832 u72 72),Z981,Z981⟩,⟨Z1924,Z5611,Z1924,Z1924⟩,⟨Z2773,(R Z6817 u64 64),Z2773,Z2773⟩,⟨Z3536,(R Z7661 u24 24),Z3536,Z3536⟩⟩,⟨⟨Z1181,(R (R Z5221 u15 15) u79 79),Z1181,Z1181⟩,⟨(R u109 Z2121 109),Z5768,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2884,(R Z7056 u24 24),Z2884,Z2884⟩,⟨Z3797,(R Z7825 u108 108),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4234 u15 15) u79 79) u112 112),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u76 Z1442 76),(R (R Z5316 u84 84) u96 96),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6196 u74 74),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3082,Z7312,Z3082,Z3082⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4670,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1749,(R Z5449 u112 112),Z1749,Z1749⟩,⟨Z2647,Z6552,Z2647,Z2647⟩,⟨Z3320,(R Z7556 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z1042,(R (R Z4857 u72 72) u96 96),Z1042,Z1042⟩,⟨Z1961,(R (R Z5644 u60 60) u112 112),Z1961,Z1961⟩,⟨Z2792,(R Z6847 u64 64),Z2792,Z2792⟩,⟨Z3614,(R (R Z7681 u24 24) u64 64),Z3614,Z3614⟩⟩,⟨⟨(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R Z5238 u15 15) u79 79),(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,⟨(R (R Z2188 u74 74) u108 108),Z5800,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u113 Z2939 113),(R Z7095 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1342,(R (R (R Z5261 u15 15) u79 79) u96 96),Z1342,Z1342⟩,⟨(R (R Z2268 u12 12) u60 60),Z5956,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z2985,(R Z7145 u108 108),Z2985,Z2985⟩⟩,⟨⟨(R u78 Z281 78),(R Z4350 u112 112),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u93 Z1492 93),(R Z5361 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2519 113),Z6372,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7493,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z896,(R (R (R Z4778 u15 15) u72 72) u79 79),Z896,Z896⟩,⟨Z1818,(R Z5502 u112 112),Z1818,Z1818⟩,⟨(R u49 Z2682 49),Z6664,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3399,Z7589,Z3399,Z3399⟩⟩,⟨⟨Z1124,(R (R Z4896 u72 72) u112 112),Z1124,Z1124⟩,⟨(R u103 (R u99 Z2015 99) 103),(R Z5701 u112 112),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u103 Z2829 103),(R Z6952 u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3708,(R Z7726 u64 64),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4010 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1378,(R (R Z5279 u15 15) u79 79),Z1378,Z1378⟩,⟨(R u109 Z2325 109),Z6020,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3012,(R Z7210 u74 74),Z3012,Z3012⟩⟩,⟨⟨Z366,(R Z4459 u60 60),Z366,Z366⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5383 u84 84),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2552 113),Z6440,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3209,Z7514,Z3209,Z3209⟩⟩,⟨⟨Z934,(R (R Z4808 u72 72) u112 112),Z934,Z934⟩,⟨(R u99 Z1851 99),Z5592,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2755,(R Z6778 u64 64),Z2755,Z2755⟩,⟨Z3498,(R Z7635 u24 24),Z3498,Z3498⟩⟩,⟨⟨Z1146,(R (R Z5208 u15 15) u79 79),Z1146,Z1146⟩,⟨Z2050,(R (R Z5740 u60 60) u96 96),Z2050,Z2050⟩,⟨Z2871,Z7029,Z2871,Z2871⟩,⟨Z3761,(R Z7797 u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4206 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1408,(R (R Z5302 u15 15) u79 79),Z1408,Z1408⟩,⟨(R u45 Z2383 45),(R Z6144 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3038,(R (R Z7247 u64 64) u74 74),Z3038,Z3038⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4597,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5412 u60 60) u84 84),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2603 113),Z6496,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3291,Z7542,Z3291,Z3291⟩⟩,⟨⟨Z988,(R Z4837 u72 72),Z988,Z988⟩,⟨Z1937,Z5615,Z1937,Z1937⟩,⟨Z2777,(R (R Z6822 u24 24) u108 108),Z2777,Z2777⟩,⟨Z3570,(R Z7665 u24 24),Z3570,Z3570⟩⟩,⟨⟨Z1187,(R (R Z5225 u15 15) u79 79),Z1187,Z1187⟩,⟨Z2149,Z5778,Z2149,Z2149⟩,⟨Z2888,Z7062,Z2888,Z2888⟩,⟨Z3811,(R Z7841 u64 64),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4242 u15 15) u60 60) u79 79),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1461 u84 84) u96 96),(R (R Z5322 u84 84) u112 112),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R u49 Z2493 49),(R Z6216 u74 74),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3089,Z7318,Z3089,Z3089⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4690,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1755,(R (R Z5459 u96 96) u112 112),Z1755,Z1755⟩,⟨(R Z2652 u60 60),(R Z6568 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3328,(R Z7563 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4865 u60 60) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1967,(R Z5654 u96 96),Z1967,Z1967⟩,⟨(R Z2808 u39 39),(R Z6862 u64 64),(R Z2808 u39 39),(R Z2808 u39 39)⟩,⟨Z3618,Z7689,Z3618,Z3618⟩⟩,⟨⟨(R u93 Z1281 93),(R (R Z5243 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2211 u35 35),(R (R Z5808 u60 60) u112 112),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z2953,(R Z7100 u108 108),Z2953,Z2953⟩,Z3845⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34350 ok34350)
