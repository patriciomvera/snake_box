import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s30833 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 1062946276330831904) (lf 57349)) (node (lf 1466531) (lf 117660629778448) (lf 1466531) (lf 1466531)) (node (lf 516143) (lf 1135017068803457068) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 1130531063107223622) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739467) (lf 878296495806578716) (lf 1071984265669705764) (lf 1006739467)) (node (lf 97318390292621) (lf 7896017195049270280216) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638012103) (lf 138551888445512) (lf 15638012103) (lf 15638012103)) (node (lf 16443547861) (lf 6789140486433576091660) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161207443) (lf 138550143377454) (lf 8707755023276515573828) (lf 14161207443)) (node (lf 3691421747) (lf 7896026204447548293148) (lf 3691421747) (lf 3691421747)) (node (lf 7852433491) (lf 1130485979774369812) (lf 7852433491) (lf 7852433491)) (node (lf 3178773) (lf 7674638246268285353998) (lf 3178773) (lf 3178773))) (node (node (lf 7896026205551489900678) (lf 783712100156669968) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925142) (lf 7822320294045380313118) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305037) (lf 882795697320525860) (lf 15101305037) (lf 15101305037)) (node (lf 3326265) (lf 9076843000750429503508) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1335435) (lf 95668450738192) (lf 1044943972181000224) (lf 1335435)) (node (lf 30239724216359) (lf 16913268752) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115490054320) (lf 123158188638254) (lf 106115490054320) (lf 106115490054320)) (node (lf 9224444023324234301610) (lf 130857454231656) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 80999653353768227677749252) (lf 963877533110681628) (lf 8560181054193896308774) (lf 80999653353768227677749252)) (node (lf 8707709976289488486540) (lf 1008916277894905880) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551661581) (lf 138553499123784) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896681) (lf 7305739392490930634764) (lf 16577896681) (lf 16577896681))) (node (node (lf 117108257235091) (lf 109964250579016) (lf 9076861048134287851600) (lf 117108257235091)) (node (lf 93089501971846011145191444) (lf 7896161312436369653788) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839151175) (lf 1130533258775068692) (lf 5839151175) (lf 5839151175)) (node (lf 3473693) (lf 1071984264193310734) (lf 3473693) (lf 3473693))) (node (node (lf 12416393365) (lf 918821190502694928) (lf 12416393365) (lf 12416393365)) (node (lf 12953526455) (lf 963864884028997672) (lf 12953526455) (lf 12953526455)) (node (lf 15101313232) (lf 1130512369261789222) (lf 15101313232) (lf 15101313232)) (node (lf 3227975) (lf 8560027923010472411158) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 15033720848) (lf 1071947981785448484) (lf 10000375941)) (node (lf 57727112241189) (lf 864778000074522648) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747289221) (lf 123158188687412) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040935654) (lf 639588115048153100) (lf 16040935654) (lf 16040935654))) (node (node (lf 25840603766799) (lf 918841536971112478) (lf 9002893910262034235440) (lf 25840603766799)) (node (lf 131403519221927) (lf 7526983236581629083676) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707800064226900869260) (lf 828747552983023628) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1139548161054703804) (lf 6789068429939049660430) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 7822230220957885309060) (lf 954873077803057219) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 6936804533563976614036) (lf 7822194193255813709854) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167561) (lf 1130517865746268182) (lf 5839167561) (lf 5839167561)) (node (lf 3162407) (lf 6493992585651732906004) (lf 3162407) (lf 3162407))) (node (node (lf 85837127663781805736280076) (lf 105564659351568) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548459) (lf 109964048269352) (lf 1548459) (lf 1548459)) (node (lf 1990819) (lf 1130517867491098672) (lf 1990819) (lf 1990819)) (node (lf 3211609) (lf 8560172038198548529174) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1630343) (lf 900809545872900120) (lf 7674728330355460833316) (lf 1630343)) (node (lf 11611234443) (lf 7379472332187444281368) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 138551351492662) (lf 1646665) (lf 1646665)) (node (lf 1657384043480219696) (lf 6493929530858903093260) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 26940249612303) (lf 112161125400616) (lf 1071964475802288184) (lf 26940249612303)) (node (lf 26941189365777) (lf 7822194192156302082076) (lf 26941189365777) (lf 26941189365777)) (node (lf 5436448841) (lf 738675560569667598) (lf 5436448841) (lf 5436448841)) (node (lf 3482023) (lf 130851413426190) (lf 3482023) (lf 3482023))) (node (node (lf 118207768879251) (lf 711652306021711888) (lf 118207768879251) (lf 118207768879251)) (node (lf 93694038668630720082395158) (lf 1008905283181117470) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810587) (lf 108862053597216) (lf 1810587) (lf 1810587)) (node (lf 3440943) (lf 7674638249566820237332) (lf 3440943) (lf 3440943))) (node (node (lf 999903581552459926) (lf 105565196288016) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094009373) (lf 138552827101224) (lf 4094009373) (lf 4094009373)) (node (lf 16443613413) (lf 130854233006136) (lf 16443613413) (lf 16443613413)) (node (lf 3342697) (lf 936838887815544864) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 155659) (lf 3506559) (lf 891813885987192864) (lf 155659)) (node (lf 88255274414894044227608610) (lf 963880277192015888) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575583) (lf 1008922876306948140) (lf 12953575583) (lf 12953575583)) (node (lf 16577781959) (lf 138004682817606) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476770955) (lf 819740898585133084) (lf 7231916401692590342182) (lf 11476770955)) (node (lf 103915728511141) (lf 7379517368183718068248) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638077641) (lf 138552156880972) (lf 15638077641) (lf 15638077641)) (node (lf 139104664330421) (lf 1071946880663191564) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46732801122323) (lf 900818886352986164) (lf 9076734940747651481668) (lf 46732801122323)) (node (lf 12282388627) (lf 954868684588482588) (lf 12282388627) (lf 12282388627)) (node (lf 7852433429) (lf 1130494775867523092) (lf 7852433429) (lf 7852433429)) (node (lf 3326229) (lf 7674674275065304383502) (lf 3326229) (lf 3326229))) (node (node (lf 31337759301653) (lf 900805692213133328) (lf 31337759301653) (lf 31337759301653)) (node (lf 1515577) (lf 7822338308443889827870) (lf 1515577) (lf 1515577)) (node (lf 16980353237) (lf 936838892849070116) (lf 16980353237) (lf 16980353237)) (node (lf 3506491) (lf 792716001010778134) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 12886237200) (lf 130857453813792) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 6420169582758764707864) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 680003) (lf 1008918478394589230) (lf 680003) (lf 680003)) (node (lf 139104127639725) (lf 130857722667116) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112710479093899) (lf 138551552606236) (lf 9003074048749571244070) (lf 112710479093899)) (node (lf 26941189316623) (lf 1008918476918194200) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947084) (lf 1135024767532449868) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16510779624) (lf 7305793435686459179020) (lf 16510779624) (lf 16510779624))) (node (node (lf 99516339658901) (lf 116561118781524) (lf 9076897092324469669996) (lf 99516339658901)) (node (lf 93091568025198314593222676) (lf 1135024764311224348) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5839052823) (lf 85222217744406) (lf 5839052823) (lf 5839052823)) (node (lf 3408159) (lf 6789077440436839301140) (lf 3408159) (lf 3408159))) (node (node (lf 221203) (lf 138549068546064) (lf 221203) (lf 221203)) (node (lf 12416622745) (lf 105564793585704) (lf 12416622745) (lf 12416622745)) (node (lf 1925349) (lf 1130531060959739942) (lf 1925349) (lf 1925349)) (node (lf 3375437) (lf 8560036930209727168534) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221666949) (lf 16911982608) (lf 7674638258362913259556) (lf 13221666949)) (node (lf 31339370061861) (lf 7895918115857467949080) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412670170696942895236) (lf 1008916279773954100) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040902830) (lf 7674485122781442850828) (lf 16040902830) (lf 16040902830))) (node (node (lf 81604190059559036492267526) (lf 963857187447791646) (lf 8707755012281399296048) (lf 81604190059559036492267526)) (node (lf 131403384971431) (lf 1134993977985187868) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436399631) (lf 1130512367516958732) (lf 5436399631) (lf 5436399631)) (node (lf 974911) (lf 6051207674188580175886) (lf 974911) (lf 974911))) (node (node (lf 47830836387863) (lf 963882476215304259) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424645268) (lf 6715398556030482104350) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 189121772027976) (lf 130852286808086) (lf 189121772027976) (lf 189121772027976)) (node (lf 3309863) (lf 8707601874500905631764) (lf 3309863) (lf 3309863))) (node (node (lf 990878240020267148) (lf 123156845395984) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564843) (lf 16913006632) (lf 1564843) (lf 1564843)) (node (lf 7852597349) (lf 138004682637360) (lf 7852597349) (lf 7852597349)) (node (lf 3342681) (lf 1071965573032230934) (lf 3342681) (lf 3342681)))) (node (node (node (lf 11208417415) (lf 954852741401444376) (lf 7674737337554715590692) (lf 11208417415)) (node (lf 1417261) (lf 1008900884731887640) (lf 1417261) (lf 1417261)) (node (lf 5436416071) (lf 1135017069474545718) (lf 5436416071) (lf 5436416071)) (node (lf 9224480056519836713138) (lf 1071939184081682444) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44532435656717) (lf 16912769064) (lf 8707755016679445807160) (lf 44532435656717)) (node (lf 3288719377) (lf 6641611578635998052380) (lf 3288719377) (lf 3288719377)) (node (lf 14027423944) (lf 882790748645785614) (lf 14027423944) (lf 14027423944)) (node (lf 3244301) (lf 6789140487533087719438) (lf 3244301) (lf 3244301))) (node (node (lf 100615582834823) (lf 810731499300257808) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104730988573316399126) (lf 7527091324072197799966) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1826971) (lf 138004279394336) (lf 1826971) (lf 1826971)) (node (lf 3391797) (lf 9076590799171296296980) (lf 3391797) (lf 3391797))) (node (node (lf 18144022470673) (lf 123157382332432) (lf 18144022470673) (lf 18144022470673)) (node (lf 16980123837) (lf 1008901985585709100) (lf 16980123837) (lf 16980123837)) (node (lf 16443547813) (lf 891820488761327684) (lf 16443547813) (lf 16443547813)) (node (lf 3195253) (lf 1107975676205760544) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1204357) (lf 89620398407696) (lf 1098979471933243424) (lf 1204357)) (node (lf 99517413499013) (lf 963882476215304208) (lf 99517413499013) (lf 99517413499013)) (node (lf 864796144030826654) (lf 7822230230848925761582) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1908841) (lf 1062963871671484496) (lf 1908841) (lf 1908841))) (node (node (lf 24740957888523) (lf 900809546141335580) (lf 7305739406784581795878) (lf 24740957888523)) (node (lf 130304007577741) (lf 900825488791502872) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772262603) (lf 123159665180758) (lf 15772262603) (lf 15772262603)) (node (lf 13798700558169410289718) (lf 7231916387398939181068) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 46732801187861) (lf 123157383241780) (lf 8560226107782356140102) (lf 46732801187861)) (node (lf 31339638579237) (lf 7527172387765978988572) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470204565) (lf 1130504671472320532) (lf 134704470204565) (lf 134704470204565)) (node (lf 3277079) (lf 8560172033800502018062) (lf 3277079) (lf 3277079))) (node (node (lf 31338296188949) (lf 138548934311952) (lf 31338296188949) (lf 31338296188949)) (node (lf 31339638497305) (lf 7896161313535881281566) (lf 31339638497305) (lf 31339638497305)) (node (lf 16980353181) (lf 138004682539044) (lf 16980353181) (lf 16980353181)) (node (lf 3178821) (lf 1062931982679539734) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 112155286593552) (lf 1108019656671526944) (lf 4630618117)) (node (lf 127005875298439) (lf 7822122132363240767512) (lf 127005875298439) (lf 127005875298439)) (node (lf 1613893) (lf 864791196093300788) (lf 1613893) (lf 1613893)) (node (lf 130307497500845) (lf 1108015261108060268) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552966797) (lf 819744752982736926) (lf 7674674293757002055728) (lf 112711552966797)) (node (lf 11142049619144025096206) (lf 1135023664531144728) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 130306155323589) (lf 138553499238486) (lf 130306155323589) (lf 130306155323589)) (node (lf 16510681272) (lf 8707754992490189996044) (lf 16510681272) (lf 16510681272))) (node (node (lf 117110136316053) (lf 117660629778499) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322573477) (lf 105563719794718) (lf 134702322573477) (lf 134702322573477)) (node (lf 12618104419007622332438) (lf 1130494776001740822) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3522847) (lf 747678904554356756) (lf 3522847) (lf 3522847))) (node (node (lf 1269899) (lf 12885229584) (lf 1269899) (lf 1269899)) (node (lf 499763) (lf 954862082686615592) (lf 499763) (lf 499763)) (node (lf 1925351) (lf 1130537658029604902) (lf 1925351) (lf 1925351)) (node (lf 3359055) (lf 9002803823975835500566) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617368583) (lf 734173610880778264) (lf 9002803831672416895012) (lf 2617368583)) (node (lf 10920724719606218145828) (lf 900803493189976088) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 98531217821732469624815622) (lf 1008918478797242420) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315726385) (lf 6051198665889813790732) (lf 7315726385) (lf 7315726385))) (node (node (lf 86871016292486) (lf 138549068849182) (lf 8707908134668730171440) (lf 86871016292486)) (node (lf 7010555477762724118670) (lf 900805692213231644) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 183623811121166) (lf 1130531059214909452) (lf 183623811121166) (lf 183623811121166)) (node (lf 3195139) (lf 7674521152677973508110) (lf 3195139) (lf 3195139))) (node (node (lf 47832447049751) (lf 963886874261880899) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772698647) (lf 7822203200455068467230) (lf 31339772698647) (lf 31339772698647)) (node (lf 189121771929624) (lf 90170355646496) (lf 189121771929624) (lf 189121771929624)) (node (lf 3244331) (lf 6789149498030877360148) (lf 3244331) (lf 3244331))) (node (node (lf 1302559) (lf 105564793585680) (lf 1302559) (lf 1302559)) (node (lf 1466523) (lf 138551887462440) (lf 1466523) (lf 1466523)) (node (lf 7315693605) (lf 1130538758212337712) (lf 7315693605) (lf 7315693605)) (node (lf 3490139) (lf 9003074039953478221846) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13490135173) (lf 123156242300952) (lf 9002902910864219226148) (lf 13490135173)) (node (lf 59926672416781) (lf 7527055291976643887128) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874309) (lf 1008922876978036790) (lf 57729796874309) (lf 57729796874309)) (node (lf 13724904574675183108148) (lf 792710503452639244) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 82209907429036952849072140) (lf 918828892922937388) (lf 8707800052675719594040) (lf 82209907429036952849072140)) (node (lf 3288670225) (lf 7379508363183486566428) (lf 3288670225) (lf 3288670225)) (node (lf 5839167571) (lf 1130517865209397262) (lf 5839167571) (lf 5839167571)) (node (lf 3244303) (lf 8560027918612425900046) (lf 3244303) (lf 3244303))) (node (node (lf 118208171532435) (lf 918817891967762448) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669479) (lf 1135007172259135518) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056395) (lf 135247849324571) (lf 2056395) (lf 2056395)) (node (lf 3408183) (lf 1071957876316504084) (lf 3408183) (lf 3408183))) (node (node (lf 1297054836638023696) (lf 918834384642424848) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12684992669) (lf 1135007173198659628) (lf 12684992669) (lf 12684992669)) (node (lf 7047274567) (lf 1130531062973005892) (lf 7047274567) (lf 7047274567)) (node (lf 3252619) (lf 936839987327189024) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 10939072528) (lf 1062957271447273504) (lf 1204359)) (node (lf 1026915284114751620) (lf 123159530078224) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 869299194305118384) (lf 7896026214343152943150) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638241481) (lf 1130537660848177232) (lf 15638241481) (lf 15638241481))) (node (node (lf 42333143965709) (lf 954848888547205148) (lf 1071957877524463654) (lf 42333143965709)) (node (lf 130304812884109) (lf 123158188458008) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928820162629) (lf 7896161336625625464904) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781943) (lf 8707655913298387664908) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980840614172431630340) (lf 918834384642531382) (lf 9003056051943247773766) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 1135017067729715228) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098995421161226388) (lf 1130517865612050452) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3424537) (lf 1071965572495360014) (lf 3424537) (lf 3424537))) (node (node (lf 10330428900450345598996) (lf 810734797835190288) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106115288719541) (lf 138553498779678) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709958095056) (lf 1130504672680280102) (lf 123709958095056) (lf 123709958095056)) (node (lf 3293509) (lf 6493992586751244533782) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1155205) (lf 116559171977232) (lf 7305658340891777351716) (lf 1155205)) (node (lf 1035927981061849222) (lf 711652306692849688) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115941660810297348) (lf 900825490670551092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1067481769849749676) (lf 138005220016246) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 918828892453707914) (lf 900809546275553310) (lf 7674728336952530599984) (lf 918828892453707914)) (node (lf 97318524510351) (lf 6346391615862070296604) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886822541) (lf 738675560435449868) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056427) (lf 1108016359613054988) (lf 2056427) (lf 2056427))) (node (node (lf 7822122132367603810436) (lf 16913006755) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973625493) (lf 138549068627998) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951382) (lf 1130504671606538262) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195173) (lf 1044916484389994516) (lf 3195173) (lf 3195173))) (node (node (lf 51129505521685) (lf 117653515862032) (lf 51129505521685) (lf 51129505521685)) (node (lf 417835) (lf 900819985864507432) (lf 417835) (lf 417835)) (node (lf 1990891) (lf 1130511270421233712) (lf 1990891) (lf 1990891)) (node (lf 3539279) (lf 8560117995003019984918) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4765048839) (lf 774708756306296856) (lf 8560118002699601379364) (lf 4765048839)) (node (lf 1400875) (lf 138548665974808) (lf 1400875) (lf 1400875)) (node (lf 963880284776317062) (lf 1135024765921837108) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 860241) (lf 7674512144379207122956) (lf 860241) (lf 860241))) (node (node (lf 783713206178758790) (lf 95668450738216) (lf 7305793459875714990136) (lf 783713206178758790)) (node (lf 8781505959783715618958) (lf 138548934410268) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436448785) (lf 138004682342412) (lf 5436448785) (lf 5436448785)) (node (lf 3285391) (lf 747675606019473422) (lf 3285391) (lf 3285391))) (node (node (lf 84023517546404981246148614) (lf 138552827101251) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424633258023) (lf 864790095105261598) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827037) (lf 101165472088096) (lf 1827037) (lf 1827037)) (node (lf 3457325) (lf 1071947980711706644) (lf 3457325) (lf 3457325))) (node (node (lf 10551816850933027127310) (lf 963865983540641808) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 9224227824150015983770) (lf 963886874261880872) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15906709733) (lf 1044936279022436408) (lf 15906709733) (lf 15906709733)) (node (lf 3178857) (lf 792723697592205344) (lf 3178857) (lf 3178857)))) (node (node (node (lf 109961364422788) (lf 734173611149213724) (lf 1071971071529975844) (lf 109961364422788)) (node (lf 90673421184014633310388236) (lf 864790094702608408) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128106595147973) (lf 918844288031883336) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443662517) (lf 1062926485121400844) (lf 16443662517) (lf 16443662517))) (node (node (lf 82814444134824463330082835) (lf 105564794544174) (lf 1071986466035171384) (lf 82814444134824463330082835)) (node (lf 105564995961004) (lf 1008905283046899740) (lf 105564995961004) (lf 105564995961004)) (node (lf 14430134419) (lf 1130533258372415502) (lf 14430134419) (lf 14430134419)) (node (lf 3457297) (lf 6789149494732342476814) (lf 3457297) (lf 3457297))) (node (node (lf 6715326495144419672198) (lf 138548665843728) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322647) (lf 963875883977457694) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241820749) (lf 792723697592205339) (lf 6241820749) (lf 6241820749)) (node (lf 3178809) (lf 8560172037099036901396) (lf 3178809) (lf 3178809))) (node (node (lf 352291) (lf 138550679355408) (lf 352291) (lf 352291)) (node (lf 4228309039) (lf 123158188621868) (lf 4228309039) (lf 4228309039)) (node (lf 6912794663) (lf 138004682801220) (lf 6912794663) (lf 6912794663)) (node (lf 3187075) (lf 882802288551657504) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90117) (lf 3408255) (lf 130853695258656) (lf 90117)) (node (lf 1351717) (lf 15033958416) (lf 1351717) (lf 1351717)) (node (lf 516127) (lf 7822338316140471222316) (lf 516127) (lf 516127)) (node (lf 16577847527) (lf 1062958374113345606) (lf 16577847527) (lf 16577847527))) (node (node (lf 2885804043) (lf 783715955829489692) (lf 9076861023945032040484) (lf 2885804043)) (node (lf 130304007577771) (lf 1008905282778464280) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035269) (lf 954875284074168396) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547829) (lf 7305649320498383061004) (lf 16443547829) (lf 16443547829))) (node (node (lf 7748434236364146507923) (lf 819754099167117364) (lf 9002902928456405270596) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 1008906382558543900) (lf 12282405043) (lf 12282405043)) (node (lf 6241820741) (lf 85222083526676) (lf 6241820741) (lf 6241820741)) (node (lf 3195157) (lf 8707655914397899292686) (lf 3195157) (lf 3195157))) (node (node (lf 7896026205551422750854) (lf 810733698323546128) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 7896107270340352737310) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16980386013) (lf 891802896575283236) (lf 16980386013) (lf 16980386013)) (node (lf 3359035) (lf 1071986463619252244) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 107214061027344) (lf 130855171833888) (lf 1597579)) (node (lf 30239321546759) (lf 5829873772398985314328) (lf 30239321546759) (lf 30239321546759)) (node (lf 565315) (lf 138551351427118) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 138004683096168) (lf 1941613) (lf 1941613))) (node (node (lf 81000833945388945089052676) (lf 123156242333724) (lf 8560226090190170095654) (lf 81000833945388945089052676)) (node (lf 8707709974640019669132) (lf 1135017067461279768) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947140) (lf 1008922878454431820) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577896633) (lf 7674674273965792755724) (lf 16577896633) (lf 16577896633))) (node (node (lf 99516339626131) (lf 112163072270412) (lf 1071986469256396904) (lf 99516339626131)) (node (lf 93091568025198314593337380) (lf 1008922875233206300) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7986667603) (lf 138004682407956) (lf 7986667603) (lf 7986667603)) (node (lf 3490077) (lf 1071986463216599054) (lf 3490077) (lf 3490077))) (node (node (lf 101165338640532) (lf 954849988058529808) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416639129) (lf 123156845396008) (lf 12416639129) (lf 12416639129)) (node (lf 15101296848) (lf 936839992360697894) (lf 15101296848) (lf 15101296848)) (node (lf 3260743) (lf 8707601875600417259542) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074117765) (lf 15032934416) (lf 6789194542823244169252) (lf 11074117765)) (node (lf 31339370061863) (lf 7379409281792660979736) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670172896167502018) (lf 138551351476276) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407344877742) (lf 6051171644292049518604) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 2080514063) (lf 954852741804097566) (lf 9076680886557006659632) (lf 2080514063)) (node (lf 131404458762415) (lf 7822131141761518780444) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854109071898132620) (lf 1130504670935449612) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1139548161054572732) (lf 7305577264003856629774) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1237015) (lf 138551887462467) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 1008900885134540830) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167513) (lf 1044920335768289302) (lf 5839167513) (lf 5839167513)) (node (lf 3211559) (lf 6789140490831622602772) (lf 3211559) (lf 3211559))) (node (node (lf 85837127663780156267462668) (lf 900814488306286608) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548443) (lf 112163071557672) (lf 1548443) (lf 1548443)) (node (lf 8929278100447367282850) (lf 1044931880975925296) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227993) (lf 8707745990788493377558) (lf 3227993) (lf 3227993)))) (node (node (node (lf 10134610055) (lf 900803493190197272) (lf 8560172045895129923620) (lf 10134610055)) (node (lf 15772000427) (lf 7527046284777389129752) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453701) (lf 7527172402059630149686) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986913395) (lf 6789077436038792790028) (lf 7986913395) (lf 7986913395))) (node (node (lf 44532435656719) (lf 112163272884264) (lf 9076680890955053170744) (lf 44532435656719)) (node (lf 3288719405) (lf 7895981168451274506268) (lf 3288719405) (lf 3288719405)) (node (lf 5436448785) (lf 747682759824424974) (lf 5436448785) (lf 5436448785)) (node (lf 3514795) (lf 1107963581577822222) (lf 3514795) (lf 3514795))) (node (node (lf 87421443301511) (lf 83565568262160) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104730989123407855654) (lf 1135006072747491358) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827027) (lf 114359611818016) (lf 1827027) (lf 1827027)) (node (lf 3457327) (lf 8560081965106489327636) (lf 3457327) (lf 3457327))) (node (node (lf 999903581552459918) (lf 900818886352863248) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559221) (lf 16913268776) (lf 12953559221) (lf 12953559221)) (node (lf 15906676933) (lf 138004682702904) (lf 15906676933) (lf 15906676933)) (node (lf 3285391) (lf 1044925280483049504) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 936849882931986464) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 123158724673552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292335) (lf 1135024765384966188) (lf 12819292335) (lf 12819292335)) (node (lf 16577781927) (lf 1130538759688732742) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 105564056289308) (lf 7305703377987562766374) (lf 13624270987)) (node (lf 97318390243469) (lf 7527091320773662916632) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044949476249747652) (lf 963886881375436884) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9298262528114529304756) (lf 6789149493632830849036) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 29139004497941) (lf 918833290969448500) (lf 9003074065242245660740) (lf 29139004497941)) (node (lf 16308953267) (lf 963875883843239964) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 792714901499109396) (lf 64327135043605) (lf 64327135043605)) (node (lf 3162391) (lf 1071957875913850894) (lf 3162391) (lf 3162391))) (node (node (lf 1677910037) (lf 954848888546885648) (lf 1677910037) (lf 1677910037)) (node (lf 31339772813353) (lf 7896125284738862252062) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832803997) (lf 1044925283906158628) (lf 14832803997) (lf 14832803997)) (node (lf 3522875) (lf 828744798566613014) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 12885450768) (lf 1108013059601661984) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 864776900562878488) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1614019) (lf 1008922876441165870) (lf 1614019) (lf 1614019)) (node (lf 130307900154029) (lf 138004683128940) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112711552835723) (lf 89620801191966) (lf 9076861025044543668262) (lf 112711552835723)) (node (lf 25841409253391) (lf 1135019266484568088) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114897932) (lf 138553499156556) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 135256306679992) (lf 8560172032700990390284) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 117108525703317) (lf 116561118134339) (lf 117108525703317) (lf 117108525703317)) (node (lf 101716973740197) (lf 138553498763292) (lf 101716973740197) (lf 101716973740197)) (node (lf 7986667543) (lf 137998775877654) (lf 7986667543) (lf 7986667543)) (node (lf 3440927) (lf 7231799298206673846292) (lf 3440927) (lf 3440927))) (node (node (lf 1286299) (lf 94560953106448) (lf 1286299) (lf 1286299)) (node (lf 12953526425) (lf 123156979630120) (lf 12953526425) (lf 12953526425)) (node (lf 1990885) (lf 1062940781927301158) (lf 1990885) (lf 1990885)) (node (lf 3391821) (lf 7305703369191469744150) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221798021) (lf 16913031184) (lf 8560081973902582349860) (lf 13221798021)) (node (lf 57727649128485) (lf 1008893188150378520) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670172895966150788) (lf 1135017069340327988) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407344877742) (lf 1071934786035105804) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 96217938911371) (lf 123156242350110) (lf 9002902917461288992816) (lf 96217938911371)) (node (lf 105015105872015) (lf 774704900767809564) (lf 105015105872015) (lf 105015105872015)) (node (lf 183623811153990) (lf 936833944040112140) (lf 183623811153990) (lf 183623811153990)) (node (lf 25636552766) (lf 6493929531958414721038) (lf 25636552766) (lf 25636552766))) (node (node (lf 47832447000599) (lf 123158994116684) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 864786796570329118) (lf 1499191) (lf 1499191)) (node (lf 1549285556453179416) (lf 138004682424342) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3326247) (lf 1071946881200062484) (lf 3326247) (lf 3326247))) (node (node (lf 990895282651873428) (lf 138550008184848) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564827) (lf 918844280247222312) (lf 1564827) (lf 1564827)) (node (lf 7047258181) (lf 1098975076504469552) (lf 7047258181) (lf 7047258181)) (node (lf 3359067) (lf 1071971070590451734) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355901063) (lf 954846689523949592) (lf 8560181053094384680996) (lf 13355901063)) (node (lf 59926403964965) (lf 1135001674298261528) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874311) (lf 7896125297933001785398) (lf 57729796874311) (lf 57729796874311)) (node (lf 2007157) (lf 9076473701182937939980) (lf 2007157) (lf 2007157))) (node (node (lf 44533509398541) (lf 783720904101576748) (lf 9002902921859335503928) (lf 44533509398541)) (node (lf 26941055115281) (lf 864786796436111388) (lf 26941055115281) (lf 26941055115281)) (node (lf 15034097868) (lf 1130511268139532302) (lf 15034097868) (lf 15034097868)) (node (lf 3260685) (lf 7231862345302922264590) (lf 3260685) (lf 3260685))) (node (node (lf 118207768879239) (lf 819738698689216528) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107957927) (lf 7822239229252087496734) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728715) (lf 129752774836256) (lf 1728715) (lf 1728715)) (node (lf 3424565) (lf 7231952420594004721684) (lf 3424565) (lf 3424565))) (node (node (lf 18144022437905) (lf 138550545121296) (lf 18144022437905) (lf 18144022437905)) (node (lf 12685058221) (lf 1008905284120641580) (lf 12685058221) (lf 12685058221)) (node (lf 15369543845) (lf 1130512371275055172) (lf 15369543845) (lf 15369543845)) (node (lf 3277173) (lf 792724797103849504) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1335429) (lf 83567380201488) (lf 1107986671322202144) (lf 1335429)) (node (lf 125906229502117) (lf 123158993141776) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691389105) (lf 1008905284254859310) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047028777) (lf 1130533262801600592) (lf 7047028777) (lf 7047028777))) (node (node (lf 42333143932939) (lf 900805692213452828) (lf 7674674288259443916838) (lf 42333143932939)) (node (lf 103915460010125) (lf 918839887301017624) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 138552827969622) (lf 13758980235) (lf 13758980235)) (node (lf 16577880279) (lf 7305703363693911605260) (lf 16577880279) (lf 16577880279))) (node (node (lf 46732801122309) (lf 123158390014004) (lf 9076734941847163109446) (lf 46732801122309)) (node (lf 31339638579221) (lf 7822320292945868685340) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269653364932) (lf 1130511268542185492) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3293463) (lf 1071964472983715854) (lf 3293463) (lf 3293463))) (node (node (lf 2214797333) (lf 86864103194640) (lf 2214797333) (lf 2214797333)) (node (lf 11511025036863824265240) (lf 1008922875367424030) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101321431) (lf 792724804284579878) (lf 15101321431) (lf 15101321431)) (node (lf 3195205) (lf 130851950297110) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483200005) (lf 112161125400592) (lf 6494001601647080685604) (lf 2483200005)) (node (lf 819750800901554310) (lf 7895909108658213191704) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 46734412161093) (lf 7379517383576880857140) (lf 46734412161093) (lf 46734412161093)) (node (lf 139104127393965) (lf 1130538762238869612) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 774704907278172292) (lf 105564056305694) (lf 8560118009296671146032) (lf 774704907278172292)) (node (lf 11142112670088899674126) (lf 1135024764042788888) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 114912724033677) (lf 698136016963354636) (lf 114912724033677) (lf 114912724033677)) (node (lf 16376463544) (lf 9076689873965052117004) (lf 16376463544) (lf 16376463544))) (node (node (lf 117108525670533) (lf 117660831973462) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702322573461) (lf 918821190502776862) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116066455) (lf 792718756635082774) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244321) (lf 792714901499150356) (lf 3244321) (lf 3244321))) (node (node (lf 1286173) (lf 109955994943504) (lf 1286173) (lf 1286173)) (node (lf 499755) (lf 123157382332456) (lf 499755) (lf 499755)) (node (lf 1990887) (lf 828759098861748272) (lf 1990887) (lf 1990887)) (node (lf 3408207) (lf 9076590800270807924758) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4764852231) (lf 711652308504789016) (lf 9076590807967389319204) (lf 4764852231)) (node (lf 10920940892388331929636) (lf 918817891967893528) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 127008023060679) (lf 7896161325630509187124) (lf 127008023060679) (lf 127008023060679)) (node (lf 893009) (lf 6124985642184786214924) (lf 893009) (lf 893009))) (node (node (lf 95667109314694) (lf 138551552622622) (lf 1071984266475012144) (lf 95667109314694)) (node (lf 8781505959783715651750) (lf 918820090991149084) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 183623408467982) (lf 1062934733606715404) (lf 183623408467982) (lf 183623408467982)) (node (lf 3219847) (lf 1071939184215900174) (lf 3219847) (lf 3219847))) (node (node (lf 84022336846697872777953286) (lf 963886881576763476) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424767508519) (lf 7895990176750040891422) (lf 65424767508519) (lf 65424767508519)) (node (lf 189121637711896) (lf 91269867290656) (lf 189121637711896) (lf 189121637711896)) (node (lf 3375405) (lf 7305658332095684329492) (lf 3375405) (lf 3375405))) (node (node (lf 18144022421519) (lf 900815587817930768) (lf 18144022421519) (lf 18144022421519)) (node (lf 2056371) (lf 954875276826345512) (lf 2056371) (lf 2056371)) (node (lf 7852564549) (lf 1130511270958104632) (lf 7852564549) (lf 7852564549)) (node (lf 3539291) (lf 9076861016248450646038) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10201645188) (lf 123158389784600) (lf 9076689887159191650340) (lf 10201645188)) (node (lf 59926403915789) (lf 7895990173451506008088) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028805) (lf 1135023666544410678) (lf 7047028805) (lf 7047028805)) (node (lf 1675403389523623988) (lf 828739301008474124) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 10035389090458612408334) (lf 918841537910636588) (lf 1071971072872153144) (lf 10035389090458612408334)) (node (lf 106114751783085) (lf 7527082315773431414812) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430150867) (lf 1044920335231418382) (lf 14430150867) (lf 14430150867)) (node (lf 3375377) (lf 1071946880797409294) (lf 3375377) (lf 3375377))) (node (node (lf 100615985488007) (lf 954846689523597328) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802102669463) (lf 900825489194156062) (lf 135802102669463) (lf 135802102669463)) (node (lf 1663131) (lf 135250333057056) (lf 1663131) (lf 1663131)) (node (lf 3424567) (lf 9076626827968315326484) (lf 3424567) (lf 3424567))) (node (node (lf 1297054836503805968) (lf 954863182198259728) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 16980091053) (lf 900825490133680172) (lf 16980091053) (lf 16980091053)) (node (lf 7047274535) (lf 1062957274601717828) (lf 7047274535) (lf 7047274535)) (node (lf 3309943) (lf 1044926379994693664) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 1335431) (lf 94568939094032) (lf 130855037599776) (lf 1335431)) (node (lf 1026919682161262724) (lf 138552692867088) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115624304824) (lf 1008906383766503470) (lf 106115624304824) (lf 106115624304824)) (node (lf 128108541542600) (lf 1130538760359821392) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 42334217707533) (lf 954870333855924252) (lf 7305793449980110340134) (lf 42334217707533)) (node (lf 6936768500368374268044) (lf 138551351246872) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 1135023667752370248) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577650871) (lf 1071953477733056524) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980840616371656237060) (lf 954863182198366262) (lf 9003074066341757288518) (lf 83418980840616371656237060)) (node (lf 64325255864357) (lf 7822338307344378200092) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 1044920335634071572) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3375389) (lf 9076689875064563744782) (lf 3375389) (lf 3375389))) (node (node (lf 10268893333) (lf 819741997224149008) (lf 10268893333) (lf 10268893333)) (node (lf 101717107974297) (lf 783720896249823272) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709958095056) (lf 882796796832153638) (lf 123709958095056) (lf 123709958095056)) (node (lf 3342661) (lf 6789140491931134230550) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1220741) (lf 116553870237712) (lf 7674593222366639472676) (lf 1220741)) (node (lf 8486322024707295297670) (lf 6420178589958019465240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115943859833552900) (lf 918839889180065844) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1135037413930401964) (lf 1130538762775740532) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7527046286980775231620) (lf 900806791725080606) (lf 8560172052492199690288) (lf 7527046286980775231620)) (node (lf 131403519221931) (lf 6420178592157042720796) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306960629901) (lf 747682759690207244) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104664527069) (lf 5534689832924518449166) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 7822230220957885309074) (lf 16913006659) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702591025317) (lf 864785697058684958) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108003719927611542) (lf 1130511268676403222) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260709) (lf 130851816079380) (lf 3260709) (lf 3260709))) (node (node (lf 85835946946058649289785356) (lf 15032713232) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11584834534455200006170) (lf 918834384642424872) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1925315) (lf 891809493645049904) (lf 1925315) (lf 1925315)) (node (lf 3391829) (lf 8707691947592964833302) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1171591) (lf 810737553325326360) (lf 8707691955289546227748) (lf 1171591)) (node (lf 3154485291) (lf 6420241640352802766872) (lf 3154485291) (lf 3154485291)) (node (lf 1035937878814244998) (lf 138553498959924) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 860209) (lf 8707529812508821061644) (lf 860209) (lf 860209))) (node (node (lf 18143082831885) (lf 12886237224) (lf 7674728341350577111096) (lf 18143082831885)) (node (lf 8781505959233624260750) (lf 864785696924467228) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 663625) (lf 1130537656284774412) (lf 663625) (lf 663625)) (node (lf 3293443) (lf 792711602964267022) (lf 3293443) (lf 3293443))) (node (node (lf 84023517546408279848181766) (lf 16913268899) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 65424633258007) (lf 7379508364282998194206) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810643) (lf 138001057775648) (lf 1810643) (lf 1810643)) (node (lf 3506477) (lf 9076545763175022510100) (lf 3506477) (lf 3506477))) (node (node (lf 10551816850382935736334) (lf 123156979630096) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548349) (lf 123159530078248) (lf 1548349) (lf 1548349)) (node (lf 16443580645) (lf 1130531062167699512) (lf 16443580645) (lf 16443580645)) (node (lf 3211625) (lf 828752495148040224) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13423018118) (lf 711654507528044572) (lf 9002947946860493013028) (lf 13423018118)) (node (lf 90673421238059478307651596) (lf 7379508360984463310872) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13490512069) (lf 954873085050912840) (lf 13490512069) (lf 13490512069)) (node (lf 16980549861) (lf 130851279208460) (lf 16980549861) (lf 16980549861))) (node (node (lf 10134659219) (lf 918829992434565166) (lf 9076861034940148318264) (lf 10134659219)) (node (lf 12886352046) (lf 1135006072613273628) (lf 12886352046) (lf 12886352046)) (node (lf 8929188018558074372242) (lf 130851413385230) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3490065) (lf 7674593210272011567118) (lf 3490065) (lf 3490065))) (node (node (lf 7895918115861830975622) (lf 711654505045000208) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968320663) (lf 123158188507166) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820701) (lf 792723704772952100) (lf 6241820701) (lf 6241820701)) (node (lf 3211577) (lf 8560181044298291658772) (lf 3211577) (lf 3211577))) (node (node (lf 1351843) (lf 109964048269328) (lf 1351843) (lf 1351843)) (node (lf 4228309023) (lf 138551351410732) (lf 4228309023) (lf 4228309023)) (node (lf 16040927463) (lf 1130537660042870852) (lf 16040927463) (lf 16040927463)) (node (lf 3219847) (lf 891809487940616224) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 1107982273275625504) (lf 155653)) (node (lf 29140078370853) (lf 16913006608) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575607) (lf 1008918478260371500) (lf 12953575607) (lf 12953575607)) (node (lf 16040911047) (lf 1130533262130511942) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033287691) (lf 878297595318222876) (lf 1108016361223667748) (lf 5033287691)) (node (lf 130303739125925) (lf 1135006072344838168) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027399365) (lf 963882483328925772) (lf 14027399365) (lf 14027399365)) (node (lf 16443416757) (lf 7674584201973245181964) (lf 16443416757) (lf 16443416757))) (node (node (lf 1220629) (lf 105565197197364) (lf 9076689904751377694788) (lf 1220629)) (node (lf 12148170899) (lf 900825489059938332) (lf 12148170899) (lf 12148170899)) (node (lf 7852433477) (lf 738675560972320788) (lf 7852433477) (lf 7852433477)) (node (lf 3277077) (lf 1071953477867274254) (lf 3277077) (lf 3277077))) (node (node (lf 1253401) (lf 819740897712504848) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 1008916278297559070) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101304989) (lf 1130512369127571492) (lf 15101304989) (lf 15101304989)) (node (lf 3391803) (lf 9076861015148939018260) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 98966985670672) (lf 1107994367903711264) (lf 1335443)) (node (lf 88859811120685952419553314) (lf 702645107438092312) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 581699) (lf 7896107279136445759534) (lf 581699) (lf 581699)) (node (lf 7315497005) (lf 1130537662458789992) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000834017446539126980612) (lf 138549405122588) (lf 8707908129171172032550) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 7822338305145354944536) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344237589254090412032012) (lf 1135023668020805708) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577798329) (lf 8707691942095406694412) (lf 16577798329) (lf 16577798329))) (node (node (lf 117110136283283) (lf 112163071557699) (lf 9076861061328427384936) (lf 117110136283283)) (node (lf 93091568025198314593337364) (lf 1135023664799580188) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839151127) (lf 1130537656821645332) (lf 5839151127) (lf 5839151127)) (node (lf 3522845) (lf 9076861011850404134926) (lf 3522845) (lf 3522845))) (node (node (lf 237595) (lf 963857187447488528) (lf 237595) (lf 237595)) (node (lf 106115288703129) (lf 138550008184872) (lf 106115288703129) (lf 106115288703129)) (node (lf 942181) (lf 1130517866820010022) (lf 942181) (lf 942181)) (node (lf 3293511) (lf 1071946881334280214) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 15033982992) (lf 7231916400593078714404) (lf 13221601413)) (node (lf 57727649128487) (lf 7526983234382605828120) (lf 57727649128487) (lf 57727649128487)) (node (lf 7822338331541218279556) (lf 7822320306140008218676) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407344877742) (lf 6493893502061884063756) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3154255887) (lf 954849988058832926) (lf 7674737344151785357360) (lf 3154255887)) (node (lf 131403519221903) (lf 7895918118056491204636) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854107422429315212) (lf 1130511268005314572) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1139548160517701820) (lf 1071938084704256014) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 17044108140563) (lf 954875282128011340) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002857885867424759956) (lf 1135001674700914718) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839069209) (lf 1130531059885998102) (lf 5839069209) (lf 5839069209)) (node (lf 3227943) (lf 7305649324896429572116) (lf 3227943) (lf 3227943))) (node (node (lf 103914386137229) (lf 918828887084204048) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056381) (lf 117660629778472) (lf 2056381) (lf 2056381)) (node (lf 1876069) (lf 1130531061630828592) (lf 1876069) (lf 1876069)) (node (lf 3277145) (lf 7674737329858134196246) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11208351879) (lf 918817891968114712) (lf 8707745998485074772004) (lf 11208351879)) (node (lf 11745452171) (lf 7822194189957278826520) (lf 11745452171) (lf 11745452171)) (node (lf 4899528773) (lf 7896107283534492270646) (lf 4899528773) (lf 4899528773)) (node (lf 16577896691) (lf 7305586270103599759372) (lf 16577896691) (lf 16577896691))) (node (node (lf 44533509398543) (lf 116561319460904) (lf 7674737348549831868472) (lf 44533509398543)) (node (lf 26941189333009) (lf 1008900885000323100) (lf 26941189333009) (lf 26941189333009)) (node (lf 5436416017) (lf 792718756098211854) (lf 5436416017) (lf 5436416017)) (node (lf 3547567) (lf 6125057700878335901710) (lf 3547567) (lf 3547567))) (node (node (lf 100615985504407) (lf 774702701744422928) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407855638) (lf 864791194616905758) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827019) (lf 138002668584992) (lf 1827019) (lf 1827019)) (node (lf 3506479) (lf 1071953478269927444) (lf 3506479) (lf 3506479))) (node (node (lf 8191210140077751713934) (lf 954862082686615568) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559213) (lf 864786797509853228) (lf 12953559213) (lf 12953559213)) (node (lf 15906676901) (lf 1130537659237564472) (lf 15906676901) (lf 15906676901)) (node (lf 3457393) (lf 1062939679260966944) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1106053) (lf 109962102112323) (lf 1044936275599491104) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 138551887462416) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292319) (lf 138553498894380) (lf 12819292319) (lf 12819292319)) (node (lf 15503777959) (lf 1044949473161969744) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 105563585798172) (lf 8560081975002093977638) (lf 7453250302387237781643)) (node (lf 130304007577765) (lf 1008906382290108440) (lf 130304007577765) (lf 130304007577765)) (node (lf 630859) (lf 123159530963028) (lf 630859) (lf 630859)) (node (lf 2023543) (lf 8707610877302113878028) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 954862087988478004) (lf 9076861041537218084932) (lf 46731190542357)) (node (lf 8929043885775664726162) (lf 123158188490780) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726246480931749908) (lf 792718756500865044) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3211543) (lf 7305793436785970806798) (lf 3211543) (lf 3211543))) (node (node (lf 2214797335) (lf 963856087935844368) (lf 2214797335) (lf 2214797335)) (node (lf 31339772813337) (lf 1008918477320847390) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980353229) (lf 1062939682415673380) (lf 16980353229) (lf 16980353229)) (node (lf 3350935) (lf 891795194289324054) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 13087801360) (lf 1108015258624950304) (lf 1409392645)) (node (lf 100617059360903) (lf 7379400274593406222360) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630403) (lf 1135024765519183918) (lf 1630403) (lf 1630403)) (node (lf 139104127590605) (lf 1099008061853302892) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95118293049477) (lf 107212987236382) (lf 7231952435987167510576) (lf 95118293049477)) (node (lf 91276186993368266130636814) (lf 7896161310237346398232) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912724082885) (lf 1135024768069320788) (lf 114912724082885) (lf 114912724082885)) (node (lf 16510779576) (lf 8707745985290935238668) (lf 16510779576) (lf 16510779576))) (node (node (lf 99516071190661) (lf 116561320345684) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973740181) (lf 783713199668396062) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426781003799) (lf 738675561106538518) (lf 65426781003799) (lf 65426781003799)) (node (lf 3473695) (lf 1071939184618553364) (lf 3473695) (lf 3473695))) (node (node (lf 1302683) (lf 95660598951952) (lf 1302683) (lf 1302683)) (node (lf 864792845495992472) (lf 105565196288040) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1876163) (lf 130853025046566) (lf 1876163) (lf 1876163)) (node (lf 3457357) (lf 7674638250666331865110) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1105927) (lf 734172511369134104) (lf 8707655926492527198244) (lf 1105927)) (node (lf 57728185999397) (lf 1134993977716752408) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 7822338320538517733428) (lf 1630279) (lf 1630279)) (node (lf 893033) (lf 5534689831825006821388) (lf 893033) (lf 893033))) (node (node (lf 96217938911367) (lf 123158389833758) (lf 9076689893756261417008) (lf 96217938911367)) (node (lf 131404458746023) (lf 819740897712603164) (lf 131404458746023) (lf 131404458746023)) (node (lf 1504246260973486094) (lf 1130517865075179532) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 3162371) (lf 6789077437138304417806) (lf 3162371) (lf 3162371))) (node (node (lf 30238650327059) (lf 138552155930691) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772796967) (lf 7379481342685233922078) (lf 31339772796967) (lf 31339772796967)) (node (lf 189121772027928) (lf 1130537656955863062) (lf 189121772027928) (lf 189121772027928)) (node (lf 3375401) (lf 9076536755975767752724) (lf 3375401) (lf 3375401))) (node (node (lf 990895282651873420) (lf 810743593928343568) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056383) (lf 954873077803057192) (lf 2056383) (lf 2056383)) (node (lf 7047258149) (lf 1130537658700693552) (lf 7047258149) (lf 7047258149)) (node (lf 3391835) (lf 9076734915458884042774) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13356032135) (lf 954870333587488792) (lf 8707755005684329529380) (lf 13356032135)) (node (lf 26941055082509) (lf 864786796167675928) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047028807) (lf 1008918478931460150) (lf 7047028807) (lf 7047028807)) (node (lf 1675403390463279188) (lf 738667307118886924) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 44533509529617) (lf 105564660326444) (lf 9076689898154307928120) (lf 44533509529617)) (node (lf 3288703017) (lf 7379481341585722294300) (lf 3288703017) (lf 3288703017)) (node (lf 15034097864) (lf 1130512367651176462) (lf 15034097864) (lf 15034097864)) (node (lf 3293453) (lf 7305649321597894688782) (lf 3293453) (lf 3293453))) (node (node (lf 118209782161559) (lf 105563317010448) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091735) (lf 7896026205547059920926) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056403) (lf 15973179424) (lf 2056403) (lf 2056403)) (node (lf 3473717) (lf 7305739396888977145876) (lf 3473717) (lf 3473717))) (node (node (lf 18143888220177) (lf 105565330522128) (lf 18143888220177) (lf 18143888220177)) (node (lf 12685058205) (lf 7379517379178834346028) (lf 12685058205) (lf 12685058205)) (node (lf 1892455) (lf 1130517868833275972) (lf 1892455) (lf 1892455)) (node (lf 3309941) (lf 828753594659684384) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1597573) (lf 86863767650320) (lf 891820483057057824) (lf 1597573)) (node (lf 810742502000967812) (lf 138552155930640) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 106115557171377) (lf 1135006073821233198) (lf 106115557171377) (lf 106115557171377)) (node (lf 13282128667113555558440) (lf 130855843618896) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 42334217674763) (lf 918841536836894748) (lf 8560118003799113007142) (lf 42334217674763)) (node (lf 130304812884133) (lf 954868684320047128) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 16913268928) (lf 1679437) (lf 1679437)) (node (lf 16577880247) (lf 7674638245168773726220) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980732527781374738436) (lf 105565330628662) (lf 8707908146763358076998) (lf 83418980732527781374738436)) (node (lf 29140480991253) (lf 7896107269240841109532) (lf 29140480991253) (lf 29140480991253)) (node (lf 990909030104334484) (lf 891797948303196180) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3326231) (lf 7674737325460087685134) (lf 3326231) (lf 3326231))) (node (node (lf 3825410069) (lf 774706000279355408) (lf 3825410069) (lf 3825410069)) (node (lf 1405154423445192728) (lf 1135023664933797918) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 15101321375) (lf 1130500274633703462) (lf 15101321375) (lf 15101321375)) (node (lf 3227973) (lf 1107967979624333334) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630683653) (lf 112155286855696) (lf 6789149506826970382372) (lf 4630683653)) (node (lf 1035927981531652258) (lf 1008892088638734360) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926090784102505085681668) (lf 1008906384169156660) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1135037413930598604) (lf 138005085798516) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 918820095354028164) (lf 105563720015902) (lf 8707691961886615994416) (lf 918820095354028164)) (node (lf 11142112670088899641358) (lf 138553498730520) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 130306155323533) (lf 85221546655756) (lf 130306155323533) (lf 130306155323533)) (node (lf 2072827) (lf 8707908114877520871436) (lf 2072827) (lf 2072827))) (node (node (lf 117110136348821) (lf 15033958563) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916265447589) (lf 954849988058611742) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553951430) (lf 1130500273559961622) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3277089) (lf 828743699054985236) (lf 3277089) (lf 3277089))) (node (node (lf 18143888187405) (lf 112155286634512) (lf 18143888187405) (lf 18143888187405)) (node (lf 516147) (lf 138550545121320) (lf 516147) (lf 516147)) (node (lf 1892547) (lf 1130504673351368752) (lf 1892547) (lf 1892547)) (node (lf 3457359) (lf 7305739397988488773654) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2617434119) (lf 89620398538776) (lf 7305739405685070168100) (lf 2617434119)) (node (lf 10920940896786848227366) (lf 963853888912687128) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 127008023044231) (lf 1008922876843819060) (lf 127008023044231) (lf 127008023044231)) (node (lf 892977) (lf 6493920523659648335884) (lf 892977) (lf 892977))) (node (node (lf 95668115988618) (lf 94568939094056) (lf 1071986465498300464) (lf 95668115988618)) (node (lf 8781442908838841073806) (lf 963856087935942684) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 130851279167500) (lf 1712209) (lf 1712209)) (node (lf 3227907) (lf 9076473702282449567758) (lf 3227907) (lf 3227907))) (node (node (lf 84023517438318590189256710) (lf 138552692867139) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 65424767508503) (lf 1008901984646184990) (lf 65424767508503) (lf 65424767508503)) (node (lf 761931) (lf 137999849668640) (lf 761931) (lf 761931)) (node (lf 3391789) (lf 8560036929110215540756) (lf 3391789) (lf 3391789))) (node (node (lf 10551681742394114621454) (lf 918829986595848208) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 1400987) (lf 123158993141800) (lf 1400987) (lf 1400987)) (node (lf 7852564517) (lf 1130512370469748792) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 1108016360284143638) (lf 3318163) (lf 3318163)))) (node (node (node (lf 109961364422788) (lf 138549405089816) (lf 8560226089090658467876) (lf 109961364422788)) (node (lf 90671650296583557193433100) (lf 1008901984243531800) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047094345) (lf 1135024766056054838) (lf 7047094345) (lf 7047094345)) (node (lf 16980549875) (lf 936825693675978764) (lf 16980549875) (lf 16980549875))) (node (node (lf 10035389090458612408332) (lf 954857689941966892) (lf 8707908139066776682552) (lf 10035389090458612408332)) (node (lf 105564995961004) (lf 7822230220953321111580) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295916691) (lf 1130531059349127182) (lf 14295916691) (lf 14295916691)) (node (lf 3408145) (lf 9002749776382260445198) (lf 3408145) (lf 3408145))) (node (node (lf 118209782210711) (lf 963853888912556048) (lf 118209782210711) (lf 118209782210711)) (node (lf 100617327796375) (lf 918839887703670814) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956932425629850) (lf 138005219033120) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473719) (lf 7305793440084505690132) (lf 3473719) (lf 3473719))) (node (node (lf 303139) (lf 963870381587218448) (lf 303139) (lf 303139)) (node (lf 16980091037) (lf 918839888643194924) (lf 16980091037) (lf 16980091037)) (node (lf 7986798663) (lf 1130533261996294212) (lf 7986798663) (lf 7986798663)) (node (lf 3342711) (lf 1107976775717404704) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 1597575) (lf 94562496643088) (lf 1098986069003108384) (lf 1597575)) (node (lf 8412526040113556504708) (lf 123159664312336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115624304816) (lf 1135007173332877358) (lf 106115624304816) (lf 106115624304816)) (node (lf 16040960235) (lf 1062977065811017832) (lf 16040960235) (lf 16040960235))) (node (node (lf 42333143932933) (lf 963859940924637212) (lf 8560172046994641551398) (lf 42333143932933)) (node (lf 8707709976289488486564) (lf 7822320290746845429784) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162573) (lf 1008923977697640520) (lf 59928820162573) (lf 59928820162573)) (node (lf 135805995245751) (lf 9002803818478277361676) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 86321931657363) (lf 138550680248374) (lf 9076861042636729712710) (lf 86321931657363)) (node (lf 64325255864341) (lf 1008918477186629660) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653250196) (lf 1130531059751780372) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3391773) (lf 8560226076996030562318) (lf 3391773) (lf 3391773))) (node (node (lf 101715094462613) (lf 105563719712784) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639157) (lf 105564659351592) (lf 12416639157) (lf 12416639157)) (node (lf 15101313244) (lf 1130511269750145062) (lf 15101313244) (lf 15101313244)) (node (lf 3162439) (lf 7305649325995941199894) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1351813) (lf 117653515821072) (lf 8560036937906308562980) (lf 1351813)) (node (lf 26940786663461) (lf 6641539518842936737816) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747322053) (lf 954868686199095348) (lf 117111747322053) (lf 117111747322053)) (node (lf 9298226494919463764140) (lf 5460875833932270125068) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918828892453707908) (lf 900827138461597726) (lf 8707746005082144538672) (lf 918828892453707908)) (node (lf 105015240155303) (lf 864778000342958108) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132676) (lf 1130494775330652172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104664527037) (lf 6051198666989325418510) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7822230218758660702340) (lf 16913031360) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702591025301) (lf 7379472335485979164702) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108007568553853078) (lf 891797948437413910) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3309861) (lf 1098959680723746836) (lf 3309861) (lf 3309861))) (node (node (lf 85837127537679366701088780) (lf 16911761424) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564861) (lf 963870381587218472) (lf 1564861) (lf 1564861)) (node (lf 1925283) (lf 1130512369932877872) (lf 1925283) (lf 1925283)) (node (lf 3408215) (lf 1071957876450721814) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1237127) (lf 105563317362712) (lf 1071957877390245924) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 6641602569237720039448) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486466154191170060422) (lf 900825490804768822) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047094321) (lf 1071938084570038284) (lf 7047094321) (lf 7047094321))) (node (node (lf 26939175854093) (lf 13087801384) (lf 8560172056890246201400) (lf 26939175854093)) (node (lf 1450033) (lf 7379472334386467536924) (lf 1450033) (lf 1450033)) (node (lf 5436416017) (lf 698139315632504846) (lf 5436416017) (lf 5436416017)) (node (lf 3318163) (lf 828740400520101902) (lf 3318163) (lf 3318163))) (node (node (lf 87421443301523) (lf 16913268931) (lf 87421443301523) (lf 87421443301523)) (node (lf 34638307581975) (lf 7822230222052832739358) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810635) (lf 107762541953056) (lf 1810635) (lf 1810635)) (node (lf 3359023) (lf 6789194534027151147028) (lf 3359023) (lf 3359023))) (node (node (lf 855771350710796430) (lf 138550142418960) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094074925) (lf 138552692867112) (lf 4094074925) (lf 4094074925)) (node (lf 15638241477) (lf 1062950677531951160) (lf 15638241477) (lf 15638241477)) (node (lf 3260777) (lf 882795691481792544) (lf 3260777) (lf 3260777)))) (node (node (node (lf 13423018116) (lf 89620666974236) (lf 9076734923155465437220) (lf 13423018116)) (node (lf 90673421238059478307602444) (lf 7527082313574408159256) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107132035271) (lf 963880284305670216) (lf 128107132035271) (lf 128107132035271)) (node (lf 16980549845) (lf 1107962482066194444) (lf 16980549845) (lf 16980549845))) (node (node (lf 12013707411) (lf 918841538044854318) (lf 7674737355146901635140) (lf 12013707411)) (node (lf 12886352044) (lf 864791194482688028) (lf 12886352044) (lf 12886352044)) (node (lf 1744981) (lf 130852286742542) (lf 1744981) (lf 1744981)) (node (lf 3522833) (lf 1071947980309053454) (lf 3522833) (lf 3522833))) (node (node (lf 7896026205551489900690) (lf 85764591550480) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 7010591510958326464662) (lf 138551351296030) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241755165) (lf 1130500274499485732) (lf 6241755165) (lf 6241755165)) (node (lf 3277113) (lf 1071965572898013204) (lf 3277113) (lf 3277113))) (node (node (lf 1368227) (lf 112163071557648) (lf 1368227) (lf 1368227)) (node (lf 516151) (lf 7527172396562072010796) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 1130517868967493702) (lf 16577798375) (lf 16577798375)) (node (lf 3416479) (lf 936845484885409824) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155655) (lf 3473791) (lf 882806686598234144) (lf 155655)) (node (lf 29139809902597) (lf 918844280247222288) (lf 29139809902597) (lf 29139809902597)) (node (lf 12953575599) (lf 1135019267826745388) (lf 12953575599) (lf 12953575599)) (node (lf 16040911015) (lf 130855172530246) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 810737553593761820) (lf 6789194543922755797030) (lf 9597722763)) (node (lf 130303739125901) (lf 864791194214252568) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638012101) (lf 123158994092108) (lf 15638012101) (lf 15638012101)) (node (lf 139104664461493) (lf 8707601870102859120652) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15944596496403) (lf 900818892459933748) (lf 8560226106682844512324) (lf 15944596496403)) (node (lf 16308936883) (lf 918839887569453084) (lf 16308936883) (lf 16308936883)) (node (lf 5704818709) (lf 747682760227078164) (lf 5704818709) (lf 5704818709)) (node (lf 3293461) (lf 7305739393590442262542) (lf 3293461) (lf 3293461))) (node (node (lf 18143619768341) (lf 105563585478672) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653868811560468630) (lf 1135017067863932958) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804045) (lf 936838887815544859) (lf 14832804045) (lf 14832804045)) (node (lf 3473723) (lf 738672804677025814) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 12885188624) (lf 1107999865461932064) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 6346382606463792283672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 614467) (lf 1135017068937674798) (lf 614467) (lf 614467)) (node (lf 139104127639757) (lf 1130538761970434152) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 95118293049483) (lf 138548934631452) (lf 1071984265803923494) (lf 95118293049483)) (node (lf 1433647) (lf 7896125281440327368728) (lf 1433647) (lf 1433647)) (node (lf 100344827885064449117683724) (lf 1008923977966075980) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16443580601) (lf 1071957875779633164) (lf 16443580601) (lf 16443580601))) (node (node (lf 86321931657349) (lf 112163273834572) (lf 1108016366055506028) (lf 86321931657349)) (node (lf 93091568025196665124454420) (lf 1008923974744850460) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7986667591) (lf 1130538756333289492) (lf 7986667591) (lf 7986667591)) (node (lf 3359007) (lf 675621310113693716) (lf 3359007) (lf 3359007))) (node (node (lf 253979) (lf 123155905757200) (lf 253979) (lf 253979)) (node (lf 12953526453) (lf 819750793317302312) (lf 12953526453) (lf 12953526453)) (node (lf 1892581) (lf 1044926383417786406) (lf 1892581) (lf 1892581)) (node (lf 3342663) (lf 6789149499130388987926) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 16912769040) (lf 7305703376888051138596) (lf 11074183301)) (node (lf 57728185999399) (lf 7822131139562495524888) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412634141899923931268) (lf 7896107282434980642868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040935598) (lf 7305550241306580729868) (lf 16040935598) (lf 16040935598))) (node (node (lf 3154370575) (lf 963859941058854942) (lf 8560181059691454447664) (lf 3154370575)) (node (lf 96218744414351) (lf 1008893188418813980) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898083468) (lf 891797947766325260) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9335178535360133824700) (lf 675618011578810382) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 30238650343447) (lf 954875276826345539) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002839869819446395028) (lf 6641611579735509680158) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704851481) (lf 1062934734277804054) (lf 5704851481) (lf 5704851481)) (node (lf 3260711) (lf 7674584206371291693076) (lf 3260711) (lf 3260711))) (node (node (lf 846763051944411276) (lf 963864884028997648) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564851) (lf 15033958440) (lf 1564851) (lf 1564851)) (node (lf 7315726437) (lf 1062946279485440048) (lf 7315726437) (lf 7315726437)) (node (lf 3293529) (lf 8560181045397803286550) (lf 3293529) (lf 3293529)))) (node (node (node (lf 13355835527) (lf 918841536568459288) (lf 1071964474460110884) (lf 13355835527)) (node (lf 15772016811) (lf 7895981166252251250712) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 1008916279908171830) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443662515) (lf 8707538819708075819020) (lf 16443662515) (lf 16443662515))) (node (node (lf 26940249612301) (lf 117660831105064) (lf 8560181064089500958776) (lf 26940249612301)) (node (lf 3288719401) (lf 1135001674566696988) (lf 3288719401) (lf 3288719401)) (node (lf 123709085556937) (lf 828747553117241358) (lf 123709085556937) (lf 123709085556937)) (node (lf 3178765) (lf 6493992582353198022670) (lf 3178765) (lf 3178765))) (node (node (lf 118208171548823) (lf 783709901133381648) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104703966975552176150) (lf 7379517371482252951582) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056415) (lf 127553751547936) (lf 2056415) (lf 2056415)) (node (lf 3522863) (lf 9002803822876323872788) (lf 3522863) (lf 3522863))) (node (node (lf 18144022470681) (lf 963869282075574288) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953559197) (lf 7379481350381815316524) (lf 12953559197) (lf 12953559197)) (node (lf 16443547845) (lf 1130538758749208632) (lf 16443547845) (lf 16443547845)) (node (lf 3482023) (lf 130852889853984) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 83565232717840) (lf 130854232195104) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 954875276826345488) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819226783) (lf 7527082325669036064814) (lf 12819226783) (lf 12819226783)) (node (lf 9076870068535266164902) (lf 1130531063778312272) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 107215269888028) (lf 1071953479477887014) (lf 1155085)) (node (lf 103915728511117) (lf 1135007171856482328) (lf 103915728511117) (lf 103915728511117)) (node (lf 7181279307) (lf 138552693751892) (lf 7181279307) (lf 7181279307)) (node (lf 7986667575) (lf 6789194529629104635916) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801155093) (lf 963869287243235380) (lf 1108016363371151428) (lf 46732801155093)) (node (lf 1482805) (lf 138551351279644) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 1130500273425743892) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227927) (lf 7674728318260832927758) (lf 3227927) (lf 3227927))) (node (node (lf 3825410071) (lf 123155771523088) (lf 3825410071) (lf 3825410071)) (node (lf 31339772715033) (lf 1135019266887221278) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832738461) (lf 130852890828836) (lf 14832738461) (lf 14832738461)) (node (lf 3547567) (lf 1044917583901622294) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 109964249595920) (lf 135255903092768) (lf 2483134469)) (node (lf 127005875364007) (lf 7526974227183351070744) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728707) (lf 138553498910766) (lf 1728707) (lf 1728707)) (node (lf 139104127590573) (lf 1130537662727225452) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112710479093893) (lf 810737553727979550) (lf 7305739412282139934768) (lf 112710479093893)) (node (lf 11142112670088899674150) (lf 1008922874964770840) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 130305886871693) (lf 138553499222100) (lf 130305886871693) (lf 130305886871693)) (node (lf 135256306679992) (lf 8560181039900245147660) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 117108257235077) (lf 117660630409302) (lf 117108257235077) (lf 117108257235077)) (node (lf 99517816152213) (lf 819741997224230942) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 747682760361295894) (lf 65426780905495) (lf 65426780905495)) (node (lf 3490079) (lf 738671705165398036) (lf 3490079) (lf 3490079))) (node (node (lf 1269907) (lf 100059182333968) (lf 1269907) (lf 1269907)) (node (lf 516157) (lf 918833285130780712) (lf 516157) (lf 516157)) (node (lf 1876131) (lf 138004682555430) (lf 1876131) (lf 1876131)) (node (lf 3539277) (lf 1071953478404145174) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1543626759) (lf 702645109250031640) (lf 1071953479343669284) (lf 1543626759)) (node (lf 57728186064937) (lf 105563317141528) (lf 57728186064937) (lf 57728186064937)) (node (lf 5839069255) (lf 7896125296833490157620) (lf 5839069255) (lf 5839069255)) (node (lf 7315726417) (lf 666609712812425228) (lf 7315726417) (lf 7315726417))) (node (node (lf 783713206178758790) (lf 138549405138974) (lf 8560226095687728234544) (lf 783713206178758790)) (node (lf 131403384938639) (lf 105563585576988) (lf 131403384938639) (lf 131403384938639)) (node (lf 183623811153934) (lf 1044920335097200652) (lf 183623811153934) (lf 183623811153934)) (node (lf 3187075) (lf 7305586271203111387150) (lf 3187075) (lf 3187075))) (node (node (lf 30238650327047) (lf 138552156905548) (lf 30238650327047) (lf 30238650327047)) (node (lf 34638441930791) (lf 7527055295275178770462) (lf 34638441930791) (lf 34638441930791)) (node (lf 1549285556453179416) (lf 1107970730551590934) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3424553) (lf 6494001592850987663380) (lf 3424553) (lf 3424553))) (node (node (lf 8117414155484147122316) (lf 819750793317302288) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466539) (lf 963880277192015912) (lf 1466539) (lf 1466539)) (node (lf 7315693637) (lf 1107982275759226928) (lf 7315693637) (lf 7315693637)) (node (lf 3473755) (lf 1071984264730181654) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13490135175) (lf 963853888912908312) (lf 1071965573971755044) (lf 13490135175)) (node (lf 59926672416805) (lf 7379481339386699038744) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436416069) (lf 1135019268497834038) (lf 5436416069) (lf 5436416069)) (node (lf 1675403390463148084) (lf 747674506507845644) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 10035389081661512728588) (lf 900814494413422636) (lf 8560226100085774745656) (lf 10035389081661512728588)) (node (lf 3288702993) (lf 1008901984511967260) (lf 3288702993) (lf 3288702993)) (node (lf 123159329734856) (lf 936833944174329870) (lf 123159329734856) (lf 123159329734856)) (node (lf 3162383) (lf 7674584203072756809742) (lf 3162383) (lf 3162383))) (node (node (lf 100615985488019) (lf 900803493189845008) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107859607) (lf 1008906382692761630) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728667) (lf 16846274592) (lf 1728667) (lf 1728667)) (node (lf 3359031) (lf 8560117993903508357140) (lf 3359031) (lf 3359031))) (node (node (lf 10625473221738958618640) (lf 900819985864507408) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 16980091061) (lf 1008906383632285740) (lf 16980091061) (lf 16980091061)) (node (lf 7986815079) (lf 1044942876092203076) (lf 7986815079) (lf 7986815079)) (node (lf 3162487) (lf 882796790993436704) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 1138823) (lf 86865915133968) (lf 1044942872669356064) (lf 1138823)) (node (lf 1026919682631049378) (lf 963886874261880848) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 869299194305118384) (lf 7379517380278345973806) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638257865) (lf 138004682899536) (lf 15638257865) (lf 15638257865))) (node (node (lf 24740957921293) (lf 954852741669879836) (lf 8707691956389057855526) (lf 24740957921293)) (node (lf 130303739076749) (lf 963875883574804504) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 1135019269705793608) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781975) (lf 8560081960708442816524) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980840616371656237074) (lf 900819985864613942) (lf 1071984267951407174) (lf 83418980840616371656237074)) (node (lf 33538930286629) (lf 1008916278163341340) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098999269653364884) (lf 936833944576983060) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3375385) (lf 8560181040999756775438) (lf 3375385) (lf 3375385))) (node (node (lf 3825475609) (lf 783713199668314128) (lf 3825475609) (lf 3825475609)) (node (lf 1405154423310975000) (lf 1135024764445442078) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14967038111) (lf 828753601303609382) (lf 14967038111) (lf 14967038111)) (node (lf 3260741) (lf 6125057705276382412822) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630814725) (lf 112163272884240) (lf 7231871364596804927524) (lf 4630814725)) (node (lf 1035923583015338118) (lf 1134992878205108248) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681079912863791333380) (lf 1135007173735530548) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1135037413930598572) (lf 135255903395958) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 918828891447050372) (lf 107215269904414) (lf 7305793455477668479024) (lf 918828891447050372)) (node (lf 97318524510375) (lf 711654505716105244) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306960629957) (lf 137998104789004) (lf 130306960629957) (lf 130306960629957)) (node (lf 2056435) (lf 9076861010750892507148) (lf 2056435) (lf 2056435))) (node (node (lf 6641530511650192507012) (lf 15033983168) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103916265447573) (lf 123155905839134) (lf 103916265447573) (lf 103916265447573)) (node (lf 999917328870719638) (lf 828747553654112278) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3178789) (lf 882786895388737556) (lf 3178789) (lf 3178789))) (node (node (lf 33537319477269) (lf 116553870016528) (lf 33537319477269) (lf 33537319477269)) (node (lf 516139) (lf 105565330522152) (lf 516139) (lf 516139)) (node (lf 1892515) (lf 882802294390292528) (lf 1892515) (lf 1892515)) (node (lf 3490127) (lf 7674674279463350894614) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4764917767) (lf 107212584583192) (lf 7674674287159932289060) (lf 4764917767)) (node (lf 10920940896786848227364) (lf 123155503185944) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1035945575462789314) (lf 1135023666410192948) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315529777) (lf 7231790286609372577804) (lf 7315529777) (lf 7315529777))) (node (node (lf 95668115988614) (lf 107213926793256) (lf 9076861030542101807152) (lf 95668115988614)) (node (lf 8781505959783715651726) (lf 123155771621404) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 663629) (lf 130852286726156) (lf 663629) (lf 663629)) (node (lf 3260675) (lf 738668406630514702) (lf 3260675) (lf 3260675))) (node (node (lf 84023517546408279848181778) (lf 138552827732054) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 30239992635415) (lf 1135002774212558878) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558296054108602394) (lf 96767425511456) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3440941) (lf 8707610881700160389140) (lf 3440941) (lf 3440941))) (node (node (lf 10551816850933027127318) (lf 954858784151683088) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 2056363) (lf 138552155930664) (lf 2056363) (lf 2056363)) (node (lf 6778560549) (lf 1130517868027969592) (lf 6778560549) (lf 6778560549)) (node (lf 3514795) (lf 747687700647411744) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13422870660) (lf 138548666195992) (lf 8707800041680603316260) (lf 13422870660)) (node (lf 90673421238059478307651620) (lf 1135002773809905688) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912455614661) (lf 138553498976310) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443662549) (lf 1044912086343483404) (lf 16443662549) (lf 16443662549))) (node (node (lf 1543675923) (lf 138550009159724) (lf 1071984267011883064) (lf 1543675923)) (node (lf 11879694508) (lf 7896017197248293535772) (lf 11879694508) (lf 11879694508)) (node (lf 16309215443) (lf 1062934733740933134) (lf 16309215443) (lf 16309215443)) (node (lf 3440913) (lf 9076536752677232869390) (lf 3440913) (lf 3440913))) (node (node (lf 118209782145159) (lf 123155503054864) (lf 118209782145159) (lf 118209782145159)) (node (lf 105015642742935) (lf 954868684722700318) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810525) (lf 747687708499165220) (lf 1810525) (lf 1810525)) (node (lf 3506487) (lf 7674728321559367811092) (lf 3506487) (lf 3506487))) (node (node (lf 319523) (lf 123157516566544) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 963875884916981804) (lf 1564735) (lf 1564735)) (node (lf 7986798631) (lf 130855038312516) (lf 7986798631) (lf 7986798631)) (node (lf 3449251) (lf 828759092217905184) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204363) (lf 107213926793232) (lf 1107993268392067104) (lf 1204363)) (node (lf 1368103) (lf 138552827101200) (lf 1368103) (lf 1368103)) (node (lf 106115624272048) (lf 963875885051199534) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906726059) (lf 1130533264412213352) (lf 15906726059) (lf 15906726059))) (node (node (lf 42334217805837) (lf 963856087936163868) (lf 8707745999584586399782) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 7896107267041817853976) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132458639373) (lf 1135024767264014408) (lf 51132458639373) (lf 51132458639373)) (node (lf 1112522164304265398) (lf 7231952416195958210572) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99516071190675) (lf 109964048269379) (lf 1108016363505369158) (lf 99516071190675)) (node (lf 64324987297813) (lf 1135019266753003548) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 1062934734143586324) (lf 1761367) (lf 1761367)) (node (lf 3440925) (lf 1071971070053580814) (lf 3440925) (lf 3440925))) (node (node (lf 12416393367) (lf 900806791724777488) (lf 12416393367) (lf 12416393367)) (node (lf 106115288719513) (lf 918828887084204072) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709958095056) (lf 891803996086911014) (lf 123709958095056) (lf 123709958095056)) (node (lf 3211591) (lf 7674584207470803320854) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1613957) (lf 117658683621392) (lf 8707610890496253411364) (lf 1613957)) (node (lf 31338833174565) (lf 6715326495137909162008) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377247941) (lf 963875885453852724) (lf 125908377247941) (lf 125908377247941)) (node (lf 1135037413527748780) (lf 5534662810227242549260) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1171471) (lf 918821190502998046) (lf 1071964475265417264) (lf 1171471)) (node (lf 97318524477583) (lf 7379409283991684235292) (lf 97318524477583) (lf 97318524477583)) (node (lf 8117504253868195217548) (lf 792718755963994124) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1139548161054703836) (lf 6493920524759159963662) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 7822230220957683957892) (lf 918844280247222339) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702322458773) (lf 7527046288075924013086) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 1130512368188047382) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326245) (lf 1107966880112705556) (lf 3326245) (lf 3326245))) (node (node (lf 85837127663781805736280084) (lf 783720896249823248) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548467) (lf 123157516566568) (lf 1548467) (lf 1548467)) (node (lf 1990851) (lf 936845489918836784) (lf 1990851) (lf 1990851)) (node (lf 3178841) (lf 9076626829067826954262) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1368199) (lf 107215269855256) (lf 7305793448880598712356) (lf 1368199)) (node (lf 11745468587) (lf 864785696656031768) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575395639430) (lf 123158188703798) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 663601) (lf 675616912067182604) (lf 663601) (lf 663601))) (node (node (lf 44531361898509) (lf 109962102112296) (lf 8707746009480191049784) (lf 44531361898509)) (node (lf 26941189365801) (lf 7527046286976412385308) (lf 26941189365801) (lf 26941189365801)) (node (lf 663569) (lf 85221680873486) (lf 663569) (lf 663569)) (node (lf 3350935) (lf 936826793187606542) (lf 3350935) (lf 3350935))) (node (node (lf 100615582834835) (lf 702645106632753168) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424633159703) (lf 7896017198347805163550) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056413) (lf 138001863180320) (lf 2056413) (lf 2056413)) (node (lf 3408175) (lf 7305703368091958116372) (lf 3408175) (lf 3408175))) (node (node (lf 999886538786652302) (lf 819754091852234768) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094074909) (lf 123159664312360) (lf 4094074909) (lf 4094074909)) (node (lf 15638241445) (lf 1130533261190987832) (lf 15638241445) (lf 15638241445)) (node (lf 3309929) (lf 891802890870751264) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1138699) (lf 107212853018652) (lf 8707908128071660404772) (lf 1138699)) (node (lf 97318390292645) (lf 7822230218754297856024) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399367) (lf 123158725656648) (lf 14027399367) (lf 14027399367)) (node (lf 16980549813) (lf 6493992581253686394892) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013723795) (lf 954858784151855150) (lf 8560181070686570725444) (lf 12013723795)) (node (lf 1466419) (lf 7379517370382741323804) (lf 1466419) (lf 1466419)) (node (lf 5704933445) (lf 138004682358798) (lf 5704933445) (lf 5704933445)) (node (lf 3358995) (lf 7231916388498450808846) (lf 3358995) (lf 3358995))) (node (node (lf 7896026202252887867526) (lf 774704900767711248) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 7527172388865490616350) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305045) (lf 828752501791981604) (lf 15101305045) (lf 15101305045)) (node (lf 3309881) (lf 8707800032884510294036) (lf 3309881) (lf 3309881))) (node (node (lf 1400995) (lf 116561118134288) (lf 1400995) (lf 1400995)) (node (lf 4228243487) (lf 7896107278036934131756) (lf 4228243487) (lf 4228243487)) (node (lf 15638257863) (lf 1044943975603830854) (lf 15638257863) (lf 15638257863)) (node (lf 3359103) (lf 1044931877552914464) (lf 3359103) (lf 3359103)))))))
set_option maxRecDepth 524288 in
private def p30833 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a1e1b9907ca423108c2e98505087114f6216847b242114ee29d85630a794a1603691aca50713cc29c52818cca179c2e1527f8a0e10e293cd27724f205628a5c42b229549f61af9270a4f71094228815524f30d243d152778bea14bc22843858c12018422e438387060f1c1c2527580724922939c04f03a605528fbc1f523ed49c60fb9266a4df0a9c323526d8fe21bc2935c011001a05e2934c00d02f5499e2f980550451115e2168456831307dc07b818906a208a40ac874706931f8c388406780ce116a1a3c349077e0d1a932c57f2317164c2cd418180da462a0bec181003205f2931c1fb00860852543c39107162a1a930d2611e6a063c7935261832a062c7c5514f81f604da31fc57f0b3502a600f80a9229d18ee31f85a90c751d663f38758a4bf17c430a525d84b60aca92dc61d0c85496604380b284771034207823aa4af102c1be525581f605ea927c4df249d494e3a080c5044d49463d587fd0f65493e0628f1e9e03102420d4e9581362c72105c1f5005e09cc1054e4981f604f2722ce451d2a39240738f00a49b021c069524b810e033a924c087016d491e53481eb168504060d681010ae9202e305823a8957101c25545a3885615fc2c0844a8b43168c2ac85a08f17202c1dd878f0f1549161b29243900a1dce3fb8772a483490451a81e9149549060f581ed158d48fe54c81eb16f507360d581cca47b101c321523b8b2a166a91cd239145607a4520523983d607b455e4e9581c2036c74a5237810e02d291ac1b1035602d2919c79f0ff61fa2918c08701a1391607180e901da3912917c1ff04c200a2916c353045148ae15489d0a453101c20b52278036170a912c07f01a5488e212805908a1488639d87eb8fc61faa90fc30307b148760248138a43707f430385c2a433181c02f8236a42f19243ec52158032007c068521384be0b42908c03f0891483e0fa9185041d48362118436a4171fe43ce5209a412482c7f9823d1fc5482e12582451fad48267ec8fff04823faa903c5610ae612fa902c1f50415480e02e8074a40306d44be51ff83a6264a4b5c97512d605444b051fd9ace346c0c3805d1a8547ee21185cb08e210da8fcc28307b147de18c85cd006608328fac5cb08e6185276fd1f501d6037476f51f59c82039473a46898d121b0a8f9c0fb027102f60f0840f0c8d02e605c800f01794536206914ca3e3069c1fd814703ad47be0d383ff018e07620f0c1ad03c112ae12f82f305ad129e2538555095547b635a85890cfa1b1a362ca9903da2c320a0c58d0d8904ee09d80110281002600480050936028a210c1fb007a17a419d821a883f10841de841e80fb01f4006807aa3d7017403d51e980921112369c00b0da61b428f3c06b23cd45ae179916a8e331fdc38c51e7885a14cc8f2c60908bd478e2ef861aa3c3173410551df83fa08da383c1fd0e0d47760fe860d046d1c1e1b782388dbb1b7438347798c0208e236cc1fd0c0208da367c7790efa1b3c36c87ef0fba476e34885a50c29476634286aea3af0c0c1bf51d58e721dea8e9c6d90f8a153a8e8c0fb02fd473e3f1877ca39b07f411951cb83fa462a8e4c42b03f6012c01451c789e615d28e2c4fd0a9d12de2f184b7089545fe8e286148003001c000917e8e071fec38147ed8dba1fb267eccff19fa15d28e2c7390fb5470e2f5804b088d47063ea8798a2ff04648bf854ea37f1f0439cc7fb0e7146f623e91bb8bfe46ca39fc0fd07b11b7e36f873e8e131f2408a86df0e1102360d8808c857b0af415b83d8a3731f748dbc7e30f8946d604580d088b310b422c51b3885a116a8d6c42d235946c626691478dc21cb23dad1470f6946be30e8640a35b183422d51ab8c1608e28d4c4e70b3544d62c29134a34f0fc40e5412f824204bc01441cb8b16072a8d2c5870a29468e216845ea34310b4306845ea31306ac8c4519f83fa183411d519d87ce10728cdc58109ce12fa8ccc7950dd31fc4374519787d210728c3c1ab230d1ec640087b0a32b1e5c8c9c7e30e0946462c084bea2ff45fc381518f8d6a1b128c6c7fb0f25462e30682388dc31b843da47558ffa1d528bbc1ab22ed46262c7918787ce07328c2c7990faa1cf28c1c54f23031e4c8bfc7fb0f8144de2c79136a2fb1dac3fb871ea2ef16448bb517b8f261fec3ed5179835a06c4068517787ea07328bac61d0c6d45ce3018640a2e316cc2dc8640a2df169c2d48640a2db100c5b347e58dc21f928b5c3e5082d45a61d29138a2cf0f3c16d516583fe08041ec516387c2025c89980f10dcb155437e84cf0dca1ee28b0c25f0541457e1e082daa2bb124c2ba515b8d6a0fcc31986c6a2b3016c03b800f01a11c7637086f901e11bee3fe871c8dc71b8c37d4101820207823b4c7fd0ed1455e181915584be0fac1ec515387da04a48965151818e267a8a7c1cd03920fb409e514d835a05940f0514b8bce1122324c7f90e81191e32385b10c9145260608eda81ab035400b80d68ecf1b943b351478fce201a8a2c2b3100e1d8e3f38762a28704c40d1475d90021d728a0c0fb0051078e0d681e2a27f13cc28b513d80b60342393c8010e4d44ee404872f8fae1cba3ffc8010ffd44e61f18416a26f06ac058913587e20732391c6e30e4544ce0d28097038244c6078912f8e3a1ff437a41cb835604ac0e5512d8356072a895c4910979) (ReplayFast.packedGroup 6 0x3bbc912800aa55f1f8c3e285528ef341a403d905708da3d1c2f8842503fa017c95f8f9f01ee14a43bc845120fa1e8c30592aea57f41a402f807b08da0dec95f41899f3e14a40c452af8fc61c449578158a2f700d48fa917b24fd4b8e02f8072a45b091c9169217a42e18528d5c073001e034a1bdc1fd06f646aa3bcc4250ef108ee0fe823b03b941269719048a5ef1b4c3cf40a98b1e02a21b8c1fd06e11eee3fe87baa4ff108c2e5927ea5e74bcc22f52f5a0fa1a8c83d52ed884a4bb2940c07b0c2a4a342e4907720f64a0430e9078a5df0a9c97747f58bde1fd221cc42308714bce3029078a5e307dc11452c583ee17cc96251db808a476a977d0790c06496a956c60720f1202e03481fd06f6202a8edc42b00f617c492f928d0b8a4ab483b47f58fc21fd48ed418183fa0602976c52908a106061b78180a5d7172492f43718c160dc2971c65b00f54b868bd925e82b303dc0c581588a3b068428e406b885a01ac299845ca0eb161c28b4c7d8bfe116a03dcc7d20ea17fc03d846108b710b4030845aa5bb1f543bf52a18bf6186a63ed075254231f483452c1807e01da950c5fb20f131f683a807b08ca418423085dd0c351e0e2e9850b0ce11bbe3fc86ee866f20043c183ba80f701ec030807b009a41d48348c7d00ba017c7cf903b0bf21a94353907d20f614a494b866306be0cda08cc0f70316141c01a8118a52b0aec1ec52798296114263ed069084a013482b805d00be016c7cf903b1dde0d442fc818f0a5211443d187e30e224a840ad4c498696054a3bcc52f06aa49e2336c351253901ee83a929f00f517d68ca92d48a3b00ec03a407b8cda41d4834842500f6147403980110bea4a6c943903b00b217e4228879f0ff61e4c63e86a720f517d683a866d00f61474039803b1e8e41a47cf805703164b0228ed06920ea19b403d819f1f3e015c0c292c080f741a482b8c490ef23e7c03d8073090e00ec8308f47032a17d428e903a8ef3015c03d80730ef2121c01d90611e8e063c29487149893415c83481851892121c830929503363d1c28385f520764b8c83e86a10b4241ec1a38519063a31522fac42503fa180411c834b06f641f42fa852725d54a568348c49030a3e7c02b85290c2e4b4c83c92950bf240ea94ac5a120d23e7c29481fd04724b6c94a841f19214b4e21292e48ef30d2c1a88778989306149698f9f03363f8403b80391d0a039c06d90491dde4ad481d8c4925d94b4e0c2805700ee004c01f803b20c23d1c970903b0a52180411c834b0e2919b683a866d253f10b42ff848108b529fe0fe81808fe71a6c1c147e9833601e2336d07520d229fc35286a720fa41ec29386630fe63e7c0cf929b2076016494b879f0ff61e4c3f48c7d00f2121c83085d30a0a19b263ec02b007e484483047f38bea109402b92770f4a1f543f9869106960d7c3bcd03b03fa1de253fd06920ae31f496e8617090e4184977903b25a64a7c973851da0c2415c7a3850725e241f4350907b068e0c7453f85198a32156c28e52f18bf21094293835325d54bbe82b92d303fa08e41bd907d0a4e17d41a5929f084a4ba4975c507006a153c3e087c70ff61f543c987f30872169434852dda0d231f494f905725d640ec03c803b1e8e065496e86a125db4b8c83e52c380b24b0a975d06903fa180411c807906f600fc01d907d20c23d1c2938507032a2a7454f84f30a2a156429a529fa0ae06140cd8f47253e40ec971907d0d42168483d8347063a27a2971c059257931267a390570d42168483d8347063a312294fc1fd0c0208e411b837b06ee05b483e8527253e412497189b8a5d33d1c973c03b00e5299e1768a9722d6299a63ed0691f3e14a482b818f00ae109463e903b0bf24b9695d845098fb31f48348f9f0a52185c6c481fd047208dc96d840b13723f849719049256a3bbc0ee81d313494b8e1768a0122d6271a38ac0f70a0e05642a787150f1a1f2263ecf9f20ae063c7cf906918fa40ec970d05706a217e402b84250a5211443d187e30e22056407b8f4725bf00ec03b52dd9e8e415c83d8347063a29ea63ec60103fa08e483492db1f3e14a430081fd047208dc20592dd256a107c63e52dd9fc23e7c6c48eef03ba074c5c152db8d3614ea96ccf4725af064c7f047a1831a3f82378c6f10f414a1e28f8527250e05fa96ac03101ee141c0da81148de31fc437880c8889310ac22452d3832e3f82968d28f08a14b3e2c581c8a59b0f3c16852cb806a141c07b843902b24b263c892c78ff21c2a962c35104514ab625c844a866f1e949568690865b0cdc19683d8a5874a5c947922ca5831a9495fd07d257b4a5c29392bb8f3a1fe43df8550a45b07dc91652b98f26141c3fd87c10aa54ade15381d124954ad615f86d8a56716d42db8028a5630a9c069528fa51e1e92957c34b047111e623c861aa3f3147c22f46bd8c6a18e435e91f8a55b1f543f952ab83fa08e23f6c7ed0f311fbe3fc87ee8177007c05d522d8bee48b2954c61d0c710dc61b88238a3a306748e852a78df61ca2952c26707b14a8e0e2813ea543074c7f0529fa52a41e294ec1f70bf208a294dc6010e0d4a6615380d8a52f10942fa852708a14a5616086d8a52741241608236a4a707dc92952718be60d44938921725194a46147828107b14a3e3ea8748a51b171c30a528b8c061a7c944c5b90c95)) (q (ReplayFast.packedGroup 6 0x6ee0d281ba837b06940de4435884610d221dc4230875076e0d381da83af069c0eb41d5834e0752115c1f7045511462128450844f07dc113422583ee08923c7c4731b111cc63c787308e4b1e3c39246fd8f1e1bf23c6c7d70f6d1e063c687808db71f5436d47ad8faa1f1a3d2c7d50f491bb63ea86ec8f571f9c3d646f98fce1be23b5c7f70ed51d3e3fb874e8dff1ff437f46d78ffa1b5a3c3c7fd0f551d46400875081f3200407c476f90021dba39ac7e30e6909763f8825c8e671fc439946cd8ff21b322abc7d30aad1e163e785568ea31f2c2ab46ff8f9a155a1ddc78707751b5e3c283ba84bb1d4412e40f98dfe03e2005c6d700151b5636a800a8d9b1b3400546db8db6002a3e8c5b90c6d1f160d592ce8ba3016494e4067885a019a105c5d10415050635a81408f4309348fb4799885647a23c9c40722d51c1e03487068e9718048f14713835644d2081c1af020519a635b8668846b07f411a41c78356071a0e4c1ab0391073e0d581ce843b07ec10e421b83f6086a10bc1fb042d08660fd8218888b10ac222444b8856112a310c6b90c411b0e35a86c28d831ad436046bf8d6a1afa22ec42d08b90c36100830c89f710bc27d421583f608520efc1ad03bd07960d681e483bb06b40ee46c78d6a1b1a223c42b088d110e215844286f701a41bd406b8c1201aa385c06925351c1603292b48d9f01b48cf45f58856470a1abc58d22b508ce02980591dc90426259844681070f3c1e4837e80f708cc1ab808300ba042403d861100e600fc2454233821247ac04141b989e614d2084c35720d2042402c903b0106014c777805d0372035e0fe80d702ca08ca22fc15d00510d5e0418357030a017496b92e886af0d5c3f0439388e645ea1c2c19f23d50d5e04183572076060482b85f5033603ec01d860d070a01ec23d90610b961184216805d23ce117c83e851f0bde1c1430a86cf0fba0e4c3f1830f0f8a471409e470586ae40ec30680830302415c83c81fd0106017403d824f252517d61ab903b0c1a01ec23d906108c210b4041805d1e8e141c6c487930ff61f0483b45258cca1a7a1cac05d00e508a62f981f7242e08a21c2c34b06ae29fc81d435788c211ec8308357070a3d1c041805d25cd0e16041846108f6418403d842d00ba141c6c487930ff61f042a7851f25e50d5e03d85f30106066c0cf8f4720ae091c8bd408381063e7c1c2804f06ae3bba11bc05f03fa0afc11b4385a092020a152c1d302b60e5496e8712853f0a7c1e082a486bb04140d1435783fa017c02b90690c1a08dc0dcc2cf20f106de23d91b281073e7c3d08f9f20761d2c02a810900c2020c97480550212020c03080730bea3f82041c07b00aa04241c2847b20c2108c2308061085a17cc0fb8d8703423d1c7f080f70a0e362401a87990f221e5c3ea87f90fc61d24366870b0e0a002c96a811500fe3a140dc81b701063bbc1ab835d06be479483e435d80aa07dc11592b702a50d5e28f815503a20342042c0612345020e02a81d324e6021404181530a4a0d5c1ae86d18aae0eec36887d0870b0e140d08f471fc217d402a810922af018403b45f5807e00e48ab90610bea3a128abc07b005600fc830847324fd0e1602a810900c20e141af907d0c1246ca1c2c05502120e14030807b0a3a01e47a3803f20c2108c2e5847325950e1621683848e973e7c81d80550e96118481d805502121f86030877d20f11d2e7cf8109085a01ec82b818f209240ec0fb85f3048e0d44933874b0f1a1f243f091f50c2a41842e2847b0a7a13f42a783858a3e14ac1c2907ca09341240fe81090c1a018411b82c120f10a6614c83d8a0f703848ff5077a3f2153a6c4c03524fd215609b879d803e02ca3c4c0610efb18148d947798bde485c93e410982124b643bc8f9f00760174084818500e51de63d081088e8307dc2f8842524be1f643fc87410f3a49e411447118816455a368c7d70f1108e602f81fd2432181c16482cd047112de187813c886f017c1b8436b8f1a1d2a089c24725890426084811320d2066c7cf852900f611b42f892d2822701ec834846d0be210940898f9f0a524b92089c11300f641a423681090be2109402e80fb250e4b92089c36b00f641a423685f1084a415c12381131f3e14a496892c48227042407d805d20ae41a403d846d06d6091c961907d007617c4212861120f201e442a88570c06122c089928086d740ec02f92e7021108e611c836b07b10626018809b086d044e3ec87dd0ff21f8c3ce877d08a2147c0bf834b07290426089903b02123d1c83484b71f3e067c0c444b780f611b42f884250a5211443ce87a30ff21f8c3df87110a9e0564284835f25e9062603d906908da04247a3861100ba062483e86a320f6142425b803f00e512de24585191539062603d846d2579044e0848f4700f641a402f837120fa11b429392970f461f8c388811306960dbc0ac8f9e8227017c0fe92ad047104267a3807b20d217c482b87792076091c0c4905700f617c42368247258641f4084928d20ee044c95781f700f617c43a392ef044d044e03d846d0be24a3483b8fe11e8e45ec830803f0856362427e91db096e3a140e481b50b422b5a084c07b08da1f743f187c500ba3d1c2a9807b0be210943ec87f9048e07dc3a08227054e1f743f1877d0fb61fec36885a113760e5c92981090226) (ReplayFast.packedGroup 6 0x463493680c9000648440f8487180ba11ac240848720be01ec230880125ce3d12400c507006a135c83847099fbe415489a81970e111d264388233001211ac230807b1002018423d88731c861d2493d927890e70174004846b08c211ec4398e43a102468c1228605209d21ce0a1807b24f24202438c00908d6118403d880100c211ec83347098b42295a119c07b099211ac119806f24ee40e2119c46b00e20614004846103ee0144119819f034221c424084871f3a3d1482f91e901ee141c01a84230e1241c42a981b3092a1f0405a807f0da521c6004807b10024a1c929423380f647ec4388481226a08ca438ceef00f647ec119c5a1137502a62948f96814703dc939400988d6002424080a31dca3bb411985f901510db6283818b0a9d02a623584811dda118476b80a91d9214a437791f308a102a603d846b1dae121c77584811dda118402e8ef50f9e390c018849b0152065c0c98ee91d7a47441b6925520d20dcc0f18ef70ab2159429384bf194d02a602e8ce120e213f42838ebd007641a407d813910e221cc55480a9005141c62a9918108693bd60c2819b1d7a00d428385530f821efc8c6920b24224a5c77a86a11ded028e23580090902028c91690389de347cc37740a3a45a028a387c50708691bbe0c685508d770a9c17b41f18d4e41c2051c46b00121204243905f08c201ec0518fdf01c607c493f87ce83e33f7c0718051030a1aec0d0819b20aa3e741a88ef10dde47140e981f10f291bbe0e9800502a61c3c0f8c73303e11aee7a280350a0e154c3e0918d242210e421a90710b9e1254836829105fa02e431d83e70d7644b2051c46b00121204243905f08c201ec741849b0102037c7ef80a30dde00ec039927f80ba3e740c681d31fcd1bbe74180df0102126c0518fdf006201440d0819b20aa3e740e983511de247143c887950dde1ba406480a5244b0a9c13482f6a38b484435090709de30e0c8f389f481473a0c0188f45238a141c0519199086900260048ef0a3e746dc3d151e1a2e21a7a004c009244942162c186be9fcf25dc8ed89609f4b14a495d400980c249dc030800924fe3bca004d1e108d611ec030846100f6494c94387cf0012420402891a30c1218147d28fe7210a3a240c681d306be14ac8b592c902b5002603087cf085a002401d91d101f649541b681e32346158c2ac85650b6e00a404683c1039a453c8f98107867a144a004c0610f9e108c02881f72102468c3028f4b1d1200d43c780df01021e443ca86cd0dd2002408391fea527064c8ff528788d60184230819f034201448d186090c0a3d2c7d2908506be14ac38a47098e12154a929c46b08f601849295281880e106a8ffd2b90f1d1d267d0874923fe3f8a93fc605234547fe0c691fea3c311ac23d806108c2419e028908123461824302908520ce478482e47f78fee3b5a93ec57f0a2949ee02785f30cba41142e591f50ef208a43ee9053236e1a8c82885050aa6052c2a452798cba41142f980510b9647d41c982290fb20d2c324919f1f3247447a05277a346181482052718fb2497a840d1a30c0a4202933c5cb0451494e8d1860520cd04960928102a2d700c48b5522d899201ea632d22d1706051c632522d829605245b34ef19de2196403d522580f6132432c906aa4330aa41135217807e177422351ff9472476c52b51fb81c603947ec51f9881e0772899c1dd081a103c8e6507787ce44b264ec40903b911ae22c91331dda11ac764852920ee168464e51e5806a4842899c45920ee11ac03d91e52266038c0e98a0b23b6267c5c180e31f0f3e1c7ef51f780be01da82cc1fd0c0e4aac01490358612040a777ceef20b240d41229042a3d7017c74251e9809e417c7418fdf1e8a40e42118031010203dc3ea81f70ff9479e294852b20e547962648f9ca3c3172c3eb51db8b2a077a8e2ce831fbe06d47a24f878a523e1a837c4c920dd452e288914a88b3018422c47f180c21fc28e1c6010c35124e249808c8aeb360c6c285748e933e840e98fe28db74bc436d8748a093126c9064d878bb2186a235cd8700ba11ac3f89079007600e4824807a9b0f017423587f120f200fc6c3807aa26b40e482a8243208d11ae8e1807b20f200fc01c846b007641268249134a07740ec76b80df1cd911ae02e846aa387017422c446b88b211ac835847120bd467e02882a90be6089a8bdc65d210145ae24d91faa2b71acc33286b0a26b3b5c899c4c91fbd11ae235846320c541f62f18446a0f3017403b507789b601ea834c0fb24aa05fc830c40d20af16540f15049a076415c2648ebd2092390a82bce831e8a41260da8a0b131240f62c281c8a077038c0748e429fc313247794f9f8ac6145a7a3c7a706d6089a777ceef2096090c81e4eef848e093c8194e858582362630391de9b0f11bc234905e9003411c32e906a8ffb464c00547fb83d22c5a3fcc60d08b91fde07180ed1dcd1fc62ff845c854b013c15246bd8bc21af23f3c18b25951c560c5871481af018c06b47e380ae49ea3f0c3e12265062621181888faf17cc916423b835a08ea3eac19325a91f4e1239270821310ac08447cf807201ca3e6c05b00e51f2e23692ea8f8f109493b466d80b219b23dbc1f523c11a2635a8688837f06940df41d9834e0762104c1f50411083e0fa820e841b07d410641c1834a07020e1c1a50385))) (q (q (ReplayFast.packedGroup 6 0xf410a47f78f4217348bf411988c20464892846d08e64474886806125811f563be91268233118404a8f2500a207dc06b8f850faa44342328507223a01842ff80770c3600f401c85db21063adc8948519063e020408c8fd3070a40b41a380db13c9046601a842301ee1ff408c47d588c2177495091268f8f132479240d78076035c7e9870f80ba066c039427f8992448206bd02d028600ec04a8f2503a6035c890827f223a14ec294870f224a12248fb807d2156068487d838306a22db48ed84ec8e1f09fc88e8529031a11b42f892bb08d509fe06b9121007601846c240d781ae09fc89246ef80c21b76240807684ff025479284c9046f4474089c061253d035e23a80951e4a038c26a81d3031a050c01d8fe7034243ec264911d01ae147c030809500ee11ec3b880e9a34242aa06bc06108ea025479281d3031a013c37787bf0c924b1c089815b21560d2c8e5409580b608dc886803f14ce01dc039912508c211ec764911d012a3e140cd902d1fa614a4778846a812b016c11b910d0fee3adc01f807708f644742429121012a3f4c29d8529205a041407481b5143a40f44c6409580b6025411b910d14ce449401f8073033e43ec12390ab057e035a11bc05b046e43ec13f80730342067c8168f851fa61b743cb91930faa1fdc75b46dd846e43ec02d827f00e606847c28507006a1f1c230878f087244942eb86dd210509fe02d800f10e508de04a805b1c6638c47219083007a1b748928247215608dc15f85a7239a086410d8303051209fc1ec840d01a91b7602d803d00e61f1c2308431090212242ef911d2242086410d828b061e3adc260849b0dba3e140cd902d1fa614ec074852914211b7601881850a0e1c3c36e87968f8f025402d8077005600f401d803921063e1475b85d70f8e292487d8e43849a08fc8928705215529261c28fd3205a141c3ea919508711f1e02d870188e644942378465224246f488e4435892a13a204ac05b0f8e3e1452491250e0a42ac533910d006a141c21a800f007a00e48418eb70bae390c03e8185012a43ec18c820d0e761b768c98e83023502562eb8507006a108c0fb83851fa640b407b80550faa1c0436e91930d9a1cf43cb9205012a10ea721c05b08c2120421c8e43223910d602d807708c210d2533c03f090e01da524c7f71d6e3b243e38f8500b60e4c886803f00ee1214890902d01d206d44be903d13751f1e02d803b00ee01cc2308185033610d47e9910d08f6121c88e91250be23e94235443580b61f3452491250e0a42ac03b8481091244743e3808703e21e4421a8f8503363f4c29d852914ce2ef61c4838306a22ef221ac0350a0e10d421c84950bae49d414590829d9317b42f98237215529263fb8a490f8f1f1c8904a499492447402d8d8588fe01da524c7cd0be23614905846b14923f4a741c1b52059390e0f887909b1304a41f6858f225936162e5927094cf068487d47f780b61fda439c873224d29260cd83931f0921ce16280d290e31f1c32e90d70fef449c162924c8f8f135421887c68ee3448488687711e4a01442e585f30fee43ec93383930c2a0d447c287db1fa6066c8c6916b0f9e3ada25bc0370872083427e84b68fef3c9489087f7205a067c0718fd31376074c8ed89928fef443489087cf0f8f3adc260849b0b422f523b8c241048e420c87d803d205a4a4c7c281a100e5131e3b88364898313042ae84c68e1f00d438741f18bf2016432492b1044d05661678d888007000c02f81f102b24684776415982b207c4001807b1fc247ac3fb446b80ae4bb2166c6750b8505660f8800308d6118403d88711dda29244398ec900ae14a416684371dee1f1c3d183491fc2017c30392ab069605649738ebc859b07c44388eed10e63b24294807b00062924774818f1fc2295402f860723d6477c77382cd14cd29260f888731d9221c4776800300be01ec29489b91fc2181c8f591df25563b9c16682ed138e28041f2839f082d21ce0f888711dda000c1bd8ef70a4e168450e48018a523e6a3e1c75907751d2618183408e67182c8ef451184ce170a164c3e306850a663428683089507c691681f083e7144422541f1800621cc438906b03e60a640f89054853318047ef805f0e1610dc52441f183e6000c02f887310e241ac30091df054e3f7c0cb829903e23e7214cc87300f611ac4388fdf032e07cc001906b0c02017c95591df0816121c82f8d851b0611841ba906f059220041ec8f45007641a454c823b87ce0f8c8a741f3800621cc3a4807b08d621c4835860100be4aac8ef840b090e417c0728fdf00be118403d81f31f3a08ec0e98e4283e706146c28d8303360dd47a28507006a154c83887c3092a126c24c87331d0641b40f981b301720a1c14c4e438b42269a524cf9d0476074c0c691e7149121ce03d865d0e93000c02f874900f6000c02f8e8520de21c6001805f23411d268d090468cdb090c336400988121072001c07b0006002432f8ee68e8b1a142894003a45a000a384c5fb24b517de2e78081006209c405291992419000e001903900c249da119c5630a29000e235800904661d24240904705523f7c0018f9d031a07c60e985a1149647e453a400388d60024119874909021c2482382a9090e417c7ef807b00a247ec230805d10e2064c7a2925523a207441a5837320e617dc11587430e8a) (ReplayFast.packedGroup 6 0x119c064820c854b156429c429387d6458213fc161020507be01e805f102904562ef821881931ce43ed925e8143074c040826d005e06d405086eb0e6a07ba04ac5630b3500b601b85d70de20c643cd86df0419002e04a90d70016045488e827f0526420c016802b007e00ec01c910d1f0a3adc232850704da1c02016c00b022a447414980c9224a420c02e809521ae00b4230846908ca01d4890910d033617742248f85205a042475b829f0f8a09b40738033836a25fa016c00b022a447414980c9224a420c01685d70db900b60649125210609fc02e802d0cda1b4c88680fb006e3e1415286f0805b420c13f830f072a06140cd819f1f0a43ec019802d04191bc628384388da709fc02e866d221a00dc36982a58f361b7c10680730336067c15246dd8cda4432369c037087213f42838f85033604f2336c05d14cd0a9687d83191f09032684185f10192025486b802b007e00ec01c910d1f0a3adc283826d02a90a4e08a911d00160a4c89285f1007a032613f805d012a435c03b807303363e141c9910d090a0322149c03d001609fc02e809521ae299c2ef807700e6443410d8489033640b48908f8501da141c4db86850a3109fe02e809521ae38cc718827f210600f472190fb049e090c41e427f849608f4124912521561c2c87d4155849611cc38041158016025486b880f00ba1f52074c3190f4200b68ea83968017002c75b803904fe4474030802d0dba4492016c27f223a018401685ed236609fc88e8095022a435a051c293042900b613f911d00c20554016851f01d2147c3368458805b09fc88e80611fa60554792804f00163adc01c809521ae00b485582a9048a089c3a383490cda01d40c280a3030a025486b8245034243ec8168351054919b603084610ee100b613f911d00c23f4c0aa8f25009e002c75b8039012a435c336846108f611fc88691210846172c072807314fe0d2c3f38f85005a267a336c27f250a447213fcfd302aa3c940058eb7007209fc33691f7215519b6294804f0072025486b82a90bf21b4c89286f10f461e9c1a4836b0cda43ec03e81850342028e81680a31f091bc6294845102a61194890910d0bba0422369c5f908da09147a3845084ff3f4c2948f25009e025486b846104fe44942f884510f4e0dac36990ab048a4862369c4611fa614a4792804f04fe44942f884510f3e463402f87c722421214886878f1f0a01cc899899e84ff3c94244827e82ab002c75b80391fa6025486b805b00ee01cc230818502aa42ac02a86d3223a14a42fc84510f3e1e9c8c6836b0cda43ec0d08f8501ee1f8c0e8924b054e089c11e86f12106449421084872252479488646d380b6025486b847b090211fc886912522420914438415580b61b4a0a9c52908d21142005c00b1e4a05540a947018bae48148c2843882a7016c047809521ae01dc01f803d221a420c14f826d0e02054c4e14155812a435c0aa911d101f120423f80c9224905567e9800b1e4a055422685290a7626e440786f12249203e04784870912443489084c109362842378c05b012a435c12290ab0da705648934155812a435c0a9c0e72059045623f80c98cba4482005cfd3012a435c04080dd022a118436981d100160324016c03b005a01ca064c04f012a435c030805f223a42ac29485f905521bc4228402d817e025486b806f22660774855840f081248aa005c1d1012a435c06e80811fa63e1407b818b005a2074027880f1026002c36a834924da054c0aa80c9069614a415382a9223a1b3c855481d9f0a025486b80dd017e023c037902d226607740da90ab077a103c15481c713011b4e08a8fd3103a01c4037899f1f0a03dc01686d2933f025486b8e331c62068481690fb20f609241278243210620f6892881521551b4e037809521ae0374040808f0da63e1481681d3036a25ec81e89a6902b18042ef870da556477c10d871104311b4e0c2804f012a435c0d0902d21f6074c83d8815102e093c12186d3224a42ac386860118924aaa40ec115012a435c06e80811fa6013c40e911d0a7614a44ba818d205920c62f5821a903b023c23d848108fe443489291210982108c018849b22d620c44d089710f2205143664115822a01f21aeca0912de05244cf4115812a435c06e80bf1fa604547c281a1205a074c1ae841f13391ff61e482a086bb07748ed8409140504560c2809521ae03740408fd3009e023c07b802d06ba40b40da811521060a7c0fa826d103a028437486d4822b3f4c07b803d084201dc89480610a12447429d8115084a14a441e87fc8513074c4d04095812a42ac8f59126846f00fc242807681af17ac10c4095812a3c94144912501ae12242408a4882330a2c10c40d781ae017408c80951e4a01dc1c2803d007243ec81690831d6e08fc06d89b281af0a248928fd3046e035c7c2818b01ee046404a8f250bf214a43f181d320590a2608c80d71f0a02542f98289048e090487d9083084200f489485091b0a44747218fd303163b2623585291d07474c3d146bb81ee020401686ba9c8701740cf80729b0b018403b877188f611fc3b846bb884a4bdc23542898be6046404a8f2501ae3e1435d9083007a0e4c88685eb04320a2c1448eb71f0a40b40e380db24011aee2f98051006617346c287b704d218543ec86490d76089a6c2c5f322fd292613f911c90e7)) (q (ReplayFast.packedGroup 6 0x2f9c0d382e304b64b548a884c7056628243af87650ec607a43978807162a076c36583e70b0a44b41ad81290dae0f746235151967a03048a852d584b60b8c2c992d501824b5e2ce858314194b562c9840305661d943b1872f100e076c36581430d1a2ffe2ce855b0a712f9e4e181e915ba0f9c2c2907b15a22fb42038be70182131c89a8bfe898f100c34784c6a5a30f8c1d2841a80cb01948e6525f8252071a89dc5e5043144961599125099d2dfe0638f04953f0b7420e4a8987c6106a537d2430d95131e0a886cb2276076a156cb3d098e07ac15689b293c74b4415942ad86ba2cf426381eb13860bb459e84c703d629bc1f391e7151227bc1f381cd153e44b4082808f071e051c52882ad13a6278c20383b1874e106a156c3fb04b608841d882ac953f188c8c78a0c855b031c15643b18ebe1d843aa8773258e0ec41b04a8983d616145054a6180d24732263ca6f167a0d742638aa094a30f745bf44c787ce479c54483fb0b0a420c89a912d011e2a7c082815114a2298492f9135153e479c54482ed098e2a8a5bfc30107160814190926d04f9131e361866b0cfe1a3c53d830107160f745bf84c6a4bf188c92f4a6f94de2cf2969c5e5042d29be53781eb03ce2622968c72f0ec94b3e1f391e6a3ab0f8c83d4b4d8afe44d259ecb8706ba2cf45a683e1157e0f745ad859116e60fa48c04b8587564a025a6cb8525a22dcc1f481410b1a1b0c311835d167a4b4c5a691d504b6479c89a867f16ce2e0c5ad868f0f164b3c0d28803157e1d548c4808f258d4b4e5b983e9080e106c1d5807ca5a30d9c5c252cfa3aa1b2a965c27d24da0ca2964c58907d245fa963c25b05c609ea962c3f5231d4b061fa81caa4db1dac3ab4b7f8eaa1da45bf5257891a12a25bfc27b07720c923ddc5e125511436116925686bb0d745c2835d24da2afc5b983e5170e160c8a5918f23aa18cc5bf857d0b061b0c33581a50cfe479c89a867d16b62d9c5c18b8107be13c434781110d96200c37d87bb0dfe070c24b850ca4db0d749368b84a57f0f949439272a577068c01c9078a57319f495b4aed8bc611221aec35d15d94ade1f992b58b061b0a576caed07e24ac2576cc7f15da3202958cb0503d227ea957c1310a2d4ab62c28713225a0104053811d00514a8e3b9872aa53b181c11a529b89ea040a949c29b0bca086a944c3e515a30eac20d435d87ca2b441ae841f19424a1c3fdc7fb14154a1e8bb85910522463a1aec3ab06b9452e1f282f3229549fe279853686c708841b14ad186ba49b456883e5141a2bb62c1918f0c660d9a568c3e520f6100c0f48aff0756107c3c982dd15da2b4411080c1056a1d9439781db02a22c5458c927b8b0644d293cc48d099d49de0988344a4eb019401452738756107a936d13706cf13a42d0435d87ca0d741b3896f03d228b455090830b0a0a4492fd18f15450d9e1ae8aa106ba0d9c537ca2d03d225ba1b3c3e50b0a25bc20e841f080e10145378a8901820ba41c48403074e44d453d8a51153e0c0411081510d1e0d9c15a92118ec61dd23bbd2110eed494e2c28583163148463979201818e076a1aec1eb03ce262450581852402161489b89fb06ba13a42cf4fcba28e133a1aec59306ba4844916817d141227bc3478a0709d2135c7e68fcb23c3180c8f0522d880a48ae1d08416a423281c179864709d203544e984d722a23c7a900c3e507e22c1454881e716e547ee2ca914c87770c0411083bb23f31d8c157478b8d1e0c043c551e7880a479a8f4c40507d2479e1d0841aa3ab10042018b4c8a5b031c26787b30f721b8437f8731100e076c29686caa3a7023c101829aa3a3054422791b103b51ed63da84caa397042c0df51c5879e0a728d0c4f30a25466620b83c905391ed63da86caa32b04d48965193874e107a8c0c67f0d8545fe33e86c28f171e2c365514b880e10728a0c58520ed44e63b58324a26b164c2ce5121a242129a899c111038544a62bf859ca24344840e15127a28e076a892c7670f7144863d58720a23b182422d510d8536098c31a507d809241f287dc405073244e286bc047042942ae1d0841ea10716148c350818b0a073283dc405073e106a839c6f90e591b762eb86dca0df141c2a991b7006a1e5c378506983364952833c1950a0e00d48c1843892c3259c0638960a093177c81ec03d043140b67f3848102da01e27f3c4810fe13f8603191409fa717e41134fa581fa0c327cdc75f05653e5e159876307753e1602080b69e8f17ec8b7861a9e8b133c792c6e10f093bde29487e282b301940ac4ef58fbe3bc62f986149dd717cc8fa4ee987ce106a772c3370ea609ea76bc5b325113ade02182189c6717a410b44798bba11e241ec5eb10791f5602387d4896f175c25b4d858b2e078a624c3d90ccf199c1864bb980824a8a386c5eb00961c32524c0470bd20cfc10d4a11808a11124dbc5cd0db9267e2f5804b089525fe07d8339027921c619d821a907b012c224481d8bba120c08448158092452a084c0450211204e254880f8f561e123eac5df0f8f0ce410d45d5863617523cdc5d72419019e2ff80668bab175410647718bae412239ac4830c35188624886208e030c0c1c046eb87060d445dc406788fa019a36fc5ff0c35028e19a80a283e3016c04381f08dbb00bc13692048da701541a892f08cdb17a410d40c9806e) (ReplayFast.packedGroup 6 0x6761208d7a830323cc6e1805100660244994819f035e15a42b781b1261214dc0148d5703f60f0c1ea829b0b7a16bc01981ad055a11ec23f8902828b370c0d781ab0ad215bc0d881ad0d1a05140ce8d0d1aae06d41d181830a6a10b401481fb03fa35ec6c9824110f905166e181af036234cc0a2802903f607f46bd8d930b9a09043bc4145830a10ac2168db71b76015c74181a10a0e3432048c05111e6370c2b4856f2646364c1b880910a720514230846d0ff236ea0a2c1ad00e21cd2048c1af0ad215bc0d6836f0306060429a405191e6370c01981af035a02440bd817906960dbc1b98d931b9e01449928d6b263a4c8498d40518ade15a429a842d1b9e17cc28f81af036206b4994802903f635ec2e6824104521fd4028836b19ca4a641124091835e06c4699860d028a10ac048802903fa364a0a2c1af0ac215bc0d88db7020e343428a8507031621b44348028820f06bc0d585610ade04e40838136812334cc02a88f31b8617cc019860d265232fc1ea81af078606ac0d8842b239200a414d8d7b005e17341208091028a11ec3a08dba828b216442680971021024602a81f7035606b4430880d112223bc45c8091028a051c36d532988c211cc23a8db71b7e4c9e2f1894a8c1b23cc6e1860d1b264c8e991932588e64c52991cd6b0be64c7430a9321a6421f6a6b5c2411ad518369918dbb0c1a15a42b783710a72468a991cd331b8617c4236846b0f3e4c868c6803f007636dc3c78d0ca63f16c431c531d8b9617346db804b1af54c6e2f78614929712c422349038ae6158498b48f3997e15cc0d78561036223cc4818029085636dc98d8dbf097e126c2b485610b32252a98dc8f3256600cc2ec9318a62f12fc31c490391e600cc0fe8d9303f635ec1e183d5053616f42ec81af03560f2c2b083d10c6e1b0c35386a10cfa19fc6d9837f1b9e04fc1a98d0d0632240a2e8c1fd1b2601642fc81fb1af606bc0d68649241611ac94b84511a66373c28f818306e60d2c6d9823f0ba14ace0d781b12565326698b8dba91e700fc0198db7007a00ec68683c307aa0a6c65f81ab0ac215bc2838515193236fc903849b11e62c6c04b8a0e993317642b4856f0912186c2ff85fd1b76373c29a84650a4e326298cc4890c354c5e6df84c919c92b7e0d68735855a355a019c73500662b7c98ac03f1b6d2b7e0198cbf1b8e1cd456f82731ad700f46bd4adf8ac215cc21884c5006632fc6e384a10e6a0f0c1ea82a111e706ac56f803b1a1a06d46ab40338e6a0f0c1ea82a10caa334c01e88f300652716075849b138900ce019917919ed2b764e18add01322ff2019c03b1a3e06ac06e80331ad502860c380a0a627020406e80a48bef12842fb530f86de49aa479c8f3261e334a479c26d04e23632478c837055236b241bc5730ad215842b78cfc903f06c40d680d88e6b0f0c1ea82a10ae606bc2b081b1103e371c65f88371af609cc47884c3098a10ac01481fd1b2616dc2d788d504821cd46e148f19af609cc0d781b111e212742508dbf1b6e10ac01485af090a111a41bccbf1b8e0f0c1ea82a10ae606bc0d58561036207ec8e48029098a36dc25088f3112a025c41b53119b360aa46745219835e06c410c81fb0b5a00a2478c1af036223c44798028a40b481412582451aed48166c5823d1b4d207e32a83c307aa0a8440f81af0362334c6d59205005207ec6c6826d047a2352902c3c307aa0a8440f8dab19a606c40d6842b085a37cc70180310bf201649888d8d04da175c11e920524321cda988c5ad043148663249219044e4a6467b481f8ae606bc2b081b103fa00a421585ad098a1954669881f0432363240fc1ab04da23cc4408099103d4c3e1378cb886b3096c13d8ee50ea61ffc3ae86cb06b20aba344c58907de1a22741c5271d064a5a986c33b042d4c2e04f81c0a61310bc2168536a60f178c2f08512a60b165c34d81750a714c0e8bb80412561087619f821ca603099416b52ff85d603d297ec40d0b2e05d40f052fb881a05940ee52f98b2e059c0ef427d8b2e059c0f0427984fa0ecc13c52f787c2025c0e052f38b1619f49794b3d8b0a1672156c2ad167a31fa962c59125894ac62c892b0a5eb1644979c3f50d854b960948346a4bf16e4345421d8bd208723e2c59125c90b661dc832685ab0b641e482d4825704ac3e2514587da497a59ec2ad228a2cf2977c4f10ea1451664091450b414bb60958514a5d7161489a52e98af21bfa8a9c58522a54b9609492b187ea44b28a2d2b106ce1fee1fa9177096a05021aec583231d0d6e8a286ca846b182c11a42ad855a2cf41ae835b0ff60f9c1d58ad125bb107c5f3c40705ed28262c084e886b72cf4156835b186628245f34c3387d241ea5f3ca0d03d22c62504c40524a50d6e59e840306ba0ab45f3835b13de07a41778aff07ce1614841912d011e04a461983dd18d245443118ad1080e305c12d80c1258e0acc3ae875293a712d42d0435b86ba2cf41568be706b6282406189d3141a4b6620392d787d22b428a8c3e9231d309616e92729413131c61281e91412164c96b4c25898e100c8a888030e521b2c0ed868d02862ffc6128b1525ab101c929c3e715a12ffe2c98bfea2a345442c992530b3945463b484c7184a2c541f38585225a04140948c4706020f74203841b07122f3c102832086b72cf4201835d055a)))) (q (q (q (ReplayFast.packedGroup 6 0xcc708847f1c0617c44508df30b9611842108ddd1492347c1c99067048e149c2948dab1c620dec6a348a180663844242885f8066217c7084895807201da019c89519ee230446f803319a6011423d80611141237e26a85610ae612f40198cd3007248d244ac8951b8e06b471488d7858a035244ac8950066334c26a83d507860b7414e8573035615840d880b90166011425e48958066334c26a8573035e15840d88043112a0184701805b099233da44ad1c9097a48d2019c03319ee06c40d6913c906706bc0d888de806713542b98561011e130c0d781b10102037c0198dab099238a4701842d0c0a018446b91b31be61204018849b1c3a45ac3ca86e9014a09a444a8833005122560d5803d112a23f246bc061007e23bc23d85af088d00ce047805f006647ac71448c18992380a438c871043622b619c851691434acc8d9489584823632442c9a703ce263a441c1b700c21c1a41bc883106d01b603691dc91071324703488186e214e243fccf3048a338a433cd571ace09146a94857803600742fd88a08feb0df41218351174d039e07387f4903f2db40608c1881cf01440738cbf01b6016c67240e781ce038402d8cb28feb01446ab8cb501ba016c66f46dd806e175c3fa86dc8e0f207c2398706903f37a42368dee8e0f11946ff42258b5a16bc01441b78bc600fc242894a814314a44a94051844a02840db8ccf00a20f541e181fb002607f414d8d8b240a09b446b40a1836e333c028803307aa06bc1e181ab0362207c8bc8cf310ae359c43387070536362c050826d1a36220401d80288e0f0f540d781ab079606c42f2803d04364acc01482e7110a223c16890fb2555028606e92051b16181c12480a11bb21c1c6a14867a2f233cc06e81af07860f2c0d881b51a3600ec01480730342105c4164857836e333c8bc8cf300660f540d783cb036206b46b38867036a346c01d92b30052496c45682d103a6079c9558d4310ae05b48344867836e333c02883d5035e0f0c0d581b110fe00a401e829b1b1609b4565481f9c4206de0db805100660f541e183cb0bb2122430d85fb0c024acc169803d103e0a6c47888671736335c1368d8e90cf363c11e8dac904313f408681811a2d1fd68c2920c836f06dc41086070fe9208670a81b703fa23bc01981af036220842f2803d04364acc01492ab21f6219c6fb849b19ad219e2b98561097e249a410c051036e208443385730ac207f447784bf07aa0f0c14d88f3138a37da433c2691122220c4334891807a4862441c8f304da45ea433cccb04da01ea430c6011b0d208e1d1816d0d360e02410c3d5079606dc3008860903735441248d5888e300ec0d141b7a2f20f0c1ea88670536208c028803307960b4444a81b711e21c24238826d1042183439e91c1103645ac988481b81d6206c477482199e60aa46d344719aee0aa467041b780a222541e583d505a220841e18867053606ac23885b711d6220c136809f1b0623ec0db920688e3208c028889501d60f2c1ea82d110420f0c433829b11de224423088c1137e09b46c084711b1523062b985690ac215bc4d691bb118123be0d781b1085600fc01448919046014444a80eb07aa20841e18867053615cc0d585690ac215bc25f88fd240a224424088c19182367a448d2050ae615a42b0856f23762244460c23d0ae922561e583d505a2219c4118051197632cc65c823d01ca0aa44d64821904645e444a83d522f215cc47783c310ce0a6c41180510ac2208425f88c1131209b44e2482187960f5416880eb035e06c401f92b3005216f4410864511e126262648ce09207281c4c4809f138523f64be89b5013e26aa479c65d199d23be1e183d510ce0a6c01985730ac210ac2d685bb262d219e4118051006615cc1ea81af079615840d881fb239200f425f92b30052219c8bc82d1112a23bc92d88f091df23f424d88c1899233a244ac4c91965219e21683c303560f2c0d68cc71bd2126c44a88c11ac206d40f38d1510ce249c0d0841691bf07ec01e80289047332c028882301ce358a46bc1af0362235446b8028904745e46d18ccb00a20f540d783c3079606c41688cef0552208c4108029007a0a6c03d826d137d218643091de91bb19d433448b98d4a14e2450c5d907a215bc30e85c30d4e1a94334489b8cea1b0a448cda31b3635dc24d826d17f911e62ff847890db141c7414861a2f20b5a42fc5690ac21674276421d808e0872406c6050c811fd68d780328ef317ec32047418a0a239239ad2e90f651b6e20b81b5159d183612589b68ba301248a742258cb601420c0c1af0356011c09c41458c3a486a048c5f123e901464798dc300a236cc65f803307aa0f0c0a2809103f607f414d8d7b1b2600bc2e6824d0be6089446f861511aa1f6c3ec809f231a17449068dbb08f636da048c8f31b86014465f81811b660f0c1e58d57082e02420c0c8f31b8600cc56f814588e64c549944091832e06bc0d581b1035a024491c885f005200f46bd824d12c502460d781ab0ac215bc0d88071005210ac2d68db711ba09346bd821b0122343428a81b50a0e226a048c42d1b7610ac6db8569033629240988d332612372c294850512a501464798dc3197e00cc0d781ab036201440489329028a373c0cf8d330302355c21b81a11b2634340da8225005210b445085291b7508960d581fb10fa) (ReplayFast.packedGroup 6 0x267407380e301c20f446df422599c6090c67241078bca0a5c10c405180a200e411292b306de03241e580a10786105c0d781b10ae600a40fe845d020d15ce06483cb01420f0c20b882d0adf06ac0d68714830f03240d781b100ba014401c836f0ade041c0fe88ef005210b40c383d1091515be02e80510072089495980c9079602841e1841708bb186c0d781ab0ad215840d881ad0912166c50187e3005215cc46640c988ba03248f58d6c819303246a9445d8192354c02f80a11aae01441b7881a819302846ac8243047e03221b8cd2f048608fc69988f31a5906766c5823f1b4d05e60bc824d048e35da0bccd7f0482365a064cd5111e6355a050c5690ade06b405081850342067c0bc80c903fa0dc44778539033a11743fc8707055a34a46b08d031aba35cc02b886c88bb07f4477819f034206bc0d581b1035a118403892b300524aac216834b073e11744168715916e15ce0f4888e88bb34a46b08d0300ae3574294871487a312d491a419d8c020e8c95540c98142067c2b4856f0192067445c8fe6833b05e4064842d106602840d6819d08ba0f442b9847f055a1df42398e208ae706bc2b48561036206b42cd8573055a01c401487e3835606b442088a303d2232a2b9c46f08e6383222ec1790142067c0d085690ac215bc2f1803f08f614f4959851708ba114e351853887a322846cd4187835a01dc156803f0e0d03260bc917902f202841ea83cb030e114c1e88071256603242b983ab05f615d632082da8ae715842b4859b035606c40289235016618cc1d58c9487a317641ea83cb07a1114e2ec83d5079612241e8c8950c3601442fd83ab05b60bea0c3c1790142067c0d08185033a061c230807107a206dc229818106de0142229c5730ad215842b784531a5a33846c585751a0a35dc07b81d30a5217cc3f144538ade158428a85690a6e21fc2298da71a5e367c68385f101ee074c77b4453835a230442f82411142350c28381d30a522e421e8c1af0362122c8e48820830f02840ce819f0ad215bc29b8179035e06c40d683d1055a1c1c0db91c900062304234818682f302840cf81ad00de016c02f806102f2067422982ac833b219c0ce88f31aa1114e050819f00de016c02f806102f200340d085610ade220c383882115da108428b43d1835a354c6d38d9f08da0ab20bcc5690ade14dc1e583d110ae1a941c38d491b5a381c2b485730ac215bc0d68e371ada33f41af852f03a62db2050c0a102f2220402f805d1a5e34cc1228452910305e43e7805086df0a5c4484179814206bc0d688f306de34b402e817b02f20dcc6c7861d101a15a42b7853486df0dbc050805f00ba34bc12084539a86215c6a4436f814215a42b788f11296259c44083730a6a028447d88f11296259c440836f0f9e23cc229807d0482333c2b981ab0ad215840d6847f08f612fc2cd81871142126c58e8b8d03ce2aa2229c07d08a646bc6d648818ad215bc6a18241110234ba4b3c1af0ad215bc0d681791a860904697837114fe14fa4a5c1af035a05ec6a182411a5e47ac6a448f1835e06b435288f11fce05ec69e8d4f078615a42b086a70d8616742938cb091f723cc05081af035a34a402e817b02f20dcc1b78d5111e20672479c03d030123c62b4856f11e2237c29a48f18ad215bc240853491d748e44b648df8bb21b7a050c0a1007600fc2b485610b3a237c0c6883691bf340c6ae85610ade1454283818b155d20de0d681ab248225da050c0a100e508960d781b1044903260d781b10b7616f401440a18f9a0284030805f0192208442b8e1500c220da410c821030e21fc26488c11b3d21fe679824119c520862b485730ac215bc03d89890ae906766a982411acd061e6d182411c19041e9028dc3033a364a064c0a107aa0f2c0d685e50842086c0c0821906720a5c073805100b6017c16880c9104221fc4b08867020e061c686487f90fe3392410c5610ade121c28b8aec81930a5c028805b00c20f2c1ea805f05a2039c19c8421035615842b7851b0192237c42b88f11302275c4b388371041237e064805100b60f2c1ea805f05a2039c0d6887f12c2041e43391fd030e091468340c980a2016c0308c98814306dc0a185690ac215bc03e807308c2122423f804d00b6017c29b81070a2a032446f85e50302086414b88eb1bde346c0508dfe91d707dc2f9824519ca32fc6dd86bb1a19237e2b785610a2a15a40a1853710be228405088c19bfe09046c148a19b0209046f7485f9a3609046824181851a44ea064c56f0ac214542b481430a6e367c6cd8d07014314a4283818b155900ce0d680331c22217c23088a11be602846c680370bae122423f8e1d1c0617c40648241049a36ac6ee81811a8e11ac3cf918d0de2347c01d81a1020d06060cf930f1c85032642f80331c2211fc70184891c3a22846f980a11b1a175c23092e110be00cc708847f1c06122470e88a11be602846c685d7006e11840d781ab08721bc427e8d1f007604fc18780c8814300f40198e1110be02842448e1c814307ec4508df310be00cc70881af0ad215842b781b108fe380c4608e2d0a26141446f818100de066c0148d472612028246fc0331c22217c46088a11be611fc70185f10b9607ec23081af07860f440d881ad1a3e00d43788791241611ac6a3805d005216b410d8345033e0e740bc48c190be)) (q (ReplayFast.packedGroup 6 0xa6a6c7c3eb0422363a70ec5b50b7619026d5c3eb042236aa355c67f0fda188c33086111b4e1aaa70ac6070c851a1e1f586870c5e1b02708c3c70835383620f8da307d6106c1e38e069a0708846814e0787d619fc3f6828d06851b561108d1e8d2702640de4669871e317a27bc4f70d2619e4334425d84ba1b52701c6a103360d12674cce903ad37fe30586b099d31cb437c8ce89bef137c42f4ce9818633a26f9c30306f937be14283d89bd3078403181e29bbb01cc3e7803b038d376692681dc9b9f08841c790869b973b6c0608b7a9b8f016c039800f019d0e5693583949b871a343564dbf8bae41ba6ddc05b235536de1268fd69b6701740bf4da3992a0e9c6d14dab80720a6a6d3c68d0d95368e64a83eb1b46101420d4da3992a107c6d18b9918ee0fec64a82dd05e630bc69b8d1f818232cc68f872c9b4732541f58f008e67017c3994d9f80be4aaa6cdc0170169365e230861498db30a41108c6c9b27103c8aa4d8f815a0a6a6c6cd8d07720aba6c6c3610286079405f82b4936b162c4da4d8b846a1b3c8e680690a75360e26e80f29b03031415a4d6b8606117c38886b71ad534de69b8c769aff0fbc8c04d778c12170a6b5c3030e22102c35c89689acf059c0d14d638d0a04c41a34d61812e06946b0827504060d041a382ff0d0a0cdc657871b110135860d287530eb60cdc39182ff11020d143428cae9abb180c34f4cd399a61c826acc62304f5355e26f8d53937e030c38e470989c61c226a8d2a70da1353e10183429a9313ac26f900a98e32fbc4408c709a8f137c0784d438186390269ec3c9054534de5f18221185d332e2ad85368237332c07a41179756030459b40058236001408b4d338ab615ac2624cdf8402337a697c4df1ff934b625090da84c71ae413183d888bf0fac10986830685058e0b1845e9a53016c03b4d1f8ec60ad2667c0b1199d346e56380c115dd1c7638e872c9a2f035476d4d15a0f2068a686c1af060a4552683c221178d3416308866099c703346714d039dba01947f64cf78eb21c82679d24b001a4922064c663019133be01180d08a234aac16d43d5879e0f041ea851099d3137c0794ce5879e0f041a14ce3819600a2670c11f005119a61838668819303248f24cdf860a00a266bd1ef07fe278a669c7ab1355333e2c781ce9997023c0e74cc787b2096413d4cc1a25a3e140e64511a2ca14441ec4cbf8186217a08ac043022932ee021925899733b7c7388ffd01be3b6a659c0c103b1326659186d11945306606280c316a92ff65ea86d115ad2e9e0f081e300c6034a5cdc04508952b7e00f817e940f137c64384eb01323ff41488e74810b021424549c580be47324dfc0c303b126de19583d8936b04d40e749ab89b2495a310c2630c41265e20683d88233010c08c48c187da23024c4c15103ad260e2b584bc92d3170c4b3822f06fd259e34a86990b85252e1fd91d0879717e41e54155806e055247dc47323fd1176239845c90ff162c43f45f781ba17da478c3f3250d1dc61ef91ca8de3091c775415380ae054a017c02f0ee106a601a86f081f306a407c425d83f20972477c3e111211fb61f787ec8adf01842b748df8bd24c323cdc0370f35233602c8fd29197017483448c18b164652051c043014522e6122919e8ae7102482b41cb87ce072a199c3330ae501262f3804881af012c06b435d87d20d72451c487242d2286204827c912315f4985488f8b2a1672441c1cd260602da440c57b25ed1b462be86d090ff04d4436c6850a2d219e1f892ac90bf076483980f290af05240eb483785de1f82419c3fd22d9208624685790aad206e34292ae8ff30594206837c8fdb19fc36047e387d21e0e2048ad08efb0b4c16b808724e91c561f591c506851c3627180f08e1303c4379872703b11c1e2c781cc8da718cc0a046d1813207020e2c48d04b61b4205dc041038a02ec5dc457381fa199a2b7c47f112912de2f28295043107ce8c68739096d012602481f2890700dc2eb843888bb091c93343d180ba03ec0cd817e879711ac94786d28787017c305870c86e309a43db436f83a62cb2112c01d244d06762419326830306044b4810d13050606088810f12bd041e2e5920c80a3010c083403380a200ca0bcc04b0301039e14880e3896a02e2064c7ed0f0501460d680c901c60ab4028886103fa017c47791ad0e0d02860b681a280a303240d680e3055a039c02888f3014205e40ce88df044a367c23484651b4606dc6cd422580a223cc07380a102f206742ec80e32542061e11f8d8e81c7039c02888f3019202840d785690ac206c40c38179033a12242cd8225047e01ec0cb87e3106e01bc03891790052038c67042258ac215a42cd81971b4606bc0d887e3106e01bc03891790052338c071c0e31089061e02891eb01ce23cc064836f030e15a42b08a03044a12242cd436f81420f0c1e5841a844b363c1268e20830f017c0fe81af035606c40d692390ade01c401440e780a2028407391eb1bc1039e05081b1035a039c89e8ce681cf028402888f302f2376406480e70522330406d8de10bb215a42b092a109121c242cd87931405039e1e183cb08360bf2028c0c901420f541e581ad030e014402d805f05a2039c69b8db319ce365c07081d30552265a073c05101420f2c0c3805f00b6003406483c3082e0dc411281ad03a6) (ReplayFast.packedGroup 6 0x1f0c3348c1916c2304c6a3c25b13c70ffc4f14c1998321f0c04b83e117c60fa499483b7263609ec3ad86e31a8d4ca65aa9325812e355a7cdc4031aad3a3e2ff85c298331f0c60c84010629370e33e86b2977319f435f431584b63e6c04b83148627025c1f081a5062606ea3e1d325178d1e765868c21012e069417c8c2b04b61004995858d26521f0c3ce83111d1d1f0e200825b012e220418a880317723232189c31906261f0c13a4bb988021b2c33e8dc28f3b025c0d283dd0cd21c843ac827b0c461afc33e879d17724cb60888c8c97730c447ae479d80821e745dc532b8802096c04b81a507ba02e474783110da2321a188c3dd06214ca612d809707ba30ac2c681410d86188c13d875b0e46220433e8c8ca64f042c0888aaea64b2f8c1f48cf7881245e2448d2c719ee2242991c6230c4a050458e532188020ff460d531d812e0f840d28358a637188c312814118514c5e31186250282314298ac3e908350c561f081a50df61d5436b81bb062a09d26c6cac715de346c6c65311871a317a987ce731e6a21560208854a61b0fe43c543118e361c8419b87590621087e1bf821f055d0c461dc831104e9341668286b2a617100c4df4d538bca369a15ac5df0435094e201866918b6303410282f104a609e43298d5284a7100c17887530eae1d6c39387ff0e9e1b8c0eb814301ea1964129821f05691bde3a786f69b4f00f410d42b59b4e0e0a158c2b5076e0ac20dfc3df0af604440df520598b648146068edf040a3a3c9319042a61300ec09b498987f6262297bcab502164ba40dd4831809620c276bced706194ba638f876b06414a8e0a883652546075a970d2e1186a0e4454652e1871e0e2c54152b398be0e2c620517da2fa0c92624c1ad00ca473403481e50032159c62452af80224ab600c80729a3f30bc2008e75185e34dc68f8b98a50f0a8414e80430cd939d617482f1175538b6010801301691aae716900c8cd31aac94391770cd235fc2c6918509d6137c73a52a597f2025c586529999a623ba943c6ab20ce1aac334919f017119ce1f783b08cdf19cc2d2866e8273003409c5275868a011c1a1526b802e003405b52678806075a92dc03923ed493620181d8a497103c9254eb787da3ada925cddd019a01740ee523588c21e6a75bc1291d6e4512355cc95074e1aaa913c0b9230a39ca355cc950d5648661f19280a42f101c968520789be03d28ffd1ff17f1481660682eb17c547fe1758bc6a3fb07fc0fe82d2a3bb016c91851d18bca18da341c68f0d9519e618186830cf225a28e5c6b92549471e2c3843d0a2547162d8863682e705cc0b78028a37746b403482d0a3670bc41778ba2a35b0b5c16891ab8c0e4aaa8cfc58d1afd45e617b841ca24b161c8e34e0d801a034a355d12522f20fbc3348e0d05ea19fc35591771ce246148cac58d0d851aae33486ab22f219fc1f78da30fda12ee36184bb0171461674a8ae5013230128bdc00f00e5368e6d192f4a2f33254892c3a70d553a5604b8e949d6f449475b8340a24b0d042f483449def1bf407a46ab8d56419c77b508d8802031426c848d2249265e1818996985730ac61050678cfe4bd26c6c25b19ad353e08292b093c703044f18cb28e571cac38c81988e1326ac60246ab8cd242346a783ef0d561c245778ae505c21b0c2c680b9163a026c8bc47098d56353c84683ef0d86163458e866915ca026c57782e108021c24563840920cd30ae1708bf88d5730ac3558d4f07de423433486890d821b0c311858d1b1a2fe28bcc2f91ce11aae3348c2b05d2353c1f7908d0d121b0436186230aee16346c686ab1809419e17b84188d57026427186690d123024200870916861f8c534810d0d261c6c39087ff0fca1aaa384c0c10e113f4e05c8e78985719a45f480971a9e0fbc84686890d821b0c61586230aee16344408cd3185136361f0809705c2096c8338cf704f5353e6a78b2a9ac310043ae876f1b19353e64a8c2f07c6423433482e91a9e0c0c1a18345040604146068edf07c23f4a6a7cc2f05d20f8c846917904b631dc1fc809707c206946b0810503761c6c39083370eb20bfc6a78274a2f319a46064fd384b63f4c0dd516d871e0662846c67f1ded41e6925800d24b13bde77b8c94a0d3100415941758b2e05d40f247e189b21f82833c3e1110232626a3cc191a8d3f4e67b82749f0b09348464ef78cd23bae17b841e9dbf303404b8b2a9db715b42af85149c431c9c6594e0d9c1a0b841728ba29c1b2eac1758be88e2313643884da3867a4ac2503c7210df21c4606280f08cd3368c7068e210cd21c44503863305220b741d4867f161a321c271857d013203d476d8e750dea01f424285190df60414349471187d64ac419e87109db72a645868c8d190e043427180990d2638de89780f49c6315ec7184e2985e22f1a6cdc7cf1a9300e46cd4a078fda368a334cda31c1a38dc50386691b4619fc1ab8d488e2316448bb82910d8d19a65e38a990e2219a2503ca071c411c465e386b507d61c442b08e290065281e6d1867f06ae38343e28b0d05ba0fac50386c09c6f388470682fa9c6304340df4e2d84823fb2714c6230cfe1b1a710ce0d1b4638841ab8c87178e0bc427184eb1ff9388633f8da28a1b05a42864dcf98be373c54c4297852e073a706c3a71c1937be1f5832b1bdd0116225899f008a))) (q (q (ReplayFast.packedGroup 6 0x4b3c9298329174630345f78a6925c20bfc604810f0646492c5a1432387fa051c1914329a4a60f9c0d5866907ba12ec35a859125ea4b1417f866b0c461b5410292e10dc6023c0e7810506660ca41ec876d04b21d6413b46e38cd24b8410283128dab19ac35a83dd07ce06ac5df8a5717b60c041c6810f064a1db43ac92b122ee0ccc0478cc6897719a45f1820525c20c4c047809b231232aa191c72b03ad0c4e18982790eae1d6c3a786e304ae196497f43138c9a194c12b86f725fd0c461f391b30cd20bdc004922d2642347c97a8e3306222e8c5f48bef0daa2d0a188c311040a3f62188cbab1a8e2cda129d1b30cd2094c620866918b60fa45f58af9012e0bfc62a88810e421be490342538622045c8d9866904a61e741898b0d25660bf45fc92a518be08141808323191a19f42c486bf0c464b4c5288e7f020a02e425c851886470f7c08892e911010c4e08b83e905fe0c4c5728bef18120c041c5857b037e3064390866b0f561b0436186230b1a4614384431387d2101c35a8117236619a410283dd0e464c8c581803306020e2c1898e950b1a1b0c33583230eda1d6413b825907b2199c0088019262a0eac039431387160c041f482ff16464c8c1ee8205062609e452892d30eae043c3b58a3506460eac33584bb1d011c8e1ee8117040a0fa417f91b30cd2025c189862304f21d5c3ad876b0e460704638857706020e2c361866b06451e7608b86691656303464a8edf18ee0814180838b0f3a0eac73992631fb51e761ef92f684a7045c8d9866904a647a417e8bf9254a2abc102862d042e3f62166c3e907420edc166822f07050c4e1f481410d8202e47198e870ca613ac03d42538622045c3348c951dbe0e848f3841f077e0c4c18a825317310c563fc82bf25f50c4e5958ab502160e44987431185ee46cc33483111882304c5f58af918b60fa46bc8401262e4c7461a4311a3660bdc08b83110f3a0c4c1f48d7905fe4c8442a83ab1caa0e2c5f78b0318360c545b74e5587d2045c33492270282163496986c3208619ac1028e9890ab0bfc08b866925c204ec42a8ff686272fe41898c209af30fa4916479da3660bdc18881170f3a4c846bc8b0d17f2308462f81a507be096c1dd4d79822e19a420483e90fc6106417f92e10276215642a92d31af21b0c2c691850172395473f831f1d3935e63358e99040a3d049938aef07ba35e274ccae517de30241808c189af3081412d8d791e820eec9938b0290ab0504360918501721a9c74c864d1d2d1e76334840d240a2c345fc92a50f3a0e8c42a520587d248aa188c1170cd22cac6068c95185e06941ef825b08020c441dd9205074231da057c0af03914cce9818ce2a6630a4417c5301a2ee4c0c441924926014cbe21990daa657096c170908c8daf096c1ee86d680130f9c0045329871a0c9298dc66917d62d8498d8c12a64b4ac4981813ca637096c0ad4d2f89d634ba6a8cd51137d226e1f9889a92bb45941f9895a804f2574013931187e60f62943c5e50c6930661ef8c19037d4916010801b019d45fe9538770a2fb0e341b2513187ca479a0bacc2907fe2e3208bc117178e452c0ba435787e618cc9438356a0f34c4454c4e7586160dfa6e5c301064536365bd84c71921329e23f807494df0ff4341868f029649121b4c3fd14de0da2075ce73201603ac7fb45258d6214943594b27994e02645934d5995f2026462846818a2a145c340844682ab141c0aa4d17881e16dc2de864123f932662db85bd0c81009e2df802706192ff600f80110169278e4d58c8685570f7c0dd810b1569045e1558bc715ae19a45d983df166e045c92687290df62ff40ba83e50da62f8a386c2e90e19056e17489e282af0f7c0df8c98800f056c003815697ab043c5914a0787e61b4a155c2ab184205d45ea83f30da60aac1748669161a310464383df0132281c3684bd5992a0aae5f18d17177e19a45d983011756100456b83df034a10240ba83e50fc61b4c52b8bd517fa042c1c680990e361c8438f83370df21dac192866b0d86156473a84e31ac20aac0784d17881205d41f2922b17c62eac0ba82dd0cd22ecc56b83df07ca1b4c5ea8bfd0132281e2718a0685ff16248bf421f87720bfc10f4cd3891a13642674c19822245f2602c03901692f7e1f2841c82eb05d45d1485598822a64738810b10aa3cca0bac175178d18b62c6862c8623025c0d28310955f02e48ff8e70953f044472747c381862dea37ac67d0d590ede34c82cc82eb2b5c0ba8be3166e025c1f091b30f860edc06184df106e03c42bb86f522a21d546ac47c382ea46cc9928b3684f715f44d5417597c61f0c0ba809707c22f545fe857d0c4a334a0bac40707d22a7c3348bb307d21634361809707c205d444081bb02161f8c33e8aae82eb0fa42c686c30282188c04b83e10e421c7c37c87590ed609ec1dc866b080e1f8c33e8a5717b6137c085854301e20c945ef80bf071a05d45df47c397c630645f487c3168603041748c0515ca363417c8d16980b19a45f58ae507be461460286d109c644c26c6c3e90cd22fac2c686c323de1ca437d81bf0cfa3022615c3e90d8530666158c19184118b6316867b0d7d30ae60c87c3062730ac17c83131a36345a166c58d02821b0c313862d05990c4e61580971ce241e46e5431186220c4a18ac0c1062930663e182ef1b1a) (ReplayFast.packedGroup 6 0x59631186250282321a013cc210802059497d92fd017e324415986470eca3ebc26f835b0f1a14bc268400980ce03d41f4800920f6094c8a59321004e4afc8a5831505d20fa483d8a3507564b5c20f83c71c0e2444489822107160c0412b828305220aac06d82b10ec21d3c3b9825506c6184434686b085573a2c94e8ea6850743e494e909684af0eac1f4914b140e41ec4e286530c9a424c84a848909dd094e033800925b200241d58eea84a30f74180825b258e1d4c3ab87ff0eba1dac36582af06a60c92013c0670fc6002603383e901ea292c0048da305fe0942004c0f50012452c0338a0714960fa435a9241062606b4204895d083a1c5c12b825304420e9c17f870902760aac18886f30c5218bc141829107b2009c39586c30ab237a40f091cd01fe3b5c7ac472b835a1ad41ec86750d46312433385c31eb63d6472980ff0d1e181429d8b268de73d5c94e8f82862310241f486230c9a454436085590d4e37a48e68f5484af03d453a8066801346cc07a806714960e2418892f5258a4ac48bb8da30cd6188c082808f00121bcc923885504ae1e72379c3e9080e10746d192b125ea06ac35a83a106660f6417f82b9264a03ec0ee4257840a095a004d177011e4ac408292c50c464bd43358a4b1b460fa4004874d248e2154200875b0e5610148bc400985ee0022188c0f500ce292c1f492410de6102420e8a570e2e29a453a8253074e0bfc384831102760aac1028a5101b63af41628f4a94eb0e845254a698c464c8c312814103da2aa252bc0f500ce0fa467b924094970fa420f841b05ba0fdc2048405080e1d34920872b25ea4b1447892b122ee19ac3119247020a023c3ad867f10a91d6e12d830107ba3b9496381a70eae292c3b593288e471624289425787ba4b2a033c0671929049e2f0868a815f163c09380ae83c72c340f48b7a80cf03d412b914b00ce30bc17481e307561d6a0f1d14b185e0e2420483a118ee34dc39181e307562ad2391cc7706021c8a0f1c40114de32c42cb81e103c6050c05f836124220ac2033c0f504ae452c1f2841f08360b741fb8409080a2e6463b8c2f1a6e07a40608b2b098e0ac489b8cb10eca1d8c655872f100e138c6c581db0d96050c34683550a761ac477c8067212519a6342927684af19a41d5825701ea107c5cc81e916560f9c1944a35960607a45b7491396c207a457c491195ae07a459b431596aa07a457742578cd20eac18a866908124b44450841b083e0f9c16e8c0d18b63b7c63b8cb107fa1a3c5f1820507161b2c40188050eaa1d3c13c864d04ad220612d930c862b19a41cf907b083e0efc18a82f68cd303d4334875a90ab2d840f58a828f3b295c0f58b368eb72ad40f58b988e9b2d540f58a748e572dbc0f58a8c8e470e9c62d466981ea19a41f3800924960bda38bca5703da2b5a384ca8303da2be2379ca6903da2b92334cab503da2caa189caef03da29d2129cb0303da2a320bac0c10716340a0abc4e302ad045e10282f107220c4a07ac669022e2ecc178825318820f9462d86b5140e314427180f516c21c240d5859125ea05d4609825f080e0bcc92983d91af21bcc33380ad255905d620182f102e91c263348b6118a23564369914b18251b4e2018cb301821c8a07ac669140e31441f282ff18aa15e43f186d315062be46ac810d01ea44bc0de46d391e2002208bc253022e38a464a86d3140e23c469746f3839e292414d46e398422f1c1d689c51b9d1b4e1298a07190e138c7148b0d07be055e36880991c6d046e1fe8682822f045c0ab811b24e6094c1f282ff0cd2094699280191bb9046e12983e502ae48b408b800917c62e6468f8c7705e2101c1c59253156a47c4191872d020a043c37c8ccf195e32ac2c584e30235055e08b825307ca0bcc0ab83ab1e0223c48f38d1e82af094c08b88f102ad05d6060885e82af094c17982dd022e2f8c6178ab50722055c63b8d1f1a6e0c042048a6f226e32c4655859709c6078c6b080bf0de603ca0abc40104a60f941d08f01173203046fb411784a609440ab83e505fe49cc08b82f10cd204ec1558f3282af094c17983e504a21b4c17f86e30fc6045c178870902ae1c5c38d87210e4e1be407a84e302ea30a46598b8c8e4741cc386471782ae026438d8175185238845c64709822e0bc458e8aef158e346c271840110bd1bde2008cb28dc70f9417f82f30da619a409d82ab2262045c4e28d9b1e62393c636809915de088458144bb8cd63062155c2ab264e28d2155c10b17a9094608b82f104a60f9459586e3245a31dc1c584bb18ee0e2c17883e50cd22ad4085832317321024128825f09be0aac04791610777354c14d42ab9c6e0aaa128c10b18ee0ff41c5830107be06946178d37077629bc12c8cb10b2e358438d874d0376474c12846e39656045c178825307ca0bcc61791e71a3e31dc69b840906020e2c20d83ab156a042c5378cb10b2e07846b081430e2e45b236ad14719a512ee1d58ff686532f9c20d43119c664b4c36042cd811e45da129c2530cd20c446208bb318b60b3461a8329080e494c54192e109762d846a7832289770f9c925432985ee002498d42cd8cd20f9c5f58911122646cc1d0922d1e020bdc5b084031aae026c62882cd028633a2188c253236619a41888bc705fa2fe464a820525ea38cc7ec4311a36619a41f38311080e)) (q (ReplayFast.packedGroup 6 0x101c9298b19012e29a47368e81055a0e2c00491fb18d12ad6780841f07ca0bda4dac07d136a0d9a557c59324fd2aa618992de88330f8c3798418936b0f942c089b515a12a6678082ac951b00244bb443ba41e10ea541c05f23bd11c623891f68273006409c4a758b0249cc17b859d080e159492984c514d31cac44a4a5987ca46624dac4051369295e8f3869e946b0f8c379841a932f1a842ec89350bba18642fe8bd1132e2f5c51a89350b52295c52c895d17ba10cc2a08be1114244d459c858514d22b640f489bc94d340643128ba52036452c3214a578a8e15145ee8be1149715fc8d0495d8afe257251ac93517c5278e3128ba4936f488433749b5a26a1a7a4cbc5d90bba1864350893517a224d45f18581132e2f742a0913517c1265e2c0895d8a2624de2b1859c926b0fa436049138b0a073a488c57f227d22463b892a710ad215630b848a8fcf031c7e547c3818e335a14bc1ab1bde157c14b46938afa1a4a3ddce451971162e2c592ec81c70fcc071431187f60c423cec3e71e011e662bf888e8efb47f43be452d880614b235dc0530d751e2e0a18bbc8ec3108c3f3475b8d3614d23abc3e103811d4e0b692da8e9f0fdc1ec474d8752358a13fc11f04fd112e2f3844a8e57005c00680b2895312e4254471786f614d214bc3eb06720a5a384c56b0aba145a379c3c7077a0d0a00fc01f002202da371c5910d8d1b161f1922889eb0fb44da412589ea0492355c1ad132d09fe27c827e888717d422187990bce0d1a343c59122ee021c44146838bb6177c1a1462f933e0d0a182c0991571049618281248bc7179481e427f860a09fa2c4c6ab1fb513de1a3834507d60862277cd2d21e112be0208ce08953178c5cd44119dba402c06f8e72876f01841c1c03d00ed0d8e04d809715810cd619a89b686b708fc7ec431581322b6a170c35b062a0b845ce435b97ca2ea417589d086b326745a582e516610c9e12288cc85c30b7c17089b0864b005c56f431585ca0b7c4e043138032003409f431182a2076a167c58917710ace04f862511210abe3128a5085574bd43dd92c4850f08141768f408507079c085832284fb069c18083fd05c61b5c12d88030e521d7c36581d706be0aba135c5e124be18d212bc2051881071e93190d7038d095693683208203491408085c284a73c843268f2284a3016c8bd80d08463003c7064225833e078210ec00f001a03420e1d2af1b6505be01e8072819f007c00c80ce8203089401180ce81eb3d447b782411e85038e317867b0d81019e1fd92a2804f03146694009804e019c07192c522ee0a1c0d583f30d6a4bd4958810106660f640048c5f014e24d449b930301ea047401486290bc2164444d85c30386103c3e18d8d02d605ba0e1c009126e019c01380e3258a18a497a85e1126a164444d85c322ee0a1c0d583f30d6a4ac4080833307b203d43e28c4118be0c040539303023a00a4610841102c62f1c9598169192205be22a86970a7505a61fe868f0d06490c1b14101804e038c0339177014e002449a893726064ac407a811d00524b1431492f50bc216440b483a31136259c2e18231070503d600480f5247e009c03380e3258a45dc14381ab07e61ad497a92b102020ccc1ec840f18420ba4478867f0dc504060d586b5081a0f64184830305fe4c92071c00900ce009c5038c8709c60fcc07a86c503c62c340d280990afa038c62f83fd0202103c13e848d19221a0c40187870dfe12a4278862323da3232080c00901ea019c01386c503c62c3461082e907e6281c64380990afa038c62f83fd09c624d449b82ff191a04040b28c410d0e0ea433f87ed0d86188c314855b0ab205bc3418c9102ce13dc29b8d770a7105be40387e51a0905961ef825682030ff438d87ff0eba1a0c64892f9017e341c15840e3a5f6453405f8559231e188c4d5925119a5009e004806717f2038c1fa816522ee023c8ff92b1020a009c62f81010f8a31045288bc6820303d4033800923fe2fe407192f507ea0594958810522ee023c0138c5f02de0ccc96285e10b2206ac35a923f1532308420791cb0c720bfc33f84af264a310408090790602165c5378c9082df0ff433582510cfe3102013c06701c645dc04792f5256208740048bf907ea05949818935126e05bc3e28c4107ba009c0e192c517f247fc17e8bc7040a1f0c77384df249212d403d41c3a562047499992fa804f2fe48ff8c2105f2100412d92c7004e1d4c5bd875d01820aca0b7c06701ea038c0048935126e48fc206917725ea16441fa81ab0d6a0bfc33f9325003e00640b78309110637640ee83d9076e0b1c1c340e380122fe48ff806701ea1b140f18b0d254a06941f08253081e09f426f8c9101c6317c1fe868310061d543b481c307de31043c5830104aa09e41028bc684af15ec899425587c2188c312826b190e163435f866b0cfa4cb419341c3801203d40f186c504a6103c13e8c9100ce47fc95284df01c6317c1fe868310061e1c37d8bf9161a0f840b282ff191a15ec0e189e3022216348c08c4081c72fe497d80e3077e0fbc62082fd178e08141d187f9059e3a6c65d904e81c745342ac8bf9231e1b0c17e8bc70cfe310496982051cfe038c03d425380122fe458683e1034a4a9407a81e30d8a47fc0338c2105f2100412d802718be0d640b283bd04fa32441f788811881) (q (ReplayFast.packedGroup 6 0x11946f8822b1a750a2656b8007106200f415a821b0bca08541e6838300b6159c02e81e50ae2157c14584c50692119c70f8cf51a8a334425082891ad10d263a68df085532ae42fa400788c2001c03e422b879a0f5c1688d9d19d636e46af82a9048a0dba003c3cd0706016c2b3805d03ca017c00e8ad70d720f5c35b83d303f6001c6768da11a7e08ac70085df0fea170c1688dbd0bfa0aa41c38e0b06be273c0618b4884570e0c02e8ad71a7e017c6d0805b19da159c1e683d3045607941c4824706a20df44d780c3165d001e236800684572b5c230855f0ada1d343bd883d084222b2003c38300b6017402f804d15ae0d643fa8cf51b52351429782a7000e0ea46ed40078bf206141a8822b0e8e0d246b481d3000d14be6a28da919ea0f342b381e50d720f4c2b68e230c860bec30183a5070e389c29f8ddb0a5e0d4c40f89f48feb0e0c02f805b08c20f5c1e283cd0bbe4a8416d8ad105f50d661c1805b0ace017402f8ad70ada2b7c1ac85fd0bf614fc1d48dc90f17352c6d78de31c72090c297878a86b30f341eb82d10ace079467a8dc51b52351415487f5074a35a40e983588feb35146d483cd07a61fd46ed4adf879a0f5c1c1805b00be0b4400e86b90d6e07ec2e185df042637148b482e0870711841c1481b903620f256bc461076d2b1e1eb83c5042a086c2f282a0958306d46b44ab98ae2157c0bc820909852aa63f48db88513036c1444a5983f6177c52c4a998cba37224bfc04712fd29d632e8dcc94b31ae435b842d1d1d26de1628646936b1fa46ef4997894248323f4c6b90d6a0a348e8477b88da37520f1c1e314051d3623684731bd5153e0ca854e8e77375402c8d988e2b369402c8dfc8d7f1ae435b81fb085617ac2e146538b9617246fd45d9907a139c4cf45a980be0e0a276c5e7122110663128a14817702ec20c43ef87de160c8c044e18b2a10240f040078a52001a21dc5d708750f2e11f83ca8983017401d87e8883317f430d431b8a122ec212bc4910985082614580d6822b0a2c08a41758bf2488a035c17500d60bf40ba825701c62f22035c31b0bfa1a8435285c50c32177c2ec85dd02ea02ec12b84190ef61ce41048fe70d36367c0358bb7136a05d412b86a10d4a171430c85df0bb2177405d84190ef61ce41048fe70d362edc18d85fd1b3e01ac2d4874d0982190487c44c186a240fc27690a8863717f435086a50b8a18642ef85d90bba05d405d825708321dec39c82091fce1a6c6cf806b0b521c544cb42098412195432989b72182411418d86be8413082423290e920da13b488d4209a1be42f4832910b0636082417789b08833095c05d85dd0bb2177c35286a10832130427090df20ca442c18d8397032e4062270c46521d241b4270911a8983106412b80bb0bba17642ef86190b8a1a9435086550ca626dc82290c106361afc260873a8d7f411410582091d2209a435f49b788ca411c27090ca936b437c7e18351213d265e32a8641217d1d363a68fbb1fa213b47d1474d8caa1d3432947158caa194c5db871506a21d367d884e11f311c56320908e8d7f29a403e92c525ca2ed22eac18500f913b601b85d489c300dc282831b136e1752260c7eb0cde151c1cb44198c3217f422d425784ae106426080bb02ea177435082fb05fa097c64a895d136a323c621838b18c21a6c2a08c92898302ec0ba85dd0bb21a942708c8909da1304502803909ca1bbc86d846521c913b60ba80bb0bba18642d486a50d4217f44cb86bf191e257427646bf8d7e119428290ea8d7f190487044e1817605d42ee86190d4a1a8424a84e909c2296486d8c8f08ca1464872803b0ddd106612b80bb02ea17742ec86a508321afc329441984ae05d420c86bf85e2281220cc257017605d42ee85d90bbe1a94350841917f61c54621838b18c21a6c6498541191e257464a44198bbe177405d817504ae106462182050716411463084650d363f9c82344198d4a1a842ef86f319ca0d1c12b80bb02ea17742ec861900761afc03c874d0336323c53a8c890832325253ac625086642f235fc05b00c2017402f82d11be6308c6308221211611948444653a15a194c23286bf215d194e85a865321612966270932e936b186403e85d90bbe1a94350834707d64b94096819b054601dc20c8d48932f186463e46c1806e083a35fc0612379095e05d81750bba17642ef86a10fda0b3c071862d0d7e160c5fc8c8d04ae1894643425784ae10cc643425784ae419205dc1750bb2177c30c86a119022f0496287ed059e038c360862d160a30e463d8bf318f20444102809f0c4a3d2405d8e8688e3160489a44198d4a1a842ef86f30c3216ac2fe8581226a11c46f9869e82eb106435086a50c32177c2ec85dd132e05d449a8a59143e28844da84190d421a9430c85df0bb217744cb8175126a257451a9135143627ac2c2858113222854088843315523daa52cc5411442257450d49b588321a8435286190bbe17642ee899702ea24d4510895d146a286c4f585410716287c34d89f888e30dec2384419801217f42d586190bb2177420c85a1136a29d427444198c3201f20bac935141a0bc40ba8a59083230046258205209a410c3128391192e2a8c53a8ca082eb01f449a8a351896283455c8c0107ca0bcc54c8f0123ce309c5c3817518d12ae649a8a3518962834134820505ee) (ReplayFast.packedGroup 6 0x33642b885670abe15b4824826902a633f406f80810149054e01e82b5000e0f141e9870500b636bc0b785f900b24a5c0a98e391a961a94701435f83520d241b6864f1c55032618780c8844b08946f886b90ef237e21acc6b90d6a1794146863c863b00f402d848b00ed08960d48ded0452159c1e684c91bf233ac0ac8d9d048e09146e98db9007a1f3411288d6845306a411483490d721ad418e92871be90c760d482291bda0c743278df0863b177c11486b90d6e07ec6fc85fb1c3a170a114c1a90692001c35c86b703f60c741ac85df045212641af8bca84530d642ef8229020a06a400384bf1db61adc35a868b0d421a9c1878e1b1bae141c00044bf820a157c35a856d0a361b6a1acc31d045204140d483490abe1ad42b683590bd2146c25f864f0db738642858bdc897f383c71284990a162f4a1acc31d03520d2435a83591c1e12645eb4359863a193c18e85cf0352001c25f8119199a0d6432944bf863a06a41c1c6511b810c760d483490d721ad418e92871c250c7611481050352113400386b90d6e07ec76d83830bd2141c5e688e506390e0e11481051db606a4226800707061844245850717990e0e11481051db606a41a4844d000e0e0c36d850b179a122c1b684be870704141e2855f011e126c0e78bd315a6142c088810d1c4a2ebc52983a907050d668c687db012108a62af856d0452292428983588db738bc0288cda86bf238c1af435986b208a40d48a491c321ad42828bdc8ca700c44cb436d8d721ad49434359845229240d483490d721ad41b6849906b2177c31a84bf8bbe1ae435b81fb1c5e1d042e185fb1c55105e2648cf886b306a422680070d6a0d621c1cde511c61ae435b83cd07a607ec2ef85c30c0217f41bf8db11c760d4c5dd436d83520d2447180071796113435c86b703f6122c2ef835e845306a422680070d6a07ec11485df06b3122c5e84229889a1ae435b85670ada08a429a8d270a4e239c5e7831d90aa170a114c6b922e6348a0d4c0070d6e1ad41b681a90be20c742f48a491db61a2c19d83590b9647d41c987d91a221924905846b1a020e0c693837b1a120164114822702ea0d2c153851f2516348a1c1c44d0d721adc2b3856d0d1a149c1c1853511ce342490d8d2286b30c742f486b70d6a292476d868b06760f14003836d1a26374c0ca830f035217c42af912d06b237d494687dd239e0e5a1accd5f078a0f3402887e90db6331218ec1a90be20db4003865306b237ec30a87d9241611ac69d831d0a12105c689431d9bf615b42af8513078a0f4c01e84171a26390c18e8dd286b315b42af8513035217c41b6800706b200f425f873b0f961f641c9920b08d6390c680473b8be21cea1acc3590d651cee1c98d2483530db41ac844d0ace157c2b68df10e76144c712850503521d1c20b85371a8a14a45ec47479bb638941e283d31a3a0c761a2831d17611cee1ac86b70d6a17a45248edb0d160cec3a3436d86b20db452484210e8e1d3439d8d11048e093c6848d0f23d6348a3a6c35906da292421087471ba6091c127878b1b391cee003835906da29242f484210e8e17c476d878f0a0e1e44905846b0ef61cec3a68d99048a19344da8db48e77113435c86b70ace15b429a8de70a4e4a5c4a9873b2436378a3bdc35906da292421087470e97065447d47479db637c468e85070e8d00060ca852700023a0a3a3c3c50ace0f342af841b0b3a32321b6c359000e157c2b685130e8e37c471285d30352376c1b68d45082e34740ca906e882f01740cd816e86db376c282844d078a159c1e6856d028614a429f85370bf236a471191eb082e322a0d4c5d3000e12fc68e81a90f2e46dc3e38d450a520db23a3c56d0abe144c01e80070be2194c3a38dfb0ef611ac6a68e430e8e1d2a3bdc0070f3e46340d48d25097e1d2e6f28247049e36c46e691eb1c691d1e2b6855f0a2611342b387470e961dec0a185290a6e1f5c3fa865b0d6a36e42828cac8feb001c2f8846b0f4646dc294856d0abe144c3f484bf0c9a37d41b68d208faf001c2f8856d089a159c0a185370d6e0f341e9837d0d3e180c3eb82471bc51f5e6cc8d9d0a0a14fa3bdc74b0e8e15b42af8513007a0f141e9877b0fae1fd402e881f1b32093c6ca80731aaa066c1a2912d1a12085418e828b15ea06d465e481f80ba00f42b883c50abe0f4c12382451ba636d43f48ddf00e6356c0cd83451a2244b410a828b098a330c25081b516351fd669882471a711f5e35c87c722e6352a3e3c03d1c851dee28285091a7636746898247033625fc6e947478e8e1d2e1ac86a88e8f17c4003843706f61d1c235874a8e8f10dc00387a3236e1d343bd87c70a0a1d1a3e3cdd31bea093c554477b8be219443bd85050f1737e48f58db88ef73b2429f818d1ab51d361bd84370e9734e41278d3523d6352a3a3c5290a9114fe0c78ec88a5f0d2c28f83d0897f00f419c81a1097b4abc09e43878c921f64048438380b21f5a1b7c2c11c29011e02387c686b300f424482b500fa01dc026805d030a159c22685df2542001c2b680bb0e960ea4274853f06b21e2c95e8dd086bf185c2e143598ae2157c3f4811509890d262b8855f097e014425e42898abe15b4436422ba48222144bb400795ae00f400382b5106208ac3a68e008457001c418803d056a0f341c1805b0ace01740f2805f0512)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcee66987b10e3500562d0801509120cec00a4345911e0ab2129cf731b7e438a05ac48d09b214b2011c6551ce100762c98534802b0d6400a8921002a24f42dd842b085a122c2da86410b06139c00a801d004616742c9859501a220b44938933116e12340d380c3068a3c64669892d0a421cd200ac4170b5a16fc00a85950812167420d85830afe0f8c217401586da007400a802304a6160c2c283d3016a0344469894f1152026406181e91c8110be34586b287a7094c2c1884a84a7105c2da85bf0b3a164c12983d31095094e2ce84170b2616d42df825307a70fa41e94253804600741b680d11c3a16ec2d6863504a50f4e52b86b084a7234c061825286db16841ac858107a6139c2ce842f0b2a0db2217c3590ae622f415680c31c3a3b8220bc3ab003a005403943d389ce20ba1e6c5930a6d0f162048d8487070e94362436f880e484a1b6c01d19dd0d7e2ca8b3c86b3005400e846100ed0d1633e8344869300dc21d4345885610bc391433b8b5a16d430d431d881e078215ac3e3083906463928820800b06d40c880048553187430f82d6852f169c98f428980be14720e7c4a90092073a114c49b0db908962e78652835306a47c6852b204906a629485271f2904c60988f370a0a3cf2098c5090a0e4072081c4c91dc5011e1258043049a42c2021d0ef0492433a018c0370871001e2c18c2a80031adc35c8007006210ac2f586bf0086040c0238dd7000213f44cf8ab91b820a2470781312436385a098c53d1b4a093c6fe92c31c36180c70b40018206010c0238dd700621afc2f68831061e001c2b383cd07a615b40988e0f14b217f43008dfd1c3614d41bf853f000235041e88d188263040c02180471bae00c435f80070262292468c81951c2e181430386031bfa1c547418e1a8263040c02180310d7e20c4187800702623862023c043020600c4418830f0d7e17ac003833b008e386468c85090352383c098c5c91c2e181430386031bfa1c540988e1a835300c4418833b0bd6011c2af856d0a2e20f430b86be820700c4418855f0ada121440d807c80f3121441e404380f200c402186bf0c06040c71581791531010e02181a900f2184411280308087010c0d4420988f611620d4c07909aa00c42f5842b0d721adc4cf8ab90352486c54c41a989aa00c44cf8ab900f22a6401885eb0d7e180c26a899f157201e430881a9052e08a452480470d5d06a601885eb0a7a1afc30184d5133e2ae403c8831061e001c0d48208852f00c42f5853d09aa267c55c8079000e142453a81a9884219746de8db51b2a06a46e842298cba343a104ca750b9219746de8d951ba20164098c663252e48cc3384079820600c435f88310bd6035c2b383cd0abe15b415a8079090e387c700805119a204c42108047052e389428b8d1d0a12388c3018e270a6a149c5608b20826300c403c84870206387c0bc8dc5056a380435f85eb0856001c35c86b71bb60d246d4921b1c4501e615a84d500621afc418804b107a0aa418e8209068a04c403c805b06be08a21a2c3c507a61a141a2434984864b0c71386031c450c76018883d0bea17ac2b680c988420322104ce010bf63822081c03101ae188c1eb83c504120a8418e810306bd0c7601880d70c460f5c1e2820905420c741148103806220c4025842b07a615b40fd8102863b382415ac03108f60eda081c05b010e48c403991c902c612bc0814289806220c4243883d00fa04c41444229899233fa104c4d500620aa424384d50ace157c2cd80311062082426a8ab9133e13d435f804b000e0f142b383cd07a6010c33491d90d321a5c0b792e30386016c0f2822b1ab634ac6b487d31aa908968ec88308353091c96140c9808e41d2021c0310bd6012c2af856d10e100c6018804314b21ae411240318062010c0648e010352193c70240c9819206a435c880d1c5506a601884d506920db2064c42d006213541a486b90d6e157c2b681fb019237c471184990c0a170c2f48e250a26141426a85670abe166c65140c98c9e00c602180c9006206a40a98e008353177c52c81a880630324326804302a637ac7028e090bc609a40288cc9006208a470085cb0fd236f4003836d092a041c3ca918d0dd21f6c9898ced02b236841228ef0845317940d442258ef238220d4c489254238220a9c47f076d03260218dfd06de10b435c86b703f6170c3028e16808706a41a48229044a054c15a8e0f082e3864064831d06b23334021821906df45bc70b435983520d24114822502a60ad470784171c32032418e8e130d720d6486b83391bae091c1278da51b820dbc70b4359894238642af86b50ada346428d850b1949032600380510bca0d646e0824f048a375c6d2803d086e011c5638e1b0192346218ec1530352384c15a8e0f063a33341458382863b054c0d48e1304d2089415a8e0f0b96113400380310942194c3ca86e9063a33c404080a501b6359220bc6b9097e370470b836f1b4a091c20b44bf849e105e2108dd6856b054c0d48e170d721de20a9c6b902a61de40a981a906920db420b8e1f056a195c6e242b5936e0ad220bc1a906920db4226864f063a105a1afc6b907ae0f3432086470c0e0b4215ac4c919e9054e0d4822506920db4715835f1c46054c32b8dc882a7177c1b68e2b0932173c003811919b200c432987910f2a482c37485df0232) (ReplayFast.packedGroup 6 0x94e009801b00ed07360128846833b15fc2798453227d019e347806680ab1a3c35740258b06008402a83f5258a4bcc012888f0b42073425a888311e249cc459892907ea160c89a81fd003600840688883193223c416a9273105224bc49180b511f1009602a92f3004a4c9206cc1a70e2901560ce8013004a015409b837d01b20de428c88690216079c129428387220a0a129c2531072393c04b809911ea281c4a2451987be1464129811103a21ad400d8021102207a40df871b0e4e034432580c307e61afc71e451983ce38c42a1871b0e4e1462325c1ff0402030c4df8cdd0e9d14662c19135261620fa06cc5830cfa145c06c809486f3015442685830db6225c2a19135113903661bc80d886fb01542c191350b3a1b6c2ca88511186150c4634379859e19f4258851884a7004c01080b3140e38b206cc5bd0b5e0bfc16783f30c7101562c1888f06fa1ad40ff82010b3a15a41298379074630cc06c840b0e760f6441483f300a903662de85b70036008447c864b01b2031c78543798b0644d44478741075624bc2c19135111e1d041d585b70b821a7c012801b0306094c00d8583226a16dc8d187350351094e2c1888f033a0df489a85a1003616dc8d18707118e21e40c28013004a07ec1de82ff0d86463c461813f02221d1c1d181a31eda3d0c1bc81b70a4e113c1294747918e16dc0fe85c103f622c43a0869f0d1e1a9c7a68f811eb60904455437d87120df438388b30b06101489a87408e0f4b5c459437d8e0e1cec2c186b503fe08042ce85a125ae15a41ec83f306f91d062db8013003600942e081830d3e068c37a813e86fb006c01080d10b7a16dc0fe801303fe07ec03b84890c820bf490482db10320b841be473ba5ae1cd2383c3890026006c01283bd05fe04fc93d85a10346060c1bc91e70d6212241b38a070e0e1cd644581e910511c1e1de91e700aa20a205ac579016915d60b687f2833b15d41c48583002644d42d08707059e19f44ae819d0d651c1e2c1859d0b2a22bc0d385a109aa243c48684f10e0e0fd496281cd0c46023c25a890b0af21c5624688128e0f1c1c009801b004a04fc0d1818318662412383c8af0026006c012885b02f604f4992926103ce221a2bac57510b649ec48786db0a86243236dc5830026009433e92f3026e17b231bc583111d15d62c18575111e22ba2bac583226a15d41d589048aeb15d417f890d034e07442d086b50b6e07fc00d82010042243c2788541120e139c8d180d1104a242c0618579091a339c78386ff07b214a439483f703b515d61f4890486b7139c2d040b783561ad41fa916480ab015405b835b074223b21adc8d5073e004c01080b306b623b205bc05503fe080405b8575196e32d446d840507b20fa447445758026008405980b70e760d6c46d437d91b249148a488aa86b7101477440b78e7601540fe801304020084175839f016602dc2c7835b05fa101483b870f06f90d6e1ad8714873f07f40fd8e6d1cde08fc73940558b7a16bc0fd808f00aa1c1c04d85750db60e7c8bb83e705ea18dc2084575881616f42db81fd03fe006c010873501a215d239ac7070136015468b82fd0db60f9c1cf470780aa2352208c2711fca09b4800427184e609c47ec439f811e1b6c38388e081bf0ef41be405581be0d2c3a382eb073e015438a439f88220e7c0fe8013003608043a0441188220e7e39a839f05f91d1e009801b0e8e10443a680728ef310548b2474d873e23b23a3c1fd0026006c100873b0e831fe4039473b87461cd60098723803601ca02ac1fd1fd607ec7ec81fd2412004c00d8e4300ee01cc3778a671f1211840d08ffb1ff201542948f330bae1d8238ac1fd03f63f6c7f6823d1fed037e0fe8013003608041c480730ff2004c00d81fb03fa01dc04780210e2a004c00d81fd00ee008411f824d1fe612247f880df01a23b621adc1fd03f60d6c7f547159fae091c7f1848900f6034481d4411811e07f4009801b03f600842c480770912034420846db91aa025c43e46bf909a025c42c46af860245f220cc4d724f10b4620c89ca828b0b5c0a282d08d33103c82b433b86761b4233cc4dd09a3113c2684015881e005205ac1a7016919c61f38585210219c4896417189f205c429c467189c2181c2b945d18a2e17442894663811e1c4a00ac59520ae00540f042958fce47ba142c285052a0f62329c009108118f6038806f0051181e0438041002918162c1859507ea44b4840930320ae0784043801481c70fcc44d80e3231e18a429e40318bae141c01841b98b2606e22f6cf9f2251005600a8fe08bc7005466f4173802a05ca0b1c01502c5170e00a86788b7f005467143d5802a0f522ddc0151ad516d600a877c828b00540a245ad802a219a2cdc01512d115c600a8966825f0054097456d802a41622afc015245d14f600a85c28053005401441f381f6066c01d81f28a5b12c483e451d8c02367a28dc3cf07820d0213cc20504f11426008926881e70bc407943998732475a27ac3e11c6112fe2018856895f0bac42f44a9880632fa20bceef082e0924125823d2129105e20b823f1f0910ee244807686530ca420f442da5ae0eac96e442b80020a6a20bd087048242ca1b7c49b093239e2159c3e10565011e179836e8087011c02143d389ae495a1b6c3e308120ec21acc3a71511005600a80091089)) (q (ReplayFast.packedGroup 6 0xbc812806103ee407c016902b231a080c813916b112a39f2041c1f7203e172c77840318b7218e2017c1f1200a07dc80f8037005a40ac1208d71005e409c4d9803102ea020c3a188cd054e0bdc0818370810700dc2e5918d0e72041c24187b7091a15e427881891dee155a018c03704821e7c3d3873906d61edc91288cc805f00b4815824109be26ca016c02d1e7e00bc0d0807d005a3cfc01d802f03421f347718489090208f2017c02d1e7e020c7f481ef005e3fd40fb901f202608fc0188481204a0f2c0f98f948063020c7f4802f1fea404c11f802d1e7e07bc26086eb1f2900b60178ff501063fa40f781f7203e00c4809823f005900c60f780831fd207dc80f80310f2e1fac28386a720620c7c3374083810617ec81740838226409401e81ef005e3fd40fb901f23c6122481380830faa108479f903123ca1e449058175099206a4771819f0f99020e8f18113204a07bc0178ff503ee407c80980830a3e14ec0ba87a3236e04543028f3e822b141c2a740838912020c79f9013032a409c0178ff5022a4014121841f0b422f1a08ac1f7203e141c01a81ef022a23cc1b790708107404c0178ff5022640942fc90490bbe0fac0f781f7203e35d452490310a0a14fc7ca83d11196020c35541ef83ee407c230846518fa4092081c73d238210d43cd402f83ee407c0818f3f006a18046b981ef1b3e3fa41148e7d044e09bc1058ee31cfa409c0fb901f093609b498986e90f2a11bc017426f83ee407c2448d8700161284139848903ee407c03e93190746176c80990310632142c1a4422983ee407c6b981ef1fd2175c02f86d90c02367c205834b02063cfc01c838104521c140ac82c70b6a1bbc8fb8073204a11840af8f9500ae09ba1c0c489112908a6771805f204e08a41c0929f20490e067ca804f03ee407c6b981ef1fd2175c3008d9f0696040c79f844d08c609be0d48760845300e40fb901f1ae607bc7f486011b3e017c0818f3f0e16404c816902508c600b4124820b8db64012081c20b020612241444103a04e082c1448481204a089c081420b8c0a017c36c86011b3e102c6b981ef1fd200ec80981fd03ee407c1c083090052082c23084890902409c81284c91dc61c1404390051cfa0924114420b807647da0fbc1f704de40aa0fbc20b090a409c32e90050e1e082c0fb87a50fbe18347f485cd08c2090477841f78416118424b90250be21b040fb460d84161214813864f0cba002c0bc9004892f11e423d902b041707dc40a86110d5107de0fb8fe90a5e4094137902b0be2082c2e68497200a3cfc30690130cbe1e943ef861504821c3a32fc26f205617c401f846b1c863e52306c24d0fed14be01f847b22ad127e9428ff4841709bc815846d08ea082c81241f784de40ac0fb846d08ea40940a9902683ef07dc812815308f6127a0fbc497200a23cc005826f205607dc3279026893f125c80288f3007e17ac10d8119107a17d42c384c30d0a1c220fbc26f205617c42f58497200a046473e803f1e7e121469485a900ee3b8c7fa805d03ee1aec7ca449784de196c815426f8bba121c950902e847b40942649026844f056481741f183e240940308227204e197494f902a844f07c410190248417409c101c653205d07c610181f108ca407a0f8c20303e211a481341f183e217e402c823d036e20740058e7d0416125c39b420383e217e402c823d05ba080c32f90270912127c80f81b7103a002c14f8e7d04de082c4e187370c920ba4113449f83e2197c8138489089a08f439a852f070a404a24bc649044e49bc81741f1a0561cec11e8d710cbe409c0f8860d0e6e1cf432886492416470400588b902ea06dc80f86dd0906127c24b841909e23c9239dc46d205507c6815846d1cfa173411e92710c9207c445c8ee28a5f07cc0168f3e83e717e402c81f30e861e7c978852f02e91cd611e87238a7606a45e746e388c2407c37190250e0e1c3e36d8ff48e0f17c412082471fd2404c01e88f30842390c00590311f2a14142358ec90f3e062c8c68f3f044a0ce473e828b10e51b8e23f90270db63fd41208fe911e6193c00546dba3d640ba048c5f101220e4c3ec8f3f24161b06302846b1f291afe1fa86e282ff0044006817e8adb057c2b64043808601ea2e1c39d0b850a1600082848d5f06b46c943c380020f0a2bac3a30ae9181601d870e82e3165c0b840b7816e18121ccc405073119a62eb86c087ab0f241ea41ef800207ba2efc5df1b4d188631586208ca711fc3c4464b800236421dac0011af9087e1da821e8b37102c2cd463587ba22022e1c40b0b8516ee2008d808b170e742dd433580020cd21ebc3a90cd10f561eb83d48a331ad4988445387da24e422983ed0812101c48088cf248a211c0608ee088a710ec2de85b7247910ee49c83ed87da194a208c3df0da10fb61f7802484bb031c26b8f1e84470fac1a042018442088c12e41ff83fe08046b68d6f07b109c62088e7904df09c4736826f1ce10df604b81ba86f30fb448941cd818e131a012c013004a1c8a068c5bd0b5e07fc0fd8e2d0c6a0a8a012c0d10756009449c40d186f2073401280d10b4200942d78013003617042bf868b08761aca068c01b0042223c0688c99114a233c06181e91dc10de62c2859d0ac644d42d080250b6e16bc00d85c104a608dc244858b0d161acc35483a30d3d) (ReplayFast.packedGroup 6 0x224c3fd893e850b076418f8285113e0dc42bc894912b20dde3fd85a086e30c7c18881f111920d260d38370850b0a140ec8425084e06942bd82450f66132a188c1d9063e076c48f854112610b1e21484270ea107660ec82c712562234979893a858f0764163859503e244a444c42c7862207640ed82c71176231443d81cb07250b1e0ed83490b4213541bb858507ce072c92991e7058e25021bbc1d911324b2445343498b42135418881db0806109421384cb069221ac964887686931ee439888570a8a0ab2188c1d9063e227c4a892f312b1076618883850b4213541a481db06ee250446281d90b064b5c61982c7880e0b1a0ecc34903b216821bbd2c903b3234420184d5109207a40ec43498b2a1684894888f09aa160441d8377128d0c461c2831f03b60c441a4894086230c7c0ed92c9225216541cf85a109aa212420181e906210e7e46488bb07271514429438592560c7c49881db123e10942138799116a100c49d867d09b6132c3dc86e10e62201c1c0811b0d96217448a868d07461ab21c0c1e710ad0dde2be84230852109c0d2809907010c7e2c98b3d0b260c7c1b881a50b3a160c4534371884a109c12287b306e104be0978029088214521b7c581111d0d261a485470a8a25421a4c86b0a8221ba188c1d911a100561f88713014e44b4056801483b3030c0ec42c7884e246c47f80c7129644d44a842738b0616720edc1db0c6e09cc42441db84e6076c40b427384e61682144c5830b3d09ce0ed84d509ce09cc2c182c706ba188c31b88bf051206941bb42898622108c2128427230e023c14484a68623076c447887a858f076c2128427124a22d426587b3058e15f41af888c858f1e1c2118427048a12940d2808f22ee2232139c93b129a108c212842711a215cc13980bf0afa026425287a90f621332144d251099509ce0f888a683b3109421391b103b1076e13984030692160c21284270b4213542738835018613343dc873103b644d414442738b420d241638423084e1354415835d062209cc31187b30af21e1c25142c7892a0d242c181a7084a109c1b780c3099a1ecc3dc8787048a1cc42be8579249a07ac1c29135058d0e1642e892b258222321c0c80f09490dde21484270afa0264409437588521094347853083af1cc40eb43498b420d24212842709aa212406184cd0f721cc49264371850a132a1a4c34903d621221b7c4d709be20d21b5c58123510d2643b83490b42139c4a6857d0af2229c4aa81cb12750d260d38429084a109c3c286e10b42135426680c310910c7e2bb859c8623109421384ca858f108c1ae83e90c46129c0479083113e213c188907b11110a264a689490622052448c886518662492142c4d50b4109ce42492c9107509be1f1921e84db0264129c6f701820ba438e4245884e10a437f423d87ea16449804239871a0c0425d422987ea1a1a113c3a7259204ea112c52b0a4e3ed210cc2650119082e12f82da84070f1c8b341ff8a4e408a0fecfb50a4e3efa0fdc1fb03fa28b40888a9c83fb042c0878b1283f72bc453d810d188907de2fe806b2631004e009860683e7004c31e40e38026038a00ac013002907c6009867082e7004c0b941638026058a0f7c0130b85062600985be830f004c2c541758026166a0a9c0130ae104be009812e822b004c2d64107802614f2014c01300510096142821880270fb44ad843b004a004c20f843a820716148c5410188122f7a068c0c70043096c834401b8d86163431c401387da24e41f6895b01a2040c1f685b700261704010801b114a07b40f48875119e2284204857323f6255c48e810105e60b1447b80b3012e1a7c3478eb882034a2417b401b87da23a408185bd0b6e16bc0fe85c107ce006c4808643020e1014204891d0202233c11080c11df9041e1f688e9004a041a00dc3e70b0a004c00d802105e633041ad807681a3008406883e70b0a04541798cc106b6094a08ac5bd0b6e190c22981fe81a30fb4452810300260084474825301a223dc05982f7012e101c65a8cb70ef20e7a068c10307da16f42db801b00420f9417980d11202139c32280d3249d00961d38024820f16f42db81fd03f6190c08391651bc2061c6d641078c96378c11f8dae82070fb442340f794fe1c5a051c58d0d8d024610885e2809f0ddc1ba83d8805f03dc02786cc805b00b481581f7203e11cc0174083803e4c92017c02f005a40ac0fb901f205e024481386530105024601686592055020e0489024805f00bc005902f005a40ac041900501463fd412088f31fd1028e04191eb2009020e016902b1ae635d4122824b049e3fd47f49013007a12dc11c402f805a40ac0fb901f005e4014122824b049e3fd47f49013010639f42fb82271dc5020e6b98d75014608e4817402f805e07dc01686e3205500be017802d2056020c81285f103ee407c39184c107263cfa017c02f1fea00b481581031fd2093480982891e7e020c81285f103ee407c3c78791241611ac1c28f94820700bc2d48ff48107127c017c02f1fd200b48158083048a40140fb901f076e1c1c81240838106002c016902b005e3fa4479865b2009020e0178fe9007a00b481581f7203e19443279005204e054c03e8d29204a26cc03b8ee3010646341128e7d051649ac3958d890429020e3a180c5119900be016902b048200bc3ed8082805f))) (q (q (ReplayFast.packedGroup 6 0x184653434984420d8218fc16100510ac6158806301a2022693988f1085900c6660808907b20ccc7d286bf0b5600c2158c0d100c60fa483392b1039f4b246ee8019001a04f20bfc03b09790346034817f0562034458581e916f10346034831f00c605fc15880d116f207ac54b92c1191645dc047930307ea160c97a867b258a16841bb86232552073c26a9249190a15e406180d909fe3c4a18fc17f00c645dc053913701a24ac4158806916f207ac54b811d03e60d9a188c6fb02c90b3616786f50c4e054a158c0630c6e03420bfc2cd16160ac4068806300d2281c0bf8bf7012e18dc7cd8b78859b0ac4068806300d20d7c5038b7902fe100c1668d5685d70fcc17f40b7881e02da158c069190a0ac45bc82d981861b5498542b1856201a464280d100c6103c05b8b0b0afa02642c183ef187e104439087ab1356188c312918f07e62fda158cc1f00d20ac464280d126560314013908d17ee1ee41d986fd06761c443318b0a815b02b401442af8c161a7a0bfc2ef17ed018e15782dd00c649cc157817f00d10ac61748c1e855f32c41588c0b00c601a416c8b29012e324c1578b9703d23e6a157c2eb185a025c8fd8c750b2a101c447912925a216046568be118b232a408882ae85d70f840d2825b05d62e5c0f4815a85d7100412d84090ae647ec05f8c751f2e0c049688c5885b332c41588c0b00c601a48a98c59192607c41f38b9705b22e1461642d98806069c1ee825b01823e5c180907b18e90ac60318c9307ca2e14034806319260f9461682d916520b945cb81e901821bdc396907b0ec62f8463a822105610b961f2878285b301a40318cb1192630b41f281f1226e2e5c65480c108321ee43b3907b17c216ec1108c7483830f7c0e042c78b561f4215ac05d03050a1e35681f70d6508d66a49230843f07a46a8421585e60e0a100c3ab0f2507665808af707162b52094c0c3018a2d4a080c1290345018e034806305de0ba46498c0b229630b2031cc9300d2034455981d900c604041008b9708060d6c64f84e5197d080655981d90b0216540f88573165202fc26f859f2296139c6058c9f106e1b946c141d983b2324a031cc9300c62e5c61680690dee1cb437c80c10202034406a86471b06493c2738c9e80c703440318101992632a455980d100d208045cb8101165202640ec84d9018603ba080c06901a22acc0ec8101042a30b41728be0840301a40688ab303b2040416e8409083a0f9460582eb17c10406654806902022e5c1008c2d042a2ca404c84d90186062210ac0d12106452c93587ce84031bdc39686e1004d040665480d100d207c42b98b29017e15f4080914b0fc2302a080cca901a207c45948c2d02020acc605410181a2138420483e50202106a0ecc1ed03d62ca40f88b96802b161400a402f83b200ba069c1d9040101d60ec86cc80c716042ca857309c2018c2cf80d309ce003c03a41c78216043462940efa49a41cc07741898e3a49320bfc2f1178902162458609010904061d081c281a30024034ca1d01a218dc50f406580ca47340348c9c81a3280450e810101a20bcc4ec89b902fe287c61989f50442281c2c183ab07de038c4f383670c2e0e2c32386b1046a4262068c9c7143e0fa48f389f5143a287c0bf92d7080e27644d283fb034e040416e83ef13ce0c0436b875f01a105fe4d28101043e25d40f38a01131a2874841914107ce023c0828a1f11e2271c1ae862302020b741f791e713ce27d452889b882030404500415d881e1a640f0815d03110406939810112ea464c0bf89c713ce25d450e81f1134a0f9c916841d13ea05f420381471372071c4ec820505be3e620bfd19313ce287408081f1134a100c1f3922d083e452c4fa838913b2051c18089b904421ddc1b04101a4e6040415a898d12ea279c08589c7143a087c0f389a509c21654894841f02760e844dc817f042a0a1a15ac21f131a25d40f389a508120ad2080c98d043e25d40f381011349087e50e8a1f0b060b1c1f9918f14024b241f7821f131a420c8a080ad052249cc25e421f943e287416383ef13ce28049648a17037e1c6c39382d9043e0bcc4ec421f943e28741638a010c6e26949648a1707de279c0df871b0e4e499c3ff84030b060fcc361866b0d96087c4fa830106aa306210fca1f143a0b1c5008637134a100c9648a1707de279c0df871b0ffe1b2c346872705b226e416e875d0b060fcc361866b18660e842028975043e0e4460c42d9943e28745008637134a35e493982d8858f271c5008a1f143a160c1f789e70622263416382ed13710c4650f8a1d07de279c31b89a506ba188c1f490832282023c08291e713ea09f44ec8407083a26e416e8a508617031c8f7914708310b664fa91f112e90b1e1f483df259245443618a170c4626e43358111037e0814390871f0eb21dac16c8276850b0bcc1d386c4848b0c2c46e40138b2e0f1420491772562004c0f041d983b2002442141db941216720ecc1d9050a0c7c0d2857b058e150412287bd062207640ed88bb09c2050c1ba8543122e47ec43142c7850a076418f857b034a091439482c70e360c440ed81d108060e041a482ad10c626240df891723aa24221a4c2850a82076218fc28506e20a1418881d903b607c41c2831f06910e162a088ba86e307640ed854111250c7e14281d90af2076c2a085a11286) (ReplayFast.packedGroup 6 0x4542253d17f23e1037e1df80de86130c24090929a8823031c7cb43f987223dc21e7d1f9100d0c1e26d84d0859b0e8c31682cc828b0f1c1e7830702890f4e24692ee84db12342be81a509e21bfc40187b30d96149c269419187360c0c75b412d818e1062067c11f025a00a2022c045151a0f4c06784b70322033c93d897909be15cc05f81f1146e123404c84cf0f662d341b686fb1562059454241918322033c2c9827304d9064697580cf819e2aac0c880cf07f21e6413643f9819e07c41fc4191819e10441b681f100c625e45588a37150a13c40d2809903220592208c0cf04da033c1fcc3e723ce018c4bc8a4d151e0eee06184c684db25e452681e9146d033e31b826d12e229140f48a2f259245049818637148a2a9c4b8800707d219fc25391e7264a3924478914b1516033c538815101820ba4765426da5920d743118637000e0fa425e867f23ce04ec136914b09ca09cc26b8647099a465c20f83c9071210441fc808f077513362b4858301c60d7431483e923ce001c33f86370d6a0b7414684cd0a220d7431183e906ce13fc2d0451188261af4957866689ff185c20d86b107ee1a3430586cb100e12143f2866109fe091c126904089ff03d428390e089cb291c4b981e9146109b631b83e923ce05f425e80070cfe04ec33a835d0bc20a5c31c80b904da1a7c30f861d04e615a427282f71cd23ae4295841089cb101c8e586670032485428844cd92c628940f48a38897b001c8a093030cfe12f21fcc4f10af203641fc44b7a4f62aaa1fcca3b147e28f41fc8a38882328cc5398a8114aa1044556442389e20362108c21100510f4e5468045084612dc4758713011e2a4c520896d01862a6c20c92f3258a1ecc54a86230f0e15e41e94423951a108c25bc6371535108e0228a9b094e23aa208c2e702223d921fcc30102d1087e1ef821e85670ff4265811b0d961134068868d0a690a462bf8516839f0fe44c441898782099466040678602019a041c57d0c4a14c2022ca8d031201140e783ef25920fa48f38583226a18dc14880832296035421180c50c8e3b82148c17d027606044b58f26842f400c32d9028839f0d7404190830522107c6d1914107d2073a041c35d000e178431c861d07de4b2404184a70276085c5178a7d154a044479d421787de4b2409d80b904da085c5138a5d14ca044472e4217896e0b8c159825b0f861392041d2c907de001c1ae85e1042e020c09d80b90822298c5178a7d154a294c4b8811109fd104604180b907de4b24208826d0276289c52e8a9f14c91046041826d06ba188c266841109cb18dc51144cd8c461334208c57d0821133616c895e808b0624022851514be2a4c53682b314560d7c27244b78c4a28a426684b68a2b2a4c52f862512da026c28c8515145514664b68a93016e0b6452045158afa4a62266c7210afa027c28a4045831201141f982ff07de05fc95840458312160c022859d0c8e165406a8a6d099a3b82022c18907e60bfc1f7813b0b06226c8c786290d86178412f83670b420e04022828d152a293c29e84850a3114f629f88fb1e763cbc16082411e61146680b8fdd0482406c1608fee808b011454a85190a7a196c29fc5071e7114f62838f328a333fe432d901689cb0c2c520418983122a32208c51911dd06260c48a9a84db09b404d8099144d09b64af809f12c906265558979031218ec53584e5013609b416c8a4c84db07c47e9418992f22aac8a58a77031229340f8857306da28dc05f8a8501321c34897841083130ba427180c104da062451b808f210514c6477809f0a331c8428ac7ab07a5117e0a5814916d110ae2158af3021e2c6a215c10b021a3132206c3e323cd09e6180827887f31cbc404811a875f1a14359439d875e1b421a4c14b0292266a0e3c1c715ee043c590427987f209e2131c2650a2906b61f5825f08561aba0a9c303081a06b428c826107d6098c0a94279871e0d22041c407010505ce176827882a70e7433f845f24ea054c0b987008a370bb4102904c894f0fd42c8917726064ac417f84a681074b2433980828a2b102c90f450b92f6027c4ca44ff812e0814728430581360c12272c62514d513663128b4488c7118c29a44cd818a2582012c5e5004906762c9819c88430f7c2104101874a0402010c2e3004109be202826e844f0eac113405587fa0152122c695048907e602d87ce81a707e4069405582960152264c57f0bd903a612680e88977079c44844b794b623bc51444a79afe007c09e4083810645da141c2831379129601e803b0a3636aa251c69d1ce9127e1108efc892f156c2ac8536890709840464481807e00ec28a446b80ba018493f4463901614da229c69700d6186a225c5890896091c6db444b9fc608fc7f94441807e112a21dc07b0876093411f90a2887743bc1209092886b16cc30d442f8dbe14ea214c1af0e7d109e886829e884b456c21742a18542179414d442394760b6453844218602042c99443f1818603145a543ed8ab6260a1e5c4f326090f1663d8b05037e30e21b8c371015600a20c0c181131625cc08589e4854720f457682a2876f05ac0b080ad22ed0e7e2c8869701c50e4e18685b325550e163a992850ae90a962ad82a4870718c4315810686e30dc401443818c2e18640834375906219b428943718abe124a18fc16b063d02b605380ac86ab)) (q (ReplayFast.packedGroup 6 0xbcc4e489bb003600340b889e9040a416c0a083e904f246bc82e417187c6050600d928081470bcc311812d096e288200dc2f3082a002400d8623025a0504510401b85e600244e48415001a0b7400d83a7001226ec20389e907ba0814335803307420eac35180b113ee25dc4c7853d02161db43ac827704b2288435a92c9044e19d41ec8a191e5e0c342a1822b02e201a200dc2f3001227244dd841505ba0e9c4f483a1075627dc0588977131e042c528809f14264654510400d85e6101c000839f082a237c00489bb014600cc1cd92d30bca44ec19a800d05720aec133801b04dd028e31180a2873f00241cf42b7856e013a1cfc2f3243238cc969839b926a2882051c12d14420fa4051426f880e0b1c13c83d505b609bc95543939e6a0e4695793088113001c1f7867d01124c921bed13500d10be604b8f9a85bf396c0ca8ea484f3169c8e2427593d20e444dd4255a35e14420f8c4d9171d04b6168835d142618944e440b1944227a44fb80b113b6101c8bb808f256204142c89151232e188c8a589bb05ba29444e440b1937628848bb808f256204144fb89e90602004c4d3838b03e2272405680b112ee284c0a382790eea1b8409641f187ba096c16f820504aa09d2009c37d03e20be40098a2086fb07c400442f987ce102420d82f9056200640f88389001225dc4fb854314de286418088c113d10be61d0879c85c7122427442ab890e00fc224429788e6460c3c7425d8a52408211ec3e106f908b65878099191108a6114822d04823ee429490e6845b42442948fa68453200482a4215810e3012100ca0503d607a454d8101161d07262c9836a83231adc35c81068307060c565809b15a5060e04b8099173d038e2c180e282bb0ef43fe412b891a3c9420c411d88fe1d4a080c019056202de9758008816b12cc50840ad80320ac497580ad04020064158913711420024053c0d5014d02b600c82b125d6006415880ad073e3252056c019056232541db92b122ee14ec08e80b50159029e32384eb014d02d62c8845501c5029e4ed8a1304ba269a00cc0b50032485c05340af816a006405382150322147c0c18100814f00648a980090032454c5014019816a4b5400c812b014e0ddc62140a7803202d40958c3b188602dc960917716b230f496285a1011e13c417c4019816a4b540958585015e223c2d080190ff6318450283bb16f9006609580af003205742c280a682bb02d48bb92c5055608a4935829705fa145200cc12b00320d9a08ac59502b902be09580b5039244dc057835b05fa34a408a41c9825616141b38019045a029e0e482fd014d08b605a840b05560bf411e4115874608b417140a78c762fec5e4851b17f618946444019822a1c4c053801903e50b8e0578076845b102c11692cd0a19098e1ec8fa5072645c4101412b84c64b5405a40c19a523bb205ac0b50182454c0958c15018218dc05a80c122a604ac9608c1109e245dc0478b470b424b141bb84d50c460b8c6074307860e2662095c0c122a602d409581f107ce2b44202808916c6073461b412b81821614447812a860f07344ef40c1839602d41cd830707561e741fa9067173231dc0608a2087eb27a461a8b6101830304263439ba59e0c1e05a8c950f8a310205ac0b506be00241834031a2ee0fd42c881ab00610c1e1838585111e02d2183c0b514421f8c50142f989aa188c171c57901b1072e00489da816b04ac1f380b505f20ddc17181cb13b90b8e09580b505f20ddc89b83e720f6035432382e3168a15c45b88cfb0c690b8e32384010a9e131c4fc8bf1249e0b8c273876518d21e3418340b582560f9c044839b016a072e5ab907b0776307205ac12b01120f9c05a907b16e205a459c40b5873604ac04481cb07ce030483d858b098e02d4637458b898e31ca1cdc12b01120f9c4ee907b13f205a44de42f982560f9c00489db134e41ec0e689f6825704ac89b82e105f203543238f0507e226743238b7f13a104ae131839b16fa28146118c8901820ba42c591a7025618ec17c8cf317f61894781458b991202d4647439ba2ee4b14998839b133a2d2c174864701aa16261f88f04873745dc96092b1023a4b149988623011e0e6c1b3864701aa0fc40f980a705c23c121cdc9ff13fa13c42bc85a109aa0362131c0091405024612f83eb035a024414d4261837e320a108c3eb0736098c13083030e92143410841d583aa268a2bac97b018a2aea2b8c9a9018a2d5a2a7c0c30a9d155e0638980862b0c545fa454f818e27720eac0c516a103c606180f120e607521ffc05d02f5072693190d70391077e096914707fd058e0b181de8a8f057c81a4435884a10d4345453f87d60f5a28bc143224d05a6180816884c30e6c28b40ab81560982257c1eb095d05ce312809b02e514f61ee82050716372a184c15f061114c669991a48a333eb429490c486c73f34294911282d30e2c0b44305860a0d8c59f45178606143406782638362098a28ad2ab05a9060e8a28d89003e49ac0c142a9855218e2288d12b0c810bb617689c083df472c0f741dd881e46ec0ee44ff8b56169c34f44e58d9e118a269c9dd2592275a171c2e324b9134608d8c6084c3098424944cf807249621ffc3ff240104be2c3812e899b00440068182897b12f4266824d047e4292266d07f048e40fa25ed0f520b6090484b44b78b1a) (q (ReplayFast.packedGroup 6 0x137c14a4199815e078c0ad810b00aa0e34191415b817608e453d8239015e078c01081bf153a08e49648aa2817702ec1f780b0817702ec02a8a0d1936008405781e304722a8c71883b309ea3004142815b184d02ee20680b1169a1a240ae8055039e327a02acb870162160c1868021015e078c0df92c917010086058802100aa066431b80bb16b5066605880550b0635fc058805500421c6c393823914f6499c25f8205188d02ee05883ef00ab008438d87270472015453d823906da0be202ac0b100421c6c3938055097e02ec5ad87990a86311205dc71b0e4e015425f836d03320e9c05d41998d0a0dfa02ac06303320f8c1d3805502ba1a6c18186b107321a0c8e141998042312a02ac36d06d21c6a010c71b0e4e066419f802100aa12fc031405583a209ea010c0b104720084022836f148500861cf833f01621e640cc8063015e078c085830f047204ec2b980bf0e361dbc3ae805502ba42ac8f383e5077230040108c26877302c42b982c51e750e7e5c3833f83321c6c39380b1047218dc964833f14862e0c1bfc54317010cfe058863724ce0cfc8f48c64867f02c431b827b84720be20ccc27b02ba02c405781e30e3e1dac38c8239067e0114085838d084219ac003837f170e13840a1819886ff1c7c05781e3071a042c38c814703310da639391f1170d0cfe23880b085f3290c985896e84f702c418783a10d361ac435685db169a47a421a426f813209ea11cc23901621684504834484730eac11c80bb8d5a02ec359423981620d9c13782390bb6186c2ff80b125421a840168581140e44d40ff806284df08e42ed861b0c021a8401680b124e60eac1b38581226a0bdc1948407077e0fa41bf836900c508e613783ab015e0cfc203879325ae38cc17c8239017218ec73b8e731cf239b412683b685f302c419f840707561e4c96b927305ba160444780af03c62e1c60082f914190cfe0589273073e1604447913505ee281c1f2806323ce0cfc0ae426f816216841d58287081a057405883ef06da09bc64f833f839e2e1a137c3e325a20f1c1eb840d080e02c42d083ab0a3e164c89a855b0b021394221833f04de14e4358816b23790cfe18781850d420cfc1dc900d200e3fb42a885cb0f5a3bd21dcc3970efe1eb42a8433f88960cfc01e8d14815f02c41cf858f226a0ac41dc8013015e01f21dcc39f079e0ee21f0c2ad26162dca1e7cc7f13f6040454884df06be2dcc0618403095e2f021dcd13717e50e7e1b380b086d31a3c0ae4305860a142c4d0430b81362c6c04b8c0285cb0e3c618427d9c8e14a471f425b8aca1672129c4a1093a3dda11cc39f15b908160a18147040a05720f1cb171632160c0f1888f157d078e58b8b190b0644d458a822b03a2078c1568b05039e30cc0ae422b8cfa0b3c264895d0a5a16820f1ca2d162e2c642c19135162a150c589415d98ce0574156863718d105760ae8aff18ba319c63489ef03c6281c8a58c630c6e305c04c84e304a62d9a0f1c9ef02ba2bfc5f6809718ce31a4177863716ce20cc6ab415d98ba319c4f7801321062d9c419808f02ba2fb41778d5682bb319c62e9083011e004c5b38c6913de281c8a58c630da6305a0a9c44709da1112058c0091415029e058800c80cb078c1dc836880374a4c0ae400d814e006c00682e514050036501897702a627dc00d80a7001a27a414283a713b601944dd838f0442191c84c400d9442263c053801b02a627dc4bb810b061e10249649197137604ec8a5800d00ca191c1108f5882a7280c51080a700360e840a98d790fc64b244f489bb05e625dc09d81810c8e0fe200dc0a71406102451083e9232e106c00d82f683c710041e786ca814f08ac12d827d03c608e4053427d84b6284c4d3830b1406276c0068407232e288211cc2a70471096e4c789a7045609f40f18a21080606948cf927323d2281c11c89e905ba27dc4e483df0602096c208427d8456269c510919f13d20f844ed8a0323d2281c4fb827d13910f861538a0304730034939422b84560f845098977131e288450183e9233e4b248f489e91432465411c89f687c3263c4d3822b12ee2884501857d23d227dc8f887290df623bc3b889c913d20e9c33f87ed083e0a3451a43658d1e0ff41b28773100a046a1eed11d054909de13b845f18d507ee0be81fb055a319479343d58afe08ce11991288777189458f43b793c62f5a125c24b076e4134127907e876f093412490d0849742d487a824b20b50e7e134839f1206025c588431581360c5404b8b06873f026c481439b83da2c3a04dc099013600ca14bc507052d0df674981b51ebd0d0e87990f90c9e43da19ad0f704824262186cd7f16b50aee7c9818f201d04960cb818d1f7903f602480fd024a18ba04ac55b012903d62258193032e03d215cca8714f1089611290ec85130ef469e4279a1be43c424d8ea484ef117c0a38b8a84eb164c137c53504cf156c89a4259854a462a027c04f14c108162c191510b260e8434d87f30512081496d42278b0a00641be42058d6211f443041ef8d0a24420e5d129027505c61f792f30279050620184ba81470c041c68c1880672b6c0198a27085a2b9a019cae50066164c1398ae680672b8c56d8ae72592150c570400d8012072c00d800d1376028c019814114424b644bb8275071e27dc20383e3060607bc1a141418146) (ReplayFast.packedGroup 6 0x6c05d819f0d4a029c2ce82a51fce053a053c5930fe2053a033c0bb0342053403386a709920aaa033c0bb0b42006c03380a7029a116401f80bb033e06dc69484e923ee03440a984b3095a06a42b181b503b6081c17d829f061a20c410980c8840f00fc12f82db077a102c14482a309fe03220edc3a323c106d617e80d704e248245ce415380ce076c05d414d829a029c00d819f1fce1a940a7c1a901a1053605380670036116407cc0f920420f3c80b40a7833e02ec03380a72269044601f815281f30fbc2009014814f156c152911d0799024e35184c880cf02ec00d809300ce07441ad85a109aa09ec17884a880cf03441c483a3075227b403389e0812702ec0cf807480ff0e744df40758b2616842ce847f1995006e17480bb00ea006c93d8b0e80370ba400d807500fe2af423280d080ff0ba44c38075814e01bc0da801b05d202ec0d0846f00ea01fc07c809307a903e60f4808f01f2034493d8b7c81f311cc0f480d307522d62069c48d0afa06940b292ef0e3501fe00d899d05d206d403a8c0500fe02e4047801b08de02ec1c4846907460ea44f689e1029a0fec134815101a611cc95c8a0481a70f7c180857d034a04440b284f10e361c7c3b78751066e03e43b58361091e0c8410380d2813b164c11b847b013901d6053806f017601d4049c2370b4101d600d80bb034201d41ea847280eb0ea403a81e901760e244f083a313da0c04049814d81a249ec502409382a20d9203ac07508aa0ba400d81b508de0264049409d812a14da049c38907460ea45b28b5906020f7c08881650e3e141489c407585d2006c0da846f034212640d082e9003606d423780a7033e07a4413818507460ea44f689e102223cac72b814f029a054404e809300ea1efc21a40a7836a006c17480bb034211d40308077007e00e41ee846f046611cc1fa80d1014e49ec10040a7814e12661d484991cae02644ce449982222d621eec47500c201dc05d83dd0afe1204279845887bb02ec174819f08ea2c241fa80d107ba44d223ac01b05d202ec0cf8233093211d4584449988e611d61fa826701a111ce4ff847183d22dda237c34513f9099e2c9826688d307a44d84233817606842bf8233017615fc0da81a1007e24dc234446d8a563992234c57f0d01119e83583cf20c511862d080ba84cf099c29b425b8aba096a0dac0bb0b0244d40da82e901a21184232c0c303d2131c1d18afc88c30da4068445f83d211161788ace836b02ec1ad81b484fb39842948e92836b115422280bb0b02006c174819f034244d48ac80d108b205740da827d01c23a4c17e8a0716f906d606d8ec3036a2af222ac01b1339114685d83cf218d113e1f790b6888b02ec00d82e9088a0d6c5348a0716fa07a4587444581760d6c1748a69140e2812174c0bb044f0404113401b81760d7c0cf80bb0b2a078420782fb033e02ec2ca81e123b608c4694836b246e11141d4801a85cf0ba44d882e713a10ba617882e917511116118819f0176476c0d085951a520dac91b91fb03c2103c4e282e103c2103c05e8f651d36423c0da8acf15fa08845754231833e02ec2ca81e1081e08c48ed401b87920ef400d425d84ba3e3a221d08b079e422221cc4610a9510d623085508867118421c442d88c2152220ac4610aa5104623084508043184c010440188e600821fec4db00410fe62a2802087eb150401043ef88da00821f0c46900410f5e2338020879f119401043c588ea008207ec0fb01f904b6311812c845b08b4502418984be0622155c5dd05550ee61f780ba85730ae452742539efe094c72c43b38a12453a1cfc0d12592018a1c7c54f0ae10dfe237802086ef03448a8806286d300341b4835b00410da60068461140a08ac2a089fe868b2dd40f48b06867f14a42938fb2866b139c00643239f5614ac866430d8b020a7c2ec84c2860f004c97592cf02f90c1606180c51659073e08a8ab480630ac41a583e7060e0c14203914b08360e240e781eb006227ac1808a6e8063420c8a086b506ba274c0184305830a0c12183c185074e3ba420383058562004c1a5817d061a030c17c8305071e07344d64305839e0d2c17c80130c8e04942a18a6f074e134c180830685f3420c02285a1096a0d7417c80130b0a0c14526913501860c3626382b0860b420c02285a1096a0d744bc430389ba008217cd2cf008a0ddc54742ad8cf2008214ac63b060a07c473c42858b46462a13dcbc305b22cc211cd239133a079c4c342059d82062c76641fb866a41720f1c05d1b6641840bd41bf893a13ba0ddc583017500a62b584f9090600a20ccc06b0bb61ab20aec44f0041056e13c8e9f09323a8a05dc0090019029e2198020801b288400690671406003496780a68163343410840af89e23d1202ac57d0e2900860108c81004231fc11580af004201545b9863718fd02be0108c8080ab008405781e313f607a40e88c7f19020fbc1e2871b0e4e0f82010c0af03c608e40108055004208e405880450b020d12058c021055a18dc05781e303da283202acaa103da282a010c0b100aa18dc01080af03c60db43cc8c4b037e326a02ac0b1047202bc05d815b00aa0fa42c192c90276479c89a81fa80ab02ec625815b004202bc0f183df021606ec02a8c01012e283202ac15b004202bc0f187710aaa01541f2819902ba48b41798a0d184e))))) (q (q (q (ReplayFast.packedGroup 6 0x2248a180448113049415d406d80da118a018c031259e00348a08123011227e2018c00d22a6011409a92eb006104d60069141026a004c03292eb0a860ac20d7c33f064506b61af80ba82f735245fe817a834f399c0c78ea4834300cc0f481f082df42b41e790ae82d311cc584415b879e447a0aacfc90a4e3f520a2d2eb0175042e13c81bf02b500ce1dd803281df2c9408580ed98ae043457d40dd82fa0c942048595174d0336863864d2191032e2288401089d02460ae8ffa811f281c17e40738176168402284e700f901362c9875a802b05a403984610176139c02281fd05ce01340f681eb088a00540d0404d81760b9c0fe825f05ba0244026859503c90136026808f08c213540d0823301dd0136048816908c20b9c0fe825f00e6032c1d682b90099032e0b4846101760b9c0fe825f05ba0fac14982a1028a06b43898294812302ec17381fd04be01cc16e8091075a0fac065829b06560ce40d6837901d9032e03981f881230b9c0fe807305ba03740aa80ed019a032c0fc809082ab037417381fd04be01cc16e8d8f0f99037603980dd04a103b62308169052a02ea06ec073057205a423080bb03fa09a41738015019a1224242816f0726403480381551fb5013615382dd03ba3b7406e8e730ade12241ca80390f9e40248068f8b25c601342f885291fda1044947832681d70d8c29585271f89039607680b38a56149c7674073816603ac0b4807100de019c072810103b60b740fe82e704660a9412f82d5235a06bc30183bd235e0a748b7821b04fe0dc403981a70602090c77d40ed9e3614a476a40eb83b602ec080829502d1039605d81fd02d2019c0e486b10c2e038a059c10103b60a7c11a821d010e099c059407380e6011408081db04e101ce07280ed05ba061407582b903fa129403987cd00ba063c76340eb830a03b426a82dd01d6039407681f91db9079620791bb03c90ae615c82e5176e0e345d642e5950e0b920b4c16900f90c0678480e120150a961788169184a006c15286171bfd0a9661281fd0176038c5e4429f984a0a7c17882dd03fa0b9c5e482a384be0d5c3198292853f076c612810104e10a56273827185e2069e0d3827a82d309c40b481db22b20b743dd427189d230940fe8267940e07220b4c169007234a20b4c0bb184a04040ed803900ee3524133823300c209c402e83031da23c541e785291e1e03440b482aa84e309c478e83e11e2d09c61e283ef1e29099e01c807700c2017c16e84b305ce08cc16a8f4704cb099478684011e2d09961e783ef1e2108ce06181a08463019c95d4225844a3abc1e78eaa844b0fbc2008ea884430064158421388e22c22103c26504be02ca0edc0090c6e076a0fec2f105de2e720edc2dd24e607261788bc8836b00fc07c41a788be06861788b30833f132405d419d89ce002419a41698b2611aa0abc1c9017501ee230807b091211fc242904b208e41140ab90430e963d040b485290c0a3e620b4c07b0912412c0ab9043090a411423f90470be2067437890330e963d0401d92e30c0a06147cc843500ae05a20cec07b02ae410c3ee91b7033a10d20abc1a71e8201ec23f904702ae068403d847f208e019c0d3819f1e81068628f85290341069e03d80670176139c0d3804482af01ec03380bb09ce01140ab8f41034f064c7ec415780f611fc823815700ce067e244904b0be21214822803b25c640cc02c84110f4646dc21684fd0a0a067a0d0c3d11f31055e293852902ae414a0cfd051067a05fa03dc07b017506760cb8fd880f7067482383ef20960f3c82288a30556161c1f0807b095a06dc1da8d7b0342067c1bb41a18b2644920cfc19f033a411c1f7904b079e4114155852720a61a84264419f833a411c1f7904b079e411445183e100f60aac2c381b70a1e13041e68f990a520dda0cec19d00f6194c827419d86fe0f148228479209505a68f9841082af0dcc7cc4153847e429a0a7c1fd0a520892032c06516ed045e1f183a50651019659a8b93022e0194523927305e6024c5a88b6b172a0ee493d8b5d02d22e42032c117166a268c1788b93029e2b0c97592cf22962e445b58b5102961a3c1108064829f268c59a811705e207b45ca83b9140e2d745c483df02ad045e59a8b41029e291c5ca89a305e22e4c1dc835d16ba188c08b8ac32282420c9678105011e29445b5411783da025c08b414f87560ca41f48b948163102c05840a7940a003405389ff029e15642b1867d059e144c25885a0829f27f426b8a05014e27fc0a7800d0ab2158c33e92f305fe4ae416785130522261c1ed89c10c4610c4082809f2241053e2be8a0525e6261a053c00d0b2601a427e80a712da00644c3857b09e216544ce8403034e0da44fe848d09ae1bfc40187b30d96149c26540a793fe00342c9854300d1024e1f2907a80cf0eac00dc0bb033e054c00d91db046234a200dc153003602ec0cf83a300ce00fc04984490b56169c22d82670d3e053a049c01b0176067c0d0819d08b20e7c04981a880cf02ec0d083d50036019c05d819f0342029c5bb81310d462ffc06840a78036054c05380f90a3e11620a9c06700360ba405d819f00e2054a0d7d1e105a9054e1d48153133a2af45988b5905e20f7c0ab835b16e9054e2ca8115017a0bec1739002829b06c40d781f2819302e414a40a78176029c24485a0814f) (ReplayFast.packedGroup 6 0x1724881407980ea01da018c1df006206242358236806300fc01885eb00f20a12018c2ab03be14bc01f8067006241ac82a8fdf06660e140078d2900ee030418f816300be3e7481c81d3048e04aa018c09d066610c40ef852f00ce00c4804803f001e34a403b83c5063e058c783805f21ca3ed40e99091016a090475080db1325027615581df0a5e00fc0509021013a0e140078d2900ee0c7c0b18f1700be3f1c0e990a1047e04ae1a88b2e813b028415581df0a5e019c03784850536027404a8441033605b407b834722323dec18d90a081430aac0ef852f007e019c28f81850b9a093419b8d150142068c2428435012a1eb407b87df02560caa19bc1df0a5e066c19ac3030ab6073a199c48508c10cae8508f5320721e848df843486370c6411f831a8283050421a432788a606642174017802e0f141934017802e0f841bf90fe802f0cac883400f801e005c03b432f865e0f3c2008f7a865f3de41f78f74865b0fbc86c432b879e4442193c3ef080243f2192c50702d109be2ab897a836306ac0d8915c80ff09bc3d487af0e4e1c9403f432389ae137c06e432189e60c02186c30d07c20dfc85b430da18a0f3c85c42498bce1aca05dc249049e119a043c0870175044608880ba80eb01d405d409d813a02ea183caaf01750c0e1e680ba860349f405d404d809a02ea17cc36f01750b9618380ba83df07bc05d42bba32202ea15cd2b50175096e12d80ba84eb09d405d4103820602ea115c22b0175072e0e580ba855f0f5405d425984b202ea142c2850175025604a80ba854b49ec05d40e381c602ea08ac11501750a8631b80ba853f2cf405d429d8c7e02ea139c27301750a6e1b580ba852b421405d4293911e02ea0dcc1b901750a461ad80ba851b1a6405d4283949602ea140d141017509fe27080ba800f001c05d427b92ba02ea13cc573017509c63cc80ba84db0d7405d4267a31602ea131d2b70175095684180ba848744d405d4233969a02ea113d129017508761b380ba842747ec05d41f9a3b602ea0f2c5a30175078e91d80ba83bf164c05d41db8afe02ea0e8c5950175073e2ce80ba8393166405d41b38b0a02ea0d5c5810175062693280ba82e302ec2c085fb04a9054605d857f06e9007600e80ba828346e46cb413d801a25f209ac03303da0b42095c5f31b2d048e50281eb16f904867c58529201103ee13d89b0816f08a4126823f1f5102b60ae90c68083354c20b401382de08fc22140098012040400980b705f202b41fc8062803f052c5b840138012161489a80092106007c14082f302020be48a0804107ce004c0d580fb08262cf42b3832d252210a409e85a1228212144ae92cf0665007e967801e81f7191c06a808901f6078a00fc2f7080e00248a09083008216141f381ab1dd20d6c59e9249003e49ac0c48567065a098a056c0bb044e02b4958930322ee16843fd801f02e102b60049141015a23c420f8da301c34bcc0bf408b835206bc07080e4810f022c043919a81fb040410940d9991a18dc647409fa0f647dc06f4031a1ce0aac86c400d8062027c96489f923ce0f9404f92c9025a06cc00685a109aa2d3403484fd01ba15f407e80490806123406c85230a421ed204fc0310242048c4ef80dd0afa027c02289f9001a18dc93d899b028201a204fc031024627cc00680dd13f218dc93d92d7133601a41fb8407013e09b2091c123080a003456883bf104601a4049812d1866168426a91fb036603742be8a1b135201242114123824206cc09d818123ce47a41f280b9025a18ec0248e5a824310341dc89f9006304ac06e8123259200c409a8045075600341b385a1090a0034091857f06ce44a406e812b25922d340348031026a011420f81b303b60bdc038856306ea18ec09680b904b616841a583d512ba19dc09082e303e61ac410c82af017e12f42638992826b04d40a84031801a44a42b1857f074e00c43a24151935215f425389ea8247048c0a883b914350546091812b00ca0fec00680dd0afa27940e483e924f601a425d8151008a2b4420381df13ad07260918a1a8257048c00681d10c6e03f2091c00d024604ac02283ab039201c40e7412b801a048c2b980bf06da18dc06e857d034a27ac20c812b0f661da428084208247048c1f183a70836101c0f28045021a0ee432380d501120e3c3028ec483cb048c1d383e315a2101c01883b90696191c06a838f1e263c2c2838ec50c0a3b4c4e283511df9048e1a5800d01ba048c93983ab03ca160c8a892d724f60d9c20380690c8e271417b80e3051a185c10e81fb071626640fc89cc843b264c4d681f982a2077a0f2c123075600342d084fd0696076c096863b10e626f40eec2e3084a12f42d38d9e83b70d2c8a589c50c8e073606a89dd137a0e3c24f41c986ce0032091c04502460114006854324f601a20dfd14b0c8d048e09189ea826b079c4d44123850626a207ec00d14361e644d440dd81ba26840068a1513fa4b241f48a0f01fa27c493d80690a8601145688407039a275207eca1523d227f206ec00d0c6e285204fc0c7139d012650a8991013e272a018c0dd00620f8c091813500921bcc07e92d1243904d622083468247037409180491469048e06e8685068d0376006899f0bea037419783310522121404a40dd933e00345a680d70f2600344cf840d0c8e048c29f80dc8247)) (q (ReplayFast.packedGroup 6 0x2a089c09f091211fc242804f00c649cc03383291e020bcc06a811303360e3c32381090a523b4a089c0671e0249cc19482f301aa191c1c781271e263b143a58f0a81670efc708409f89d206ac14980b309d2027c027845922b2045c08980b300ce092208bd16f009e1164059808924e6088403382f314d202f401f843f107a179c11b821f23ee0c4c10182c8813f027c02780b309d211640d58089044204bc1499159017a099401c925b022e180c1c78407040e0b6a097c03f08920be4939803f23ee02cc0339159025e0bcc08b8603028104be8ac84fd009e116404481b502120fbc093c6471e4104263238f18813f02cc27481ab009e019c14991590a4a073c20681270ac610942408309013e01740cd812f06020424249412787920f04568411780ce1ac2059d27300ce013c7f3819901664c6205ec26501f2036c1124093897a060c75a8eb11d5a3a341c388cc8113013c0349273044202241508c3325ae101c05e800d140e0bda044c0890126118417c811500e213a2049c089080e2b441e092d124e60bcc230804f0442019c04982910181024e12d84e914d2056c1439159035613140e782c7024e17842b1848122ea47dc16d4089a4e6022404982f682270e3c132408993f2191c0338ab5138a0732030c2b70db1013e030815701120a94450809d004a1134033823308c2051435886b30ea6090c34b84410ab6367c181819b009e18ec08b887301d20774050844a81d302e431d83b7027a060c7568eb51d4a1d2c72d404f80c201c40338025089a090c2ad830302c207cc45082a50466066c0b58461013a49cc3a9825b028a0f943c9855f15a20354074808d078e0fdc02780e70682086432380d503ba0e3c3268f20803b11dc00e40bd930a25ec13784c681130b8c230408580ce068a03acf331ffe1d2c7fc4057849e17540c2807524c200ec04480570a3e04841aa808480af3e2c129848908fe403480480570be2044a044c0751f16498412785d5030a150c129803b0912121423f900d200e402428280570be2404420887a50fbe47d49718a49089501d60448185032606347948075017a150c03182b1029f0ee409d40bd831a08247db80bd00ea175423f808900ca07ac0f380691316099c0a740bd83a202f47de42678562150c0c68fbd23c24b3c4ff407580ea1752104c24f0645044e20887a3236e10b2042cf8b024214ac0898209010902261278267031a02241918fb68113175423f830704ce0634244848503263ca401d81db030a073c13d81d1073e053c33283af0cfa048c0448137a55e04da044d2cf1aba0222133c24f0baa094c23f8121060e0e7a129c3232015093e14885d4810b021401642358c760b7c09a80ed1c9d012602482350136025c58f42358092026c60341d7846a12ac05c41d3891a132c0eb87b8821f191c162828c818f074c086810f0aea031c57442418482149c23642419cd614a475941e58bce079433681790232130c14c423985ea0b8413e40c5818a2d3a10fc03f1a2908665eb8ad91672087c5da420b830623f2100c1bb04cd040e081822083ab1a3c4c240ef857e0a32076c0ed061e043c07741d3818607520dac1b5071d06e6006826e836b4b240da4129825201a20dac0c300c9007e0a4801e83430bf410582fa831307ac0f68ac4828f28cc0a38b00829706840a581888343052c89141898cb643520a5c6550c9a434a0a3c14b028e2b120bac1f103ce00ca05ac509240500a605a8028825704ac56740f7832a094a075c23911d5003e23084e9035603ac05986010bf617f42d885a70b660bec13a829301a205b40d4800f00ce44f407b820302e905b61008b7c81d71184059808f09d102ce23083ab0bfa09d407586010bf60b8c17c91590282281c8a5809300c602cc07bc05d099a01da059c38f016503ae03e80f701d6056e01f80671a2a205414340f78bfa17ec07b414185ee0ca4203915e825711a459840f782b6443a075c3fd0bfa444c1e791090556299c0dc839f00ba03aa074c1df04e60a6c14f80c1801a264205ac0b5079e437205ac44d07ae0cb2030c06108c100a601490e681430684168409d83be01e60d581ce80c3090c018c1ab09d10096018802508c1013e17b828b090500c60ef805d00c20cd2014c40121b100960188067030a0094038803b034600a428f804f0c2202d429986b0809f013c299845321cd013e358811304e900a603380250076068c014853302261ac2014c02903ee09d2014c03b007201c401e80310a3e06140da8029065e1004074905e805343fc2338f7b1d5e0c6428380050e061f042a640258062019c28f818500ee11fc2448079033602d401290ff20423dec283803508721f048c687030866175c05085cf20d619b488a830f00a200147574025830a147c0338031033602d418f816d02c2077c03b814d01823dd421a87c10e721e8482f8025048e093c84d90b701ee367c4e282bf0ad6169c08c8218804b147c21a87bf0fde37ac0ef812b0a6a44142f781410b4a171404e85c70d2240f410d910106a6157c1f5833100a2009484d804f059600a2095c4350f921e041bd909b0be605042e2812b043503060c2851f00ce00c40cd80b502da030403b41638cda04ae187839681830a5c21a87ad0fbe1bc47a991ab1ef902d686c90e7052e3db2050c09d21fe174c88c409d8b96) (ReplayFast.packedGroup 6 0x8400282fd07060dc41f68546800b000c007851d0426017c533802100e206743008a8308160214009800504be0e0c055837105ae0fb42b6400f8006013c0d5800f00260b9c002825f002e067424381e3004205c416a4021810e44f200bcf4705aa0b4c2079158801f000c01a8461033a005c0078d86802f06740d580170526456200bc19d1e8e013c17e8085034208c41444005809e07f41764003800a013c01a81ab0072027403380850442006c02e8231033a122c0a6829b03c612e42b391dd0006005c00982fb05fa0a3c1b880ff040e0f6415e82c3087612f432781530685005e16e80430cae092a008c229002e0042002c2910009005e1268247015240e2008c011016e08fc29490a0802341ac2948fa0800b00d40428067013a013c24a80590042015402f8077002200ac01f82250052005c19784670176135418c81f5000a0bec17e80531d0a0afc134862104ca020405286e70dda00bc39e820f0cd217147e08107045e0ad202ac035010a019c10f80550051016601a808500ce087c05e8029002e456405d84d5000a014c02ac055049a091c81c83d7206d0156233823f21420f3c84e4053809e03bc17d40518356041c1c18256806f06ac248912b00a20aea01ac291013a1162012c0c30189008e23080199912008c06e804f008a009401a81ed171e09fc1b682710032181421581bf1e7500d60118b1e804b100c027804501ba07ac26a80c3137e1cb437c80f317ad008e64481ad05d2011406e800907ce0b949678145083a09dc2038647071e03547694019804606cc17480450032073a011c0b9009218ec73c8e7b0046037401280c911ae350a012c0b9009218ec73c8e7b021e008a00cc18501ba07440ef8c8900320024140825507ce49ac20e9255080a101c13b86471f2500660ef806303a202e40648149009218ec06e84d51cf219540784013811a001604280550026016c03a802500ce022423f8071030a00d400c803721763d8c2838439000a1f0201bc1850be210d43df920b0822016402980370e96422477f8159217d00de7a78ebf02b23d9201ad0c71ebe1d2c85b4019810a0154009805b00ea00940388185003242ec7b18507000a1f0420a4005806a463438184330b8a175c2e7904b21a2086c028830f000a3a5a00cc5270032021402a801300b601d400d802500e2013c01b90c306f64224123812b022a191c85f403780b6148429380850036009403881850e96342c7b4837b1e9e091c37880590fb61f643ee845d231a1ce432491cf236e0d3c1a688cd082a14142818f67006e058c03d40378b9600dc10687b7246a0c5c0e2405b80ce004c0428055030a016a02ac333004b004c0278025013a03442308459015a004c04e8459019606dc1f78013019900960338013010a009427490cf01120fbc01f8447218a169c22b4025802602140128111089a032a009c085009e019c00980d1013a359c4518321011a0b8c027810321723d841928ffc8027023428f8fe7002606bc0fb85188027023c28f8fe70122023c00982ab00aa004c13882aa8027023c28f8fe70032021402783f5002642dc7fc852721861a840cf80d902d1004e04783f50a3e3f9c00c8085009e0f3c7fd801304260abc0b44013811e0f3c28f8fe70a3a110c28e851f1fce3fec033808f02de0c3402e8019010a07dc03b8231219a00f41be835300f6004c566408f89121182046c4d508c1022685c90cf21621d2c7b040858336006a02dd0ad216623ec7ae4055845600ea020c2f10063138c04c8e370d25006e00d803103a20c72018c4610062024c038819d08fe12240338041009e0ba4095846f010a034401d86b30d6206ec1dc8dc31492073c09f80a717fa4854178805b01c6180c305805503f5016e02782fd013d015602a824d222e14a47e740559de6036c7444041809e034412e8121010a013c3598a491f0e093407d403188c20104018809308b2019c0d181f700a90106049804f02da013c06882e904560fd40b4403b809e05b2018c093043a116402780d1035200c4027821d0356073c049845901a2029c8ac808a8063013c047816c8037013c02d82e9011204ac07381ab0376157417d801b0126034423081a30076191c018806f08fe122406a80b302961ccc020863b082e047c067855f00a20232044c6470111039e02d81cf01aa191c02782fb05ce162405340898126013c00d846105f6034404481f7042d016e14981f900b607440f083bd0426271402782fb0036024c06882e9037606ac10a846103464b7c23f8489016613fc3598a49084e105c10582388167013c050c2fb05ce06ba04fc09b04f9024e0128243089a125a044c6b11fce06a202ac0f9102a1aca027c461011249cc027822100ce13540498c3304da0fa4150825b016623cc0db80e708360f24203864701aa023419489c5140e0874171806f08fe027c050805503d2030c08481271e163c4c77e805903b2131c22e405585420fa420d84070652281c06a864704da188c08981fb2592019408b812901b603142ba84f119aa015208bc647024e09347794113860a2adc59980991c950286323844b060a3b8204fc0cf0445024e26a808924e60b74027822100ce018c04f8071033a121423f848902260f941f182f710e60a9c08a809303e202842544093809202e431d8eb10a52024c2938e6706f6))) (q (q (ReplayFast.packedGroup 6 0x34031863b0092069c0ba80c1006607c425f87290df61a4c011400d80020a7c02792c9029d002e0008009000e005c14f827300c618ec02482df03e2052472681951cc500260008017080a0a7c027827905f209c4150836d0836072c1f284cf009208d2003c04f0041001600281490a860192002c38f1da50006000800b00221184002804f03a215642b1800905020b9420f9193001e0064128848502fe022c3518512800300040088017001607b40f5800503a2001a005c00503be004400b81d1001a0d24027817d0002118400585590ac6049400783a7003212140c981551e5a1a8c289817e801b004400084610016077c00b804f03a20e84967840d024a0ecc0cb803903023dc2005c64703be004402781d10016479c1d090ab0582008406f400b8022005c002800b05220fe2005c1df23c20044323914b005600a48b78005001a04b495481d5001500ae0088647080e45c42b4856705020f9c96783b1083a3e9494a40298022191c203802900124672014c011002e074400081ed03d60014003cac90a864b2403240058002077c008801703a201a415881888003077c008800700c60fa48f380010022013c0ef80070562018c1dc839f0276005c0e381d102fa051c793400183be001c03183b9073e00143358011002e07440008b9116be028c5b64001800e077c1588011002e018c1dc839f038e15641bb8623000a19ac0348403137e01fc39486fb0ed208f40008c4f084231aa000c1df00c6001433a8a0700022e82003c00703be004400b804f03a200a4284817d08c2479c8f4823b0072150c50d402988c200a40038011002e0fe40ce802b031e0e8402b402b80223e4c323916f229604b49548f908053001c0ef8011002e07441a4846109aa0fe40ce80dd005200b48f08f928053004400b81d106921a3c29386c903a6266a00cc1df08fe1162003c011002e0fe42308011002e013c2ac8563000e107c00480190052498424284810e8a04da014c011009e181401c401980221184003841f001206740ef8017009e0744014817d0c0a05ec8f391e9081a00641f2809b046900a60088461083e002416e84d5002e013c0e8926102760f8c1d8854307ee32fc032400788c2077c0088017009e07441d0817d08fe06a48f086a3000e007c7c9401183a200a45be81df01a20044148822b07ea0192008c0a7005600bc06d81d1005200445be83b916b2077c1108abd07e202fc06885590ac60d1406980fd05d60bfc16782fd077a4c1c154402f8052077c008822103a22af45be83b916b20f7c0d280a701a200bc5ba857d091a020c3688b3b0e360bac9778064805f074401481df0022088455e80a709be2df406880350af600bc03286e1059a201c08d8b64806b029c01481df002208840e88abd16fa281c59d809701a2158c3ab871b0ffe046c5b2824500022cc2017c02903be03440e885630aaa15ec265806502ba19f48e3402b814e00ac0e8802916fa0ee401481df002208840e884df157a2d641ef833b16ea281c59d82ef22c500ae00881d100522df41dc81df0442034423084d5014e2af45ac81a500560d142be848d19a602bc3d9812b01fa1d540b982eb167500ae1dc8b590522281c156822b16761ecc0328097062100a605380290186100c4df872d0dc200bc00882d9052200aa017c1df055a0342014c40303be004411080d103a2158c05380c303d2131c57e803b048a04ac0ef8011044207440618001068a106428b801a802300440ef845908fe1182008c07303be03440e8802f006e0044230803d077200d497a829504c604ec93081b7001e04c40ce8065005202e40a48e5e806b00f41dc802f03be034401b81a9002201cc35192610276077c01780d1006e06a403986a324c200d401ec1df01a200440398543191d0046230807303be03442ac856300221d1424283f8802301cc01b802f007a49841c8802f03be034401b803d00e649842b1887f25e604cc1fc848925c605440088bc8807b00bc0ef80d1006e06a42ac8563001e1a8c24285128073077c0e885630602121405a403783be0744010402f80e60744075802f024600d61dc80e0805f0744958812280570374080802300562c1c5e182f1005e2dd4201930b1aae1ca418a86fb07720bac1308c3a805f0a84011402b854211ba014c2b907e64bd4003830b13fd008695783fe802f013c0394013840a06540c78eba801f019c03e400581a2001c031400180021184001c19d00f9000601a8003002e0674000848b006e0e02000c017033a000c01a85eb009620c406b802101560014028802b00ce0214037814d03e6178c27b800f00020f0c30182d503ca159414d400181ae20c41f5800f00024554027809d01a200a401782a300260054502402f85860af43074029809e02c40af80a0800b00a400185eb0232013c00240298006000441880d7016217ac08c81ab002e06740278029002500ae24380168053005405381c8804306ac00b819d03c60354001800101ae20c490a8211087a013c04e806f23ba44f427d91b5098606c40bc8013002a029a00bc003007a019c0428d14801f013c17d800585ce004a001c04f006a000c04e808501a20884007805f0a3a18045338213000a3d1c8fb861b1b0e00e40358531009e0fd40b481ff00590016001800f0a3a084c02f8a670c020214027819d00e2) (ReplayFast.packedGroup 4 0x3c23f804f04a20a6c14f8d9b074205f40728241071e452c02440098002013c14f8003074e002409d800f05360114006801104e6452c05c80490c76393c09a8e5a80230004027829f00060e9c004800f0536011413980ec801b013c00980010012013c001800f053601141d3829f001a06e40638305004a0bc4061857503da00c2006c0d50006013c1d083950002000c0078647009e0a7c1d3800902760a6c0228ed303163b12004c0010006003c14e800925060c1c35184770505002600084f3053a076c00183a7001e0a7c02786050ba20c84351801c800700041138001053e013c00680090006013c0088395002736ec13c4011809e0024005801704fe371c1c780128013004435980190bd200043c9800b00221acc004829b002e000c14f84410032169c6cf80f501d10066203800b00220d642124011811e0022006c13925cd002e000827280130874003c00100f1000e00b804f00fa0004001869b0d62001c0bb81990d5a4bf4202829f0536181430b819100160a740e48201012a15840268323001211e4345826b094645c4011806d03ae03dc085400b80061a6c358847d04e900261f190fb00c20e62003c53b04b211f419340038002013c00381ab00060722003c00700020a7c0278d9a800f44c40008009000e005c14f800b020a)) (q (ReplayFast.packedGroup 3 0x3440048243035600541748b0f0046004c046800f16fa007c00d81430039003e001800f01a1007e00180d1048606ac0d9801f008a003c005803a802304346474005800a004200ac0150021007e1cd8010803b03c4008400180020aca00cc2d90021005e013801080270264008c00300162812007c1670035003600081ce801304741c2400583da0102001c04f00060e840048005038609fa002c001044e0004139800100220034001800f05360024031804f04a20e840be804523c20012008c0010006003421b800900c6003c027825105360a7c6cd83a102fa011402391e1003e0124734400d8002002403184610006) (q (ReplayFast.packedGroup 2 0x5c6118bfb030e1342002c3d30e350006005800301a2007c0048015035a2c3c007822d000a0f2c27980230afa1234046800318c2000438d81bd038204140f78c428003000c3ff87b1000100160018015035a2c3c0118011000a2f2200ac09d00062df400c8022801f000c04e80d08013000c54d800308c2) (ReplayFast.packedGroup 1 0x1a001c1918003000206ec0d985610aee076c0118b0f191e069400984f1091a00140b28c430dfe204c40187b30c4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30833 : (runProg 6 (evenMask 217) (s30833,get4 s30833 0) p30833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [12] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h39 h44 h56 h63 h64 h68 h72 h80 h84 h103 h108 h120 h124 h127
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u39 Z2795 39) 56) 63)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have u62 := (R u64 (R u63 (R u56 Z3266 56) 63) 64)
  have u48 := (R u64 (R u63 (R u56 Z3272 56) 63) 64)
  have u32 := (R u64 (R u63 (R u56 Z3273 56) 63) 64)
  have good : Claims4 f s30833 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R Z7429 u80 80),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4853 u32 32) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5471 u62 62),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2605 113),Z6580,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4132,(R Z7553 u55 55),(R u1 Z195 1)⟩,⟨Z1124,Z4985,Z1124,Z1124⟩,⟨(R u68 Z1854 68),(R (R Z5715 u32 32) u62 62),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 Z2986 124),Z6948,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4414 u62 62),Z7736,(R u65 Z447 65)⟩,⟨(R u29 Z1255 29),Z5132,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2139 44),Z6172,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3412,Z7110,Z3412,Z3412⟩⟩,⟨⟨Z563,(R Z4754 u72 72),Z563,Z563⟩,⟨Z1409,Z5270,Z1409,Z1409⟩,⟨(R u109 Z2357 109),Z6362,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3587,Z7281,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3994 u72 72),(R Z7455 u80 80),(R u65 Z29 65)⟩,⟨Z941,(R (R (R Z4896 u48 48) u62 62) u72 72),Z941,Z941⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5537 u32 32) u48 48),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2731,(R Z6658 u55 55),Z2731,Z2731⟩⟩,⟨⟨Z268,Z4168,Z7599,Z268⟩,⟨Z1145,(R Z5016 u48 48),Z1145,Z1145⟩,⟨Z1943,(R (R Z5781 u48 48) u62 62),Z1943,Z1943⟩,⟨(R u124 Z3080 124),Z6983,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z489,(R Z4516 u32 32),Z7810,Z489⟩,⟨Z1328,Z5172,Z1328,Z1328⟩,⟨(R u44 Z2191 44),Z6216,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3455,(R Z7159 u55 55),Z3455,Z3455⟩⟩,⟨⟨(R u68 Z605 68),(R Z4775 u72 72),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u124 Z1446 124),(R Z5321 u84 84),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6416,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3645,Z7314,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4030 u48 48) u72 72),(R Z7497 u55 55),(R u65 Z66 65)⟩,⟨Z993,(R Z4926 u32 32),Z993,Z993⟩,⟨Z1756,(R (R Z5603 u32 32) u48 48),Z1756,Z1756⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6886 u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z308,Z4220,Z7649,Z308⟩,⟨Z1181,Z5064,Z1181,Z1181⟩,⟨Z1973,Z6058,Z1973,Z1973⟩,⟨(R Z3206 u128 128),Z7042,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z511,Z4563,Z511,Z511⟩,⟨Z1354,Z5215,Z1354,Z1354⟩,⟨(R u44 Z2244 44),Z6264,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3498,Z7203,Z3498,Z3498⟩⟩,⟨⟨Z695,(R (R Z4802 u32 32) u72 72),Z695,Z695⟩,⟨(R u93 Z1486 93),(R (R Z5363 u32 32) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2519 113),Z6464,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3726,Z7356,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4082,Z7523,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u93 Z1076 93),Z4956,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1818,(R (R Z5661 u32 32) u62 62),Z1818,Z1818⟩,⟨(R u56 (R Z2863 u55 55) 56),Z6920,(R u56 (R Z2863 u55 55) 56),(R u56 (R Z2863 u55 55) 56)⟩⟩,⟨⟨Z361,(R Z4278 u84 84),(R Z7693 u55 55),Z361⟩,⟨Z1204,Z5095,Z1204,Z1204⟩,⟨(R u56 Z2042 56),Z6114,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3335,(R (R Z7078 u55 55) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z542,(R Z4734 u72 72),Z542,Z542⟩,⟨Z1381,(R Z5242 u48 48),Z1381,Z1381⟩,⟨(R u109 Z2317 109),(R Z6314 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3539,Z7230,Z3539,Z3539⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4827 u32 32) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5406 u62 62) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2553 113),(R Z6518 u55 55),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3800,(R Z7403 u80 80),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R Z7435 u80 80),(R u1 Z12 1)⟩,⟨Z905,(R Z4862 u72 72),Z905,Z905⟩,⟨(R u93 Z1582 93),(R Z5489 u48 48),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2615 113),(R Z6588 u55 55),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4143,Z7568,(R u65 Z226 65)⟩,⟨Z1132,Z4992,Z1132,Z1132⟩,⟨(R u68 Z1863 68),(R (R Z5723 u32 32) u62 62),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2991,(R Z6955 u55 55),Z2991,Z2991⟩⟩,⟨⟨Z469,Z4431,Z7746,Z469⟩,⟨(R u93 Z1292 93),(R Z5141 u32 32),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2152 44),Z6184,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3420,Z7120,Z3420,Z3420⟩⟩,⟨⟨Z568,(R Z4758 u72 72),Z568,Z568⟩,⟨Z1413,Z5278,Z1413,Z1413⟩,⟨(R u109 Z2361 109),Z6370,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3595,(R Z7295 u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4006 u32 32) u72 72),(R (R Z7475 u55 55) u80 80),(R u65 Z34 65)⟩,⟨Z960,Z4907,Z960,Z960⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5554 u48 48),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2769,(R Z6674 u55 55),Z2769,Z2769⟩⟩,⟨⟨Z282,(R Z4184 u62 62),Z7624,Z282⟩,⟨Z1154,(R Z5024 u48 48),Z1154,Z1154⟩,⟨Z1948,(R Z5805 u62 62),Z1948,Z1948⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6992,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨Z497,(R Z4526 u32 32),Z7846,Z497⟩,⟨Z1333,(R Z5181 u62 62),Z1333,Z1333⟩,⟨(R u44 Z2198 44),(R Z6234 u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3462,Z7177,Z3462,Z3462⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4782 u62 62) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u124 Z1455 124),(R (R Z5329 u32 32) u84 84),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u113 Z2507 113),Z6428,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3671,Z7326,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4043 u62 62) u72 72),Z7504,(R u65 Z70 65)⟩,⟨Z1000,Z4931,Z1000,Z1000⟩,⟨Z1762,(R Z5612 u48 48),Z1762,Z1762⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6893,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z321,Z4231,Z7655,Z321⟩,⟨Z1187,(R Z5071 u62 62),Z1187,Z1187⟩,⟨(R u39 Z1984 39),Z6068,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u64 (R u63 Z3218 63) 64),Z7054,(R u64 (R u63 Z3218 63) 64),(R u64 (R u63 Z3218 63) 64)⟩⟩,⟨⟨Z519,Z4599,Z519,Z519⟩,⟨Z1359,Z5223,Z1359,Z1359⟩,⟨(R (R (R u44 Z2263 44) u48 48) u60 60),(R Z6278 u55 55),(R (R (R u44 Z2263 44) u48 48) u60 60),(R (R (R u44 Z2263 44) u48 48) u60 60)⟩,⟨Z3505,Z7210,Z3505,Z3505⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4808 u48 48) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1490 93),(R (R (R Z5371 u32 32) u62 62) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2524 49),(R Z6480 u55 55),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3732,(R Z7366 u55 55),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4094,Z7531,(R u65 Z128 65)⟩,⟨Z1095,(R Z4961 u48 48),Z1095,Z1095⟩,⟨(R u44 Z1823 44),(R Z5670 u62 62),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2942,(R Z6928 u55 55),Z2942,Z2942⟩⟩,⟨⟨Z368,(R (R Z4306 u62 62) u84 84),Z7700,Z368⟩,⟨(R u56 Z1211 56),Z5102,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6130,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z3375,Z7084,Z3375,Z3375⟩⟩,⟨⟨Z546,(R Z4738 u72 72),Z546,Z546⟩,⟨Z1386,Z5249,Z1386,Z1386⟩,⟨(R u109 Z2321 109),(R Z6328 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3564,Z7236,Z3564,Z3564⟩⟩,⟨⟨Z779,(R (R Z4833 u48 48) u72 72),Z779,Z779⟩,⟨(R u93 Z1530 93),(R Z5426 u48 48),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2557 113),Z6534,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3843,(R Z7409 u80 80),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3974 u72 72),(R Z7441 u80 80),(R u65 Z21 65)⟩,⟨Z926,(R Z4870 u72 72),Z926,Z926⟩,⟨(R Z1604 u127 127),Z5514,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2628,Z6610,Z2628,Z2628⟩⟩,⟨⟨Z255,Z4150,Z7579,Z255⟩,⟨Z1137,(R Z5002 u32 32),Z1137,Z1137⟩,⟨(R u109 Z1905 109),(R (R Z5738 u32 32) u48 48),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z3023 u60 60),Z6972,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z478,(R Z4450 u48 48),Z7770,Z478⟩,⟨Z1309,Z5148,Z1309,Z1309⟩,⟨Z2182,Z6192,Z2182,Z2182⟩,⟨Z3427,Z7131,Z3427,Z3427⟩⟩,⟨⟨Z577,(R (R Z4766 u62 62) u72 72),Z577,Z577⟩,⟨Z1427,Z5292,Z1427,Z1427⟩,⟨(R u109 Z2365 109),(R Z6388 u55 55),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3632,(R Z7302 u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4013 u72 72),(R Z7486 u80 80),(R u1 Z42 1)⟩,⟨Z982,Z4914,Z982,Z982⟩,⟨Z1712,(R Z5587 u32 32),Z1712,Z1712⟩,⟨Z2779,Z6682,Z2779,Z2779⟩⟩,⟨⟨Z293,Z4206,Z7635,Z293⟩,⟨(R Z1171 u55 55),(R Z5040 u62 62),(R Z1171 u55 55),(R Z1171 u55 55)⟩,⟨Z1962,(R (R Z5855 u48 48) u62 62),Z1962,Z1962⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z7004,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨Z501,(R Z4531 u32 32),Z501,Z501⟩,⟨Z1342,(R (R Z5197 u32 32) u84 84),Z1342,Z1342⟩,⟨(R Z2215 u47 47),Z6244,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3467,(R Z7189 u80 80),Z3467,Z3467⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4788 u32 32) u72 72) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1469 29),(R Z5345 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2511 113),Z6440,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3680,Z7340,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4054,Z7509,(R u1 Z100 1)⟩,⟨(R Z1010 u4 4),(R Z4942 u84 84),(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1789,(R Z5620 u48 48),Z1789,Z1789⟩,⟨(R u56 Z2853 56),Z6903,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4247 u62 62),Z7673,(R (R Z348 u72 72) u103 103)⟩,⟨Z1195,(R Z5078 u84 84),Z1195,Z1195⟩,⟨(R (R (R u39 Z2002 39) u47 47) u55 55),Z6080,(R (R (R u39 Z2002 39) u47 47) u55 55),(R (R (R u39 Z2002 39) u47 47) u55 55)⟩,⟨Z3319,Z7060,Z3319,Z3319⟩⟩,⟨⟨Z531,Z4651,Z531,Z531⟩,⟨Z1368,Z5228,Z1368,Z1368⟩,⟨(R (R (R u44 Z2267 44) u48 48) u60 60),(R Z6294 u80 80),(R (R (R u44 Z2267 44) u48 48) u60 60),(R (R (R u44 Z2267 44) u48 48) u60 60)⟩,⟨Z3521,Z7216,Z3521,Z3521⟩⟩,⟨⟨Z724,(R (R Z4815 u32 32) u72 72),Z724,Z724⟩,⟨(R u93 Z1494 93),(R (R Z5380 u62 62) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2529 49),Z6488,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3739,Z7389,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),(R Z4102 u48 48),Z7536,(R u68 Z182 68)⟩,⟨Z1111,Z4970,Z1111,Z1111⟩,⟨Z1830,(R Z5688 u48 48),Z1830,Z1830⟩,⟨(R Z2970 u60 60),(R Z6934 u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z377,Z4334,Z7707,Z377⟩,⟨(R u56 Z1220 56),Z5117,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u45 Z2084 45),Z6140,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3385,Z7089,Z3385,Z3385⟩⟩,⟨⟨Z551,(R Z4742 u72 72),Z551,Z551⟩,⟨Z1395,(R Z5256 u62 62),Z1395,Z1395⟩,⟨(R u109 Z2325 109),(R Z6341 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3574,(R Z7244 u55 55),Z3574,Z3574⟩⟩,⟨⟨(R (R Z802 u32 32) u48 48),(R Z4840 u72 72),(R (R Z802 u32 32) u48 48),(R (R Z802 u32 32) u48 48)⟩,⟨(R u93 Z1534 93),(R Z5452 u62 62),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2578 49),Z6548,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3854,(R Z7415 u80 80),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3986 u72 72) u84 84),(R Z7448 u80 80),(R u65 Z25 65)⟩,⟨(R Z932 u84 84),(R (R Z4884 u48 48) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1654 u128 128),Z5526,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u124 Z2668 124),Z6620,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z262,Z4163,(R Z7584 u55 55),Z262⟩,⟨Z1141,(R (R Z5007 u32 32) u48 48),Z1141,Z1141⟩,⟨Z1936,Z5768,Z1936,Z1936⟩,⟨(R u124 Z3034 124),Z6977,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z483,Z4479,Z7784,Z483⟩,⟨Z1321,(R Z5155 u62 62),Z1321,Z1321⟩,⟨(R Z2186 u108 108),Z6204,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3434,(R Z7141 u55 55),Z3434,Z3434⟩⟩,⟨⟨(R Z586 u4 4),(R Z4771 u72 72),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1440,(R (R Z5305 u48 48) u62 62),Z1440,Z1440⟩,⟨(R (R Z2482 u108 108) u128 128),Z6408,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3639,Z7308,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4022 u72 72),Z7492,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z986 u84 84),(R Z4921 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1736,(R Z5598 u32 32),Z1736,Z1736⟩,⟨(R Z2783 u120 120),(R Z6696 u55 55),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z297 u72 72),Z4214,Z7644,(R Z297 u72 72)⟩,⟨Z1177,Z5058,Z1177,Z1177⟩,⟨Z1969,Z6046,Z1969,Z1969⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7032 u55 55),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z507,(R (R Z4546 u32 32) u62 62),Z507,Z507⟩,⟨Z1347,(R (R Z5206 u62 62) u84 84),Z1347,Z1347⟩,⟨(R Z2238 u108 108),Z6252,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3489,(R Z7196 u80 80),Z3489,Z3489⟩⟩,⟨⟨Z684,(R (R Z4793 u72 72) u84 84),Z684,Z684⟩,⟨(R u29 Z1477 29),(R Z5353 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2515 113),Z6456,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3688,Z7347,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4062,Z7516,(R u1 Z104 1)⟩,⟨Z1042,(R (R Z4950 u62 62) u84 84),Z1042,Z1042⟩,⟨(R Z1813 u103 103),(R Z5641 u62 62),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6909,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4258 u84 84),Z7688,(R Z352 u103 103)⟩,⟨Z1199,(R (R Z5086 u62 62) u84 84),Z1199,Z1199⟩,⟨(R u39 Z2034 39),(R Z6088 u55 55),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z3324,(R Z7069 u80 80),Z3324,Z3324⟩⟩,⟨⟨Z536,(R Z4687 u62 62),Z536,Z536⟩,⟨Z1375,(R Z5236 u32 32),Z1375,Z1375⟩,⟨(R u109 Z2313 109),(R Z6306 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3531,(R Z7223 u55 55),Z3531,Z3531⟩⟩,⟨⟨(R Z748 u47 47),(R Z4820 u72 72),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u93 Z1499 93),(R Z5397 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2549 113),Z6510,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3793,(R Z7399 u80 80),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u84 84),Z4122,(R Z7542 u55 55),(R (R u68 Z191 68) u84 84)⟩,⟨Z1118,(R Z4980 u32 32),Z1118,Z1118⟩,⟨Z1847,(R Z5708 u32 32),Z1847,Z1847⟩,⟨(R u124 Z2976 124),(R Z6941 u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z429,(R Z4378 u32 32),(R Z7723 u55 55),Z429⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5122 u48 48),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u109 Z2122 109),Z6152,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3395,Z7096,Z3395,Z3395⟩⟩,⟨⟨Z559,(R (R Z4749 u62 62) u72 72),Z559,Z559⟩,⟨Z1405,(R Z5262 u32 32),Z1405,Z1405⟩,⟨(R u45 Z2334 45),Z6353,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3581,Z7251,Z3581,Z3581⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4847 u62 62) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1564 29),(R (R Z5459 u32 32) u48 48),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2591 49),(R Z6556 u55 55),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3866,(R Z7424 u80 80),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R (R Z7430 u55 55) u80 80),(R u1 Z4 1)⟩,⟨Z883,(R (R (R Z4854 u32 32) u48 48) u72 72),Z883,Z883⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5474,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2612 113),Z6582,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4134,Z7559,(R u1 Z206 1)⟩,⟨Z1125,(R Z4986 u48 48),Z1125,Z1125⟩,⟨Z1856,(R Z5718 u32 32),Z1856,Z1856⟩,⟨(R u124 Z2987 124),Z6950,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z455,Z4422,Z7738,Z455⟩,⟨(R u93 Z1281 93),(R Z5133 u48 48),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2147 44),(R Z6174 u80 80),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3413,Z7113,Z3413,Z3413⟩⟩,⟨⟨Z564,(R Z4755 u72 72),Z564,Z564⟩,⟨Z1410,Z5271,Z1410,Z1410⟩,⟨(R u109 Z2358 109),Z6366,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3589,(R Z7283 u55 55),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3996 u72 72),(R (R Z7457 u55 55) u80 80),(R u65 Z30 65)⟩,⟨Z944,Z4904,Z944,Z944⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5540 u32 32) u62 62),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2734,(R Z6660 u55 55),Z2734,Z2734⟩⟩,⟨⟨Z269,(R Z4170 u48 48),Z7606,Z269⟩,⟨Z1146,(R Z5019 u62 62),Z1146,Z1146⟩,⟨Z1945,(R Z5797 u48 48),Z1945,Z1945⟩,⟨(R u124 Z3082 124),Z6984,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z491,(R Z4518 u32 32),(R Z7833 u55 55),Z491⟩,⟨Z1329,(R Z5173 u48 48),Z1329,Z1329⟩,⟨(R u44 Z2192 44),(R Z6220 u55 55),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3456,(R Z7163 u55 55),Z3456,Z3456⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4777 u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 Z1449 124),(R (R Z5322 u48 48) u84 84),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6418,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨Z3647,Z7315,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4031 u48 48) u72 72),Z7501,(R u65 Z67 65)⟩,⟨Z994,Z4927,Z994,Z994⟩,⟨Z1759,(R (R Z5606 u32 32) u62 62),Z1759,Z1759⟩,⟨(R (R Z2835 u120 120) u127 127),Z6887,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u39 Z309 39),Z4226,Z7650,(R u39 Z309 39)⟩,⟨Z1183,Z5066,Z1183,Z1183⟩,⟨Z1974,Z6060,Z1974,Z1974⟩,⟨(R Z3207 u128 128),Z7044,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z512,(R Z4583 u62 62),Z512,Z512⟩,⟨Z1355,(R Z5217 u48 48),Z1355,Z1355⟩,⟨(R u44 Z2246 44),Z6270,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3500,Z7204,Z3500,Z3500⟩⟩,⟨⟨Z696,(R Z4803 u72 72),Z696,Z696⟩,⟨(R u93 Z1487 93),(R (R Z5364 u32 32) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2521 113),Z6470,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3727,Z7357,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4083,Z7525,(R u65 Z125 65)⟩,⟨(R u93 Z1077 93),Z4957,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1819,Z5663,Z1819,Z1819⟩,⟨(R u49 Z2895 49),Z6921,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z362,(R Z4280 u84 84),Z7695,Z362⟩,⟨(R u56 Z1205 56),Z5096,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u56 Z2046 56),Z6118,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3337,(R Z7080 u80 80),Z3337,Z3337⟩⟩,⟨⟨Z543,(R (R Z4735 u72 72) u84 84),Z543,Z543⟩,⟨Z1382,(R Z5245 u62 62),Z1382,Z1382⟩,⟨(R u109 Z2318 109),(R Z6318 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3540,Z7232,Z3540,Z3540⟩⟩,⟨⟨(R Z774 u80 80),(R Z4828 u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1527 93),(R (R (R Z5410 u48 48) u62 62) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2554 113),(R Z6520 u55 55),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3823,(R Z7405 u80 80),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R Z7436 u80 80),(R u1 Z18 1)⟩,⟨Z906,(R (R Z4863 u48 48) u72 72),Z906,Z906⟩,⟨(R u93 Z1590 93),(R Z5497 u62 62),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2616 113),Z6596,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4146 u32 32),Z7569,(R u65 Z233 65)⟩,⟨Z1133,Z4993,Z1133,Z1133⟩,⟨(R Z1865 u108 108),(R Z5732 u32 32),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2997,Z6960,Z2997,Z2997⟩⟩,⟨⟨Z471,Z4434,Z7760,Z471⟩,⟨(R u93 Z1293 93),(R Z5142 u32 32),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,Z6185,Z2156,Z2156⟩,⟨Z3422,(R Z7124 u55 55),Z3422,Z3422⟩⟩,⟨⟨(R u44 Z569 44),(R Z4761 u72 72),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1415,Z5279,Z1415,Z1415⟩,⟨(R u109 Z2362 109),Z6378,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3596,(R Z7296 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4007 u32 32) u72 72),(R Z7477 u80 80),Z35⟩,⟨Z962,(R Z4910 u32 32),Z962,Z962⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5567 u48 48),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2770,(R Z6676 u55 55),Z2770,Z2770⟩⟩,⟨⟨Z283,(R Z4190 u84 84),Z7625,Z283⟩,⟨Z1160,(R Z5027 u62 62),Z1160,Z1160⟩,⟨Z1950,(R (R Z5809 u48 48) u62 62),Z1950,Z1950⟩,⟨(R (R u124 Z3100 124) u128 128),Z6995,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z498,(R Z4527 u32 32),Z498,Z498⟩,⟨Z1335,(R (R Z5185 u48 48) u62 62),Z1335,Z1335⟩,⟨(R u44 Z2199 44),(R Z6236 u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3463,Z7178,Z3463,Z3463⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4784 u72 72) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 Z1458 124),(R (R Z5335 u48 48) u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u113 Z2508 113),Z6430,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3672,Z7334,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4044 u62 62) u72 72),Z7506,(R u65 Z71 65)⟩,⟨Z1002,(R Z4932 u48 48),Z1002,Z1002⟩,⟨Z1763,(R Z5615 u62 62),Z1763,Z1763⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6897 u55 55),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z340,(R Z4234 u48 48),Z7657,Z340⟩,⟨Z1191,(R Z5073 u84 84),Z1191,Z1191⟩,⟨(R (R (R u39 Z1998 39) u47 47) u55 55),Z6070,(R (R (R u39 Z1998 39) u47 47) u55 55),(R (R (R u39 Z1998 39) u47 47) u55 55)⟩,⟨(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),Z7056,(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63)⟩⟩,⟨⟨Z522,(R Z4604 u48 48),Z522,Z522⟩,⟨Z1360,(R Z5224 u32 32),Z1360,Z1360⟩,⟨(R (R u44 Z2264 44) u48 48),(R Z6280 u55 55),(R (R u44 Z2264 44) u48 48),(R (R u44 Z2264 44) u48 48)⟩,⟨Z3506,(R Z7211 u55 55),Z3506,Z3506⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4811 u62 62) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1491 93),(R Z5373 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2525 49),Z6482,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3733,(R Z7373 u55 55),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4095,Z7533,(R u65 Z129 65)⟩,⟨Z1102,(R Z4964 u62 62),Z1102,Z1102⟩,⟨Z1824,Z5674,Z1824,Z1824⟩,⟨Z2946,Z6930,Z2946,Z2946⟩⟩,⟨⟨Z369,Z4314,Z7702,Z369⟩,⟨Z1213,(R Z5104 u32 32),Z1213,Z1213⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6132,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z3376,Z7085,Z3376,Z3376⟩⟩,⟨⟨Z547,(R Z4739 u72 72),Z547,Z547⟩,⟨Z1388,Z5251,Z1388,Z1388⟩,⟨(R u109 Z2322 109),(R Z6330 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3566,Z7238,Z3566,Z3566⟩⟩,⟨⟨Z782,(R (R Z4836 u62 62) u72 72),Z782,Z782⟩,⟨(R u93 Z1531 93),(R Z5438 u48 48),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2558 113),Z6536,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3847,(R Z7411 u80 80),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3975 u72 72),(R Z7442 u80 80),(R u65 Z22 65)⟩,⟨Z927,(R (R Z4871 u48 48) u72 72),Z927,Z927⟩,⟨Z1637,(R Z5516 u48 48),Z1637,Z1637⟩,⟨(R u56 Z2647 56),Z6612,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z256,Z4151,Z7580,Z256⟩,⟨Z1138,(R Z5003 u32 32),Z1138,Z1138⟩,⟨(R u109 Z1906 109),(R (R Z5741 u32 32) u62 62),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z3028 124),Z6973,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z479,(R Z4452 u48 48),Z7774,Z479⟩,⟨Z1310,Z5150,Z1310,Z1310⟩,⟨(R Z2183 u108 108),Z6196,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3428,(R Z7133 u55 55),Z3428,Z3428⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z4768 u72 72) u84 84),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R Z1437 u60 60),(R Z5293 u48 48),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2409 109),Z6402,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3633,(R (R Z7303 u55 55) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4014 u72 72),Z7489,(R u1 Z43 1)⟩,⟨(R Z983 u84 84),Z4915,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1723,Z5588,Z1723,Z1723⟩,⟨Z2780,Z6684,Z2780,Z2780⟩⟩,⟨⟨(R Z294 u72 72),(R Z4210 u32 32),Z7637,(R Z294 u72 72)⟩,⟨(R Z1172 u55 55),(R Z5045 u62 62),(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1963,Z6030,Z1963,Z1963⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z7007,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨Z503,(R Z4532 u32 32),Z503,Z503⟩,⟨Z1343,(R Z5199 u84 84),Z1343,Z1343⟩,⟨Z2235,Z6246,Z2235,Z2235⟩,⟨Z3471,(R Z7190 u80 80),Z3471,Z3471⟩⟩,⟨⟨Z671,(R (R Z4789 u72 72) u84 84),Z671,Z671⟩,⟨(R u29 Z1470 29),(R (R Z5347 u48 48) u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2512 113),Z6450,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3682,Z7341,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4055,Z7510,(R u1 Z101 1)⟩,⟨(R Z1012 u4 4),(R Z4943 u84 84),(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨Z1799,Z5632,Z1799,Z1799⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6904,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4248 u62 62),(R Z7674 u55 55),(R (R Z349 u72 72) u103 103)⟩,⟨Z1196,(R Z5079 u84 84),Z1196,Z1196⟩,⟨(R (R (R u39 Z2003 39) u47 47) u55 55),Z6082,(R (R (R u39 Z2003 39) u47 47) u55 55),(R (R (R u39 Z2003 39) u47 47) u55 55)⟩,⟨Z3320,(R Z7064 u55 55),Z3320,Z3320⟩⟩,⟨⟨Z533,Z4652,Z533,Z533⟩,⟨Z1369,Z5229,Z1369,Z1369⟩,⟨(R (R (R u44 Z2268 44) u48 48) u60 60),(R Z6298 u80 80),(R (R (R u44 Z2268 44) u48 48) u60 60),(R (R (R u44 Z2268 44) u48 48) u60 60)⟩,⟨Z3527,Z7218,Z3527,Z3527⟩⟩,⟨⟨Z729,(R Z4816 u72 72),Z729,Z729⟩,⟨(R u93 Z1495 93),(R Z5383 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2530 49),Z6496,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3741,Z7390,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u72 72) u84 84),(R Z4104 u48 48),Z7537,(R (R (R u68 Z188 68) u72 72) u84 84)⟩,⟨Z1114,Z4973,Z1114,Z1114⟩,⟨(R u44 Z1832 44),(R Z5691 u62 62),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2972 u60 60) u62 62),(R Z6935 u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R Z378 u4 4),Z4336,(R Z7708 u55 55),(R Z378 u4 4)⟩,⟨Z1229,Z5118,Z1229,Z1229⟩,⟨(R u109 Z2110 109),Z6146,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3392,(R Z7091 u55 55),Z3392,Z3392⟩⟩,⟨⟨Z555,(R Z4744 u72 72),Z555,Z555⟩,⟨Z1396,(R Z5258 u32 32),Z1396,Z1396⟩,⟨(R u109 Z2326 109),(R Z6342 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3575,Z7246,Z3575,Z3575⟩⟩,⟨⟨(R (R Z803 u32 32) u48 48),(R Z4842 u72 72),(R (R Z803 u32 32) u48 48),(R (R Z803 u32 32) u48 48)⟩,⟨(R u93 Z1535 93),(R Z5454 u32 32),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2579 49),Z6550,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3856,(R Z7417 u80 80),Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3990 u72 72),(R (R Z7449 u55 55) u80 80),(R u65 Z26 65)⟩,⟨(R Z933 u84 84),(R (R Z4887 u62 62) u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5527 u48 48),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6624,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z263,Z4164,Z7588,Z263⟩,⟨Z1142,(R (R Z5010 u32 32) u62 62),Z1142,Z1142⟩,⟨Z1937,(R Z5772 u62 62),Z1937,Z1937⟩,⟨(R u124 Z3035 124),(R Z6978 u55 55),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z485,Z4487,Z7788,Z485⟩,⟨Z1322,Z5158,Z1322,Z1322⟩,⟨Z2187,Z6210,Z2187,Z2187⟩,⟨Z3451,Z7143,Z3451,Z3451⟩⟩,⟨⟨(R u68 Z593 68),(R Z4772 u72 72),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1442,(R Z5313 u84 84),Z1442,Z1442⟩,⟨(R (R Z2483 u80 80) u108 108),Z6410,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3641,Z7309,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4023 u72 72),Z7493,(R u68 (R u65 Z63 65) 68)⟩,⟨Z988,Z4923,Z988,Z988⟩,⟨Z1737,(R Z5599 u32 32),Z1737,Z1737⟩,⟨(R Z2784 u120 120),Z6704,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z298,Z4215,Z7646,Z298⟩,⟨Z1178,Z5059,Z1178,Z1178⟩,⟨Z1970,Z6050,Z1970,Z1970⟩,⟨Z3201,Z7037,Z3201,Z3201⟩⟩,⟨⟨Z508,(R (R Z4547 u32 32) u62 62),Z508,Z508⟩,⟨Z1348,(R Z5211 u32 32),Z1348,Z1348⟩,⟨(R Z2239 u108 108),Z6256,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3493,(R (R Z7198 u55 55) u80 80),Z3493,Z3493⟩⟩,⟨⟨Z692,(R (R (R Z4794 u48 48) u72 72) u84 84),Z692,Z692⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5354 u84 84),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2516 113),Z6458,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3708,Z7348,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4070,Z7517,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u29 Z1044 29),Z4952,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1814 u103 103),(R (R Z5645 u48 48) u62 62),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6912,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z355,(R (R Z4270 u32 32) u84 84),Z7689,Z355⟩,⟨Z1200,(R Z5091 u32 32),Z1200,Z1200⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6092,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z3325,(R Z7070 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z537,(R (R Z4702 u48 48) u62 62),Z537,Z537⟩,⟨Z1376,Z5237,Z1376,Z1376⟩,⟨(R u109 Z2314 109),(R Z6308 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3533,Z7225,Z3533,Z3533⟩⟩,⟨⟨(R Z750 u47 47),(R (R Z4821 u48 48) u72 72),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1500,(R (R Z5398 u48 48) u84 84),Z1500,Z1500⟩,⟨(R u113 Z2550 113),Z6512,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3794,(R Z7400 u80 80),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u72 72) u84 84),Z4123,Z7543,(R (R (R u68 Z192 68) u72 72) u84 84)⟩,⟨Z1119,Z4981,Z1119,Z1119⟩,⟨(R u68 Z1848 68),(R Z5710 u32 32),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 Z2983 124),(R (R Z6942 u55 55) u80 80),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4386,Z7725,(R u65 Z434 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R Z5125 u62 62),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z2133,(R Z6153 u55 55),Z2133,Z2133⟩,⟨Z3397,Z7099,Z3397,Z3397⟩⟩,⟨⟨Z560,(R Z4751 u72 72),Z560,Z560⟩,⟨Z1406,(R (R Z5263 u32 32) u48 48),Z1406,Z1406⟩,⟨(R u45 Z2336 45),Z6354,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3582,Z7259,Z3582,Z3582⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4849 u32 32) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1565 29),(R (R Z5462 u32 32) u62 62),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2602 113),Z6560,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3868,(R Z7425 u80 80),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R Z7432 u80 80),(R u1 Z5 1)⟩,⟨Z894,(R (R (R Z4857 u32 32) u62 62) u72 72),Z894,Z894⟩,⟨(R u93 Z1580 93),(R Z5476 u48 48),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2613 113),Z6584,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4136,(R Z7562 u55 55),(R u1 Z207 1)⟩,⟨Z1128,(R Z4989 u62 62),Z1128,Z1128⟩,⟨(R u68 Z1857 68),(R Z5719 u32 32),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u124 Z2988 124),Z6951,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z459,(R Z4426 u32 32),Z7739,Z459⟩,⟨(R u93 Z1286 93),(R Z5138 u32 32),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2150 44),Z6178,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3417,(R Z7114 u55 55),Z3417,Z3417⟩⟩,⟨⟨Z565,(R Z4756 u72 72),Z565,Z565⟩,⟨Z1411,(R Z5272 u48 48),Z1411,Z1411⟩,⟨(R u109 Z2359 109),Z6368,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3591,Z7285,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3998 u72 72),(R Z7459 u80 80),(R u65 Z31 65)⟩,⟨Z958,(R Z4905 u84 84),Z958,Z958⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5545,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u56 Z2750 56),Z6664,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z270,(R Z4182 u62 62),Z7618,Z270⟩,⟨Z1147,Z5022,Z1147,Z1147⟩,⟨Z1946,(R Z5800 u62 62),Z1946,Z1946⟩,⟨(R u124 Z3087 124),Z6987,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z495,(R Z4519 u32 32),Z7835,Z495⟩,⟨Z1330,(R Z5176 u62 62),Z1330,Z1330⟩,⟨(R u44 Z2193 44),Z6224,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3458,Z7165,Z3458,Z3458⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4778 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1451,(R (R Z5325 u62 62) u84 84),Z1451,Z1451⟩,⟨(R u49 Z2492 49),Z6420,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3649,(R Z7316 u55 55),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4032 u48 48) u72 72),Z7502,(R u65 Z68 65)⟩,⟨Z996,Z4928,Z996,Z996⟩,⟨Z1760,Z5610,Z1760,Z1760⟩,⟨(R (R Z2836 u103 103) u120 120),Z6889,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u39 Z310 39),Z4227,Z7652,(R u39 Z310 39)⟩,⟨Z1184,Z5067,Z1184,Z1184⟩,⟨Z1975,Z6064,Z1975,Z1975⟩,⟨(R Z3208 u128 128),(R Z7049 u55 55),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z513,Z4594,Z513,Z513⟩,⟨Z1356,(R Z5220 u62 62),Z1356,Z1356⟩,⟨(R u44 Z2251 44),Z6272,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3501,Z7206,Z3501,Z3501⟩⟩,⟨⟨Z714,(R Z4804 u72 72),Z714,Z714⟩,⟨(R u93 Z1488 93),(R (R Z5367 u32 32) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2522,Z6472,Z2522,Z2522⟩,⟨Z3729,Z7362,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4087,Z7526,(R u65 Z126 65)⟩,⟨(R u93 Z1082 93),Z4959,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1820 44),Z5666,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2921 113),Z6923,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z363,(R Z4288 u84 84),Z7697,Z363⟩,⟨Z1207,(R Z5097 u48 48),Z1207,Z1207⟩,⟨(R u56 Z2049 56),Z6122,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3339,Z7082,Z3339,Z3339⟩⟩,⟨⟨Z544,(R Z4736 u72 72),Z544,Z544⟩,⟨Z1383,(R Z5247 u32 32),Z1383,Z1383⟩,⟨(R u109 Z2319 109),(R Z6320 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3542,(R Z7234 u55 55),Z3542,Z3542⟩⟩,⟨⟨Z776,(R Z4831 u72 72),Z776,Z776⟩,⟨(R u93 Z1528 93),(R Z5420 u32 32),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2555 113),Z6524,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3829,(R Z7406 u80 80),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3935,(R Z7438 u80 80),(R u65 Z19 65)⟩,⟨Z907,(R (R Z4866 u62 62) u72 72),Z907,Z907⟩,⟨(R u93 Z1591 93),(R (R Z5501 u48 48) u62 62),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2617 113),Z6606,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z244,(R Z4147 u32 32),Z7572,Z244⟩,⟨Z1134,(R Z4997 u48 48),Z1134,Z1134⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5733 u32 32) u48 48),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2999,Z6966,Z2999,Z2999⟩⟩,⟨⟨Z472,Z4442,Z7761,Z472⟩,⟨Z1304,(R (R Z5143 u32 32) u48 48),Z1304,Z1304⟩,⟨Z2161,Z6186,Z2161,Z2161⟩,⟨Z3424,Z7128,Z3424,Z3424⟩⟩,⟨⟨(R u44 Z572 44),(R Z4762 u72 72),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1416,(R Z5280 u48 48),Z1416,Z1416⟩,⟨(R u109 Z2363 109),Z6382,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3613,(R Z7298 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4008 u32 32) u72 72),(R Z7481 u80 80),(R u1 Z40 1)⟩,⟨Z979,Z4911,Z979,Z979⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5575 u62 62),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2777,Z6678,Z2777,Z2777⟩⟩,⟨⟨Z290,(R Z4192 u84 84),Z7633,Z290⟩,⟨Z1169,Z5036,Z1169,Z1169⟩,⟨Z1951,(R Z5841 u62 62),Z1951,Z1951⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z6996,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨Z499,(R Z4528 u32 32),Z499,Z499⟩,⟨Z1336,(R Z5194 u84 84),Z1336,Z1336⟩,⟨Z2205,Z6238,Z2205,Z2205⟩,⟨Z3464,(R Z7184 u55 55),Z3464,Z3464⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4785 u72 72) u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1460 u84 84),(R (R Z5341 u32 32) u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u113 Z2509 113),(R Z6434 u55 55),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3675,Z7335,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z88,Z4050,Z7507,Z88⟩,⟨Z1004,(R Z4935 u62 62),Z1004,Z1004⟩,⟨Z1765,Z5618,Z1765,Z1765⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6901,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z343,(R Z4236 u48 48),Z7658,Z343⟩,⟨Z1192,(R Z5076 u84 84),Z1192,Z1192⟩,⟨(R (R u39 Z1999 39) u47 47),Z6072,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z3317,Z7057,Z3317,Z3317⟩⟩,⟨⟨Z524,(R Z4615 u62 62),Z524,Z524⟩,⟨Z1362,Z5225,Z1362,Z1362⟩,⟨(R (R (R u44 Z2265 44) u48 48) u60 60),Z6284,(R (R (R u44 Z2265 44) u48 48) u60 60),(R (R (R u44 Z2265 44) u48 48) u60 60)⟩,⟨Z3508,Z7213,Z3508,Z3508⟩⟩,⟨⟨(R Z721 u80 80),(R Z4813 u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1492 93),(R Z5375 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2526 49),Z6484,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3735,Z7375,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4096,Z7534,(R u65 Z130 65)⟩,⟨Z1107,(R Z4968 u32 32),Z1107,Z1107⟩,⟨(R u44 Z1826 44),(R Z5675 u48 48),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R Z2967 u60 60) u62 62),(R Z6932 u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z373,(R Z4326 u32 32),Z7703,Z373⟩,⟨(R u56 Z1214 56),Z5105,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6136,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z3378,Z7086,Z3378,Z3378⟩⟩,⟨⟨Z548,(R (R Z4740 u32 32) u72 72),Z548,Z548⟩,⟨Z1392,Z5252,Z1392,Z1392⟩,⟨(R u109 Z2323 109),(R (R Z6334 u55 55) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3568,Z7239,Z3568,Z3568⟩⟩,⟨⟨Z788,(R (R Z4838 u32 32) u72 72),Z788,Z788⟩,⟨(R u93 Z1532 93),Z5444,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2575,Z6540,Z2575,Z2575⟩,⟨Z3848,(R Z7412 u80 80),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3981 u72 72),(R Z7444 u80 80),(R u65 Z23 65)⟩,⟨(R Z930 u84 84),(R (R Z4874 u62 62) u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1643,(R Z5519 u62 62),Z1643,Z1643⟩,⟨(R Z2652 u60 60),(R Z6614 u55 55),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z257,Z4156,Z7582,Z257⟩,⟨Z1139,(R Z5005 u32 32),Z1139,Z1139⟩,⟨Z1924,(R (R (R Z5745 u32 32) u48 48) u62 62),Z1924,Z1924⟩,⟨(R u124 Z3029 124),Z6974,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z481,(R Z4471 u32 32),Z7782,Z481⟩,⟨Z1315,Z5151,Z1315,Z1315⟩,⟨(R Z2184 u108 108),Z6198,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3430,Z7137,Z3430,Z3430⟩⟩,⟨⟨(R u44 Z581 44),(R Z4769 u72 72),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R (R Z1438 u32 32) u60 60),(R Z5296 u62 62),(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨(R u109 Z2412 109),Z6404,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3635,(R Z7305 u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4015 u72 72),Z7490,(R u1 Z44 1)⟩,⟨(R Z984 u84 84),(R Z4916 u48 48),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1734,(R Z5593 u48 48),Z1734,Z1734⟩,⟨(R Z2781 u120 120),(R Z6692 u55 55),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4211 u32 32),Z7638,(R Z295 u72 72)⟩,⟨(R Z1173 u55 55),(R (R Z5049 u48 48) u62 62),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1966,(R Z6042 u80 80),Z1966,Z1966⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7022,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z504,(R (R Z4534 u32 32) u48 48),Z504,Z504⟩,⟨Z1344,(R Z5201 u84 84),Z1344,Z1344⟩,⟨(R Z2236 u108 108),Z6248,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3472,(R Z7191 u80 80),Z3472,Z3472⟩⟩,⟨⟨Z682,(R (R Z4790 u72 72) u84 84),Z682,Z682⟩,⟨(R u29 Z1473 29),(R (R Z5350 u62 62) u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2513 113),Z6452,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3684,Z7344,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4058 u84 84),Z7513,(R u1 Z102 1)⟩,⟨(R Z1014 u4 4),(R Z4946 u84 84),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1811,(R Z5633 u48 48),Z1811,Z1811⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6905,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4254 u84 84),(R Z7678 u55 55),(R (R Z350 u72 72) u103 103)⟩,⟨Z1197,(R Z5082 u84 84),Z1197,Z1197⟩,⟨Z2030,(R Z6085 u55 55),Z2030,Z2030⟩,⟨Z3321,Z7066,Z3321,Z3321⟩⟩,⟨⟨Z534,(R Z4667 u62 62),Z534,Z534⟩,⟨Z1370,(R Z5230 u48 48),Z1370,Z1370⟩,⟨(R u45 Z2299 45),(R Z6300 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3528,Z7221,Z3528,Z3528⟩⟩,⟨⟨(R Z746 u47 47),(R Z4817 u72 72),(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R u93 Z1496 93),(R (R Z5385 u48 48) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2531 49),Z6500,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3756,(R Z7393 u55 55),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),(R Z4114 u62 62),Z7540,(R (R u68 Z189 68) u72 72)⟩,⟨Z1116,(R Z4974 u48 48),Z1116,Z1116⟩,⟨(R u44 Z1835 44),(R Z5696 u62 62),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u124 Z2973 124),(R Z6938 u80 80),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z379 u4 4),Z4342,Z7718,(R Z379 u4 4)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5120,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u109 Z2116 109),Z6148,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3393,Z7092,Z3393,Z3393⟩⟩,⟨⟨Z557,(R Z4745 u72 72),Z557,Z557⟩,⟨Z1400,(R Z5259 u32 32),Z1400,Z1400⟩,⟨(R u109 Z2328 109),(R Z6344 u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3577,Z7248,Z3577,Z3577⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4843 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1536 93),(R Z5455 u32 32),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2589 49),Z6552,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3857,(R Z7421 u80 80),Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3991 u72 72),(R Z7450 u80 80),(R u65 Z27 65)⟩,⟨Z934,(R (R Z4889 u48 48) u72 72),Z934,Z934⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5530 u62 62),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2708 113),Z6654,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z265,Z4166,Z7591,Z265⟩,⟨Z1143,Z5014,Z1143,Z1143⟩,⟨Z1940,(R Z5774 u48 48),Z1940,Z1940⟩,⟨Z3041,Z6979,Z3041,Z3041⟩⟩,⟨⟨Z486,(R Z4506 u62 62),Z7789,Z486⟩,⟨Z1323,(R Z5160 u48 48),Z1323,Z1323⟩,⟨(R Z2188 u108 108),Z6212,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3452,Z7146,Z3452,Z3452⟩⟩,⟨⟨Z594,(R (R Z4773 u32 32) u72 72),Z594,Z594⟩,⟨(R u124 Z1443 124),(R (R Z5316 u32 32) u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6412,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3642,Z7311,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4025 u72 72),Z7495,(R u68 (R u65 Z64 65) 68)⟩,⟨Z990,Z4924,Z990,Z990⟩,⟨Z1749,(R Z5601 u32 32),Z1749,Z1749⟩,⟨Z2785,Z6884,Z2785,Z2785⟩⟩,⟨⟨(R Z299 u72 72),Z4216,Z7647,(R Z299 u72 72)⟩,⟨Z1179,(R Z5062 u32 32),Z1179,Z1179⟩,⟨Z1971,Z6052,Z1971,Z1971⟩,⟨Z3202,Z7039,Z3202,Z3202⟩⟩,⟨⟨Z509,(R (R Z4548 u32 32) u62 62),Z509,Z509⟩,⟨Z1349,Z5212,Z1349,Z1349⟩,⟨(R Z2240 u108 108),Z6258,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3495,(R Z7199 u80 80),Z3495,Z3495⟩⟩,⟨⟨Z693,(R (R (R Z4797 u62 62) u72 72) u84 84),Z693,Z693⟩,⟨(R u93 Z1484 93),(R Z5357 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2517 113),Z6460,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3718,(R Z7349 u55 55),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4079 u32 32),(R Z7518 u55 55),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1065,Z4953,Z1065,Z1065⟩,⟨Z1815,(R Z5653 u32 32),Z1815,Z1815⟩,⟨(R u56 Z2859 56),(R Z6913 u55 55),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z356,(R (R Z4272 u32 32) u84 84),Z7691,Z356⟩,⟨Z1201,Z5092,Z1201,Z1201⟩,⟨(R u39 Z2037 39),Z6102,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z3326,(R Z7071 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z539,(R (R Z4704 u48 48) u62 62),Z539,Z539⟩,⟨Z1377,Z5240,Z1377,Z1377⟩,⟨(R u109 Z2315 109),(R Z6310 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3536,Z7227,Z3536,Z3536⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4824 u62 62) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5401 u62 62) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2551 113),Z6514,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3797,(R Z7401 u80 80),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u72 72) u84 84),(R Z4126 u84 84),Z7544,(R (R (R u68 Z193 68) u72 72) u84 84)⟩,⟨Z1121,Z4982,Z1121,Z1121⟩,⟨Z1850,(R Z5711 u32 32),Z1850,Z1850⟩,⟨(R u124 Z2984 124),(R Z6944 u80 80),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4388,Z7733,(R u65 Z440 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R Z5127 u32 32),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z2136,(R Z6154 u55 55),Z2136,Z2136⟩,⟨Z3399,(R Z7103 u55 55),Z3399,Z3399⟩⟩,⟨⟨Z561,(R (R Z4752 u72 72) u84 84),Z561,Z561⟩,⟨Z1407,(R (R Z5266 u32 32) u62 62),Z1407,Z1407⟩,⟨(R u45 Z2338 45),Z6356,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3585,(R Z7261 u55 55),Z3585,Z3585⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4850 u32 32) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5464,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2603 113),Z6572,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3875,(R Z7426 u80 80),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3884,(R Z7434 u80 80),(R u1 Z9 1)⟩,⟨Z897,(R Z4859 u72 72),Z897,Z897⟩,⟨(R u93 Z1581 93),(R Z5479 u62 62),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2614 113),(R Z6586 u55 55),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4138,Z7567,(R u65 Z221 65)⟩,⟨Z1131,(R Z4991 u32 32),Z1131,Z1131⟩,⟨(R u68 Z1860 68),(R (R Z5720 u32 32) u48 48),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2990,Z6954,Z2990,Z2990⟩⟩,⟨⟨Z460,Z4430,Z7742,Z460⟩,⟨(R u93 Z1287 93),(R Z5139 u32 32),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2151 44),Z6182,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3418,Z7119,Z3418,Z3418⟩⟩,⟨⟨Z566,(R (R Z4757 u32 32) u72 72),Z566,Z566⟩,⟨Z1412,(R Z5275 u62 62),Z1412,Z1412⟩,⟨(R u109 Z2360 109),Z6369,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3594,(R Z7293 u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4005 u32 32) u72 72),(R Z7466 u80 80),(R u65 Z32 65)⟩,⟨Z959,Z4906,Z959,Z959⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5549 u62 62),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2768,Z6668,Z2768,Z2768⟩⟩,⟨⟨Z281,(R Z4183 u62 62),(R Z7619 u55 55),Z281⟩,⟨Z1148,Z5023,Z1148,Z1148⟩,⟨Z1947,(R Z5802 u48 48),Z1947,Z1947⟩,⟨(R u124 Z3093 124),(R Z6988 u55 55),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z496,(R Z4520 u32 32),(R Z7844 u55 55),Z496⟩,⟨Z1332,(R Z5178 u48 48),Z1332,Z1332⟩,⟨(R u44 Z2197 44),Z6228,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3460,(R Z7173 u80 80),Z3460,Z3460⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4779 u48 48) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 Z1452 124),(R Z5328 u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2506 113),Z6426,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3651,Z7321,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4042 u62 62) u72 72),Z7503,(R u65 Z69 65)⟩,⟨Z998,Z4930,Z998,Z998⟩,⟨Z1761,Z5611,Z1761,Z1761⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6892,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u39 Z320 39),Z4230,Z7654,(R u39 Z320 39)⟩,⟨Z1186,(R Z5068 u48 48),Z1186,Z1186⟩,⟨Z1976,Z6066,Z1976,Z1976⟩,⟨Z3209,(R Z7053 u80 80),Z3209,Z3209⟩⟩,⟨⟨Z518,Z4595,Z518,Z518⟩,⟨Z1357,Z5222,Z1357,Z1357⟩,⟨(R u44 Z2257 44),Z6274,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3503,Z7207,Z3503,Z3503⟩⟩,⟨⟨(R Z718 u80 80),(R Z4807 u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1489 93),(R (R (R Z5368 u32 32) u48 48) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2523 49),Z6474,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3730,Z7364,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4088,(R Z7527 u55 55),(R u65 Z127 65)⟩,⟨(R u93 Z1083 93),Z4960,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1821,(R Z5667 u48 48),Z1821,Z1821⟩,⟨(R u113 Z2928 113),Z6927,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z367,(R Z4292 u84 84),Z7699,Z367⟩,⟨(R u56 Z1208 56),(R Z5100 u62 62),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2067,Z6126,Z2067,Z2067⟩,⟨Z3372,Z7083,Z3372,Z3372⟩⟩,⟨⟨Z545,(R Z4737 u72 72),Z545,Z545⟩,⟨Z1384,Z5248,Z1384,Z1384⟩,⟨(R u109 Z2320 109),(R Z6326 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3543,Z7235,Z3543,Z3543⟩⟩,⟨⟨Z778,(R Z4832 u72 72),Z778,Z778⟩,⟨(R u93 Z1529 93),Z5421,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2556 113),Z6528,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3830,(R (R Z7407 u55 55) u80 80),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3973 u72 72),(R (R Z7440 u55 55) u80 80),(R u65 Z20 65)⟩,⟨Z908,(R Z4869 u72 72),Z908,Z908⟩,⟨(R u93 Z1593 93),Z5512,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2626,Z6608,Z2626,Z2626⟩⟩,⟨⟨Z247,(R Z4148 u32 32),(R Z7574 u55 55),Z247⟩,⟨Z1135,(R Z5000 u62 62),Z1135,Z1135⟩,⟨(R u45 Z1879 45),(R (R Z5736 u32 32) u62 62),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u63 Z3018 63),Z6971,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z475,Z4446,(R Z7764 u55 55),Z475⟩,⟨Z1307,(R (R Z5146 u32 32) u62 62),Z1307,Z1307⟩,⟨Z2171,Z6188,Z2171,Z2171⟩,⟨Z3425,Z7129,Z3425,Z3425⟩⟩,⟨⟨(R u44 Z575 44),(R (R Z4763 u48 48) u72 72),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1421,(R Z5283 u62 62),Z1421,Z1421⟩,⟨(R u109 Z2364 109),(R Z6386 u55 55),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3620,(R Z7301 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4012 u72 72),(R (R Z7484 u55 55) u80 80),(R u1 Z41 1)⟩,⟨Z980,Z4912,Z980,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5579 u48 48) u62 62),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2778,Z6680,Z2778,Z2778⟩⟩,⟨⟨Z291,Z4202,Z7634,Z291⟩,⟨(R Z1170 u55 55),(R Z5037 u48 48),(R Z1170 u55 55),(R Z1170 u55 55)⟩,⟨Z1960,(R (R Z5845 u48 48) u62 62),Z1960,Z1960⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7003,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z500,(R Z4530 u32 32),Z500,Z500⟩,⟨Z1341,(R Z5196 u84 84),Z1341,Z1341⟩,⟨Z2209,Z6242,Z2209,Z2209⟩,⟨Z3465,(R Z7188 u80 80),Z3465,Z3465⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4787 u72 72) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1468 29),(R Z5343 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2510 113),(R Z6436 u55 55),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3679,(R Z7339 u55 55),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4051,(R Z7508 u55 55),(R u1 Z99 1)⟩,⟨Z1007,(R (R Z4941 u32 32) u84 84),Z1007,Z1007⟩,⟨(R u39 Z1770 39),Z5619,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u56 Z2852 56),(R Z6902 u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4246 u62 62),Z7661,(R Z347 u72 72)⟩,⟨Z1193,(R (R Z5077 u32 32) u84 84),Z1193,Z1193⟩,⟨(R (R (R u39 Z2001 39) u47 47) u55 55),Z6078,(R (R (R u39 Z2001 39) u47 47) u55 55),(R (R (R u39 Z2001 39) u47 47) u55 55)⟩,⟨Z3318,Z7059,Z3318,Z3318⟩⟩,⟨⟨Z529,(R Z4616 u62 62),Z529,Z529⟩,⟨Z1365,Z5226,Z1365,Z1365⟩,⟨(R (R u44 Z2266 44) u60 60),Z6286,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3510,Z7215,Z3510,Z3510⟩⟩,⟨⟨Z722,(R Z4814 u72 72),Z722,Z722⟩,⟨(R u93 Z1493 93),(R Z5376 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2528 49),Z6486,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3738,(R Z7384 u55 55),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4099,(R Z7535 u55 55),(R u68 Z176 68)⟩,⟨Z1108,Z4969,Z1108,Z1108⟩,⟨(R u44 Z1829 44),(R Z5678 u62 62),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2969 u60 60) u62 62),(R Z6933 u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R Z375 u4 4),Z4330,Z7706,(R Z375 u4 4)⟩,⟨(R u56 Z1217 56),(R Z5110 u48 48),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R (R Z2082 u72 72) u120 120),Z6138,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z3382,Z7087,Z3382,Z3382⟩⟩,⟨⟨Z550,(R Z4741 u72 72),Z550,Z550⟩,⟨Z1394,(R Z5253 u48 48),Z1394,Z1394⟩,⟨(R u109 Z2324 109),(R (R Z6336 u55 55) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3572,Z7242,Z3572,Z3572⟩⟩,⟨⟨(R Z798 u32 32),(R Z4839 u72 72),(R Z798 u32 32),(R Z798 u32 32)⟩,⟨(R u93 Z1533 93),(R Z5449 u48 48),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2577 49),Z6546,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3850,(R Z7413 u80 80),Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3983 u72 72),(R Z7447 u80 80),(R u65 Z24 65)⟩,⟨(R Z931 u84 84),(R Z4883 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1653 u80 80),Z5522,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u124 Z2662 124),(R Z6616 u55 55),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z261,Z4162,Z7583,Z261⟩,⟨Z1140,(R Z5006 u32 32),Z1140,Z1140⟩,⟨Z1931,(R Z5759 u62 62),Z1931,Z1931⟩,⟨(R u124 Z3033 124),Z6976,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z482,Z4475,(R Z7783 u55 55),Z482⟩,⟨Z1318,(R Z5152 u48 48),Z1318,Z1318⟩,⟨(R Z2185 u108 108),Z6202,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3432,Z7139,Z3432,Z3432⟩⟩,⟨⟨(R u44 Z584 44),(R Z4770 u72 72),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R (R Z1439 u32 32) u60 60),(R Z5301 u62 62),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u109 Z2421 109),Z6406,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3637,Z7307,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4016 u72 72),Z7491,(R u1 Z45 1)⟩,⟨(R Z985 u84 84),(R Z4919 u62 62),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1735,(R Z5596 u62 62),Z1735,Z1735⟩,⟨(R Z2782 u120 120),(R Z6694 u55 55),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4212 u32 32),Z7643,(R Z296 u72 72)⟩,⟨Z1175,(R Z5057 u84 84),Z1175,Z1175⟩,⟨Z1967,(R Z6044 u80 80),Z1967,Z1967⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7029,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z506,(R (R Z4536 u32 32) u48 48),Z506,Z506⟩,⟨Z1345,(R (R Z5203 u48 48) u84 84),Z1345,Z1345⟩,⟨(R Z2237 u108 108),Z6250,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3488,(R Z7192 u80 80),Z3488,Z3488⟩⟩,⟨⟨Z683,(R (R Z4792 u72 72) u84 84),Z683,Z683⟩,⟨(R u29 Z1474 29),(R (R Z5352 u32 32) u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2514 113),Z6454,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3686,Z7345,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4060 u84 84),Z7514,(R u1 Z103 1)⟩,⟨(R Z1015 u4 4),(R (R Z4947 u48 48) u84 84),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R Z1812 u103 103),(R Z5636 u62 62),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u56 Z2856 56),Z6907,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4256 u84 84),Z7680,(R (R Z351 u72 72) u103 103)⟩,⟨Z1198,(R (R Z5083 u48 48) u84 84),Z1198,Z1198⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z6086 u55 55),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨Z3323,(R Z7068 u80 80),Z3323,Z3323⟩⟩,⟨⟨Z535,(R Z4686 u62 62),Z535,Z535⟩,⟨Z1374,(R Z5233 u62 62),Z1374,Z1374⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z6302 u80 80),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3530,Z7222,Z3530,Z3530⟩⟩,⟨⟨(R Z747 u47 47),(R Z4819 u72 72),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u93 Z1497 93),(R (R Z5388 u62 62) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2532 49),Z6504,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3763,(R Z7398 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u84 84),(R Z4115 u62 62),Z7541,(R (R (R u68 Z190 68) u72 72) u84 84)⟩,⟨Z1117,(R Z4977 u62 62),Z1117,Z1117⟩,⟨Z1845,(R (R Z5700 u48 48) u62 62),Z1845,Z1845⟩,⟨(R u124 Z2975 124),(R Z6940 u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4362 u62 62),(R Z7719 u55 55),(R u1 Z408 1)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z5121,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u109 Z2121 109),Z6150,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3394,Z7093,Z3394,Z3394⟩⟩,⟨⟨Z558,(R (R Z4746 u48 48) u72 72),Z558,Z558⟩,⟨Z1403,(R Z5261 u32 32),Z1403,Z1403⟩,⟨Z2329,Z6350,Z2329,Z2329⟩,⟨Z3578,Z7249,Z3578,Z3578⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4844 u48 48) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,(R Z5458 u32 32),Z1553,Z1553⟩,⟨(R u49 Z2590 49),(R Z6554 u55 55),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3861,(R Z7423 u80 80),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3992 u72 72),(R Z7451 u80 80),(R u65 Z28 65)⟩,⟨Z936,(R (R Z4892 u62 62) u72 72),Z936,Z936⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5536 u32 32),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2714 113),Z6656,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z267,Z4167,Z7592,Z267⟩,⟨Z1144,Z5015,Z1144,Z1144⟩,⟨Z1942,(R Z5777 u62 62),Z1942,Z1942⟩,⟨(R Z3051 u127 127),Z6982,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z488,(R Z4515 u32 32),(R Z7792 u55 55),Z488⟩,⟨Z1327,(R Z5163 u62 62),Z1327,Z1327⟩,⟨Z2189,Z6214,Z2189,Z2189⟩,⟨Z3454,(R Z7148 u55 55),Z3454,Z3454⟩⟩,⟨⟨(R u68 Z599 68),(R Z4774 u72 72),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨Z1445,(R Z5318 u84 84),Z1445,Z1445⟩,⟨(R (R Z2485 u80 80) u128 128),Z6414,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3644,Z7312,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4026 u72 72),Z7496,(R u68 (R u65 Z65 65) 68)⟩,⟨Z991,Z4925,Z991,Z991⟩,⟨Z1755,(R Z5602 u32 32),Z1755,Z1755⟩,⟨(R Z2786 u120 120),Z6885,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z300,Z4219,(R Z7648 u55 55),Z300⟩,⟨Z1180,Z5063,Z1180,Z1180⟩,⟨Z1972,Z6054,Z1972,Z1972⟩,⟨(R Z3205 u128 128),Z7041,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z510,Z4555,Z510,Z510⟩,⟨Z1353,Z5213,Z1353,Z1353⟩,⟨Z2241,Z6260,Z2241,Z2241⟩,⟨Z3496,(R Z7200 u80 80),Z3496,Z3496⟩⟩,⟨⟨Z694,(R Z4799 u72 72),Z694,Z694⟩,⟨(R u93 Z1485 93),(R (R Z5358 u48 48) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2518 113),Z6462,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3725,Z7351,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4080 u32 32),Z7522,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u93 Z1070 93),(R Z4955 u32 32),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1817 u103 103),(R (R Z5658 u32 32) u48 48),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z6917 u80 80),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z357,(R Z4274 u84 84),Z7692,Z357⟩,⟨Z1202,Z5093,Z1202,Z1202⟩,⟨(R u56 (R u39 Z2040 39) 56),(R Z6110 u80 80),(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨Z3328,(R Z7074 u80 80),Z3328,Z3328⟩⟩,⟨⟨Z541,(R Z4733 u72 72),Z541,Z541⟩,⟨Z1380,Z5241,Z1380,Z1380⟩,⟨(R u109 Z2316 109),(R Z6312 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3538,Z7229,Z3538,Z3538⟩⟩,⟨⟨(R Z772 u80 80),(R Z4826 u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z5403 u48 48) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2552 113),Z6516,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3799,(R Z7402 u80 80),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z194,(R Z4128 u84 84),Z7552,Z194⟩,⟨Z1122,Z4984,Z1122,Z1122⟩,⟨(R u68 Z1851 68),(R (R Z5712 u32 32) u48 48),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 Z2985 124),Z6947,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4395,Z7735,(R u65 Z446 65)⟩,⟨Z1254,Z5128,Z1254,Z1254⟩,⟨(R u44 Z2138 44),(R Z6156 u55 55),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3401,Z7108,Z3401,Z3401⟩⟩,⟨⟨Z562,(R Z4753 u72 72),Z562,Z562⟩,⟨Z1408,Z5268,Z1408,Z1408⟩,⟨(R u109 Z2356 109),Z6358,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3586,Z7267,Z3586,Z3586⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4852 u32 32) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1567 29),Z5467,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2604 113),Z6578,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3880,(R Z7428 u80 80),Z3880,Z3880⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30833 ok30833)
