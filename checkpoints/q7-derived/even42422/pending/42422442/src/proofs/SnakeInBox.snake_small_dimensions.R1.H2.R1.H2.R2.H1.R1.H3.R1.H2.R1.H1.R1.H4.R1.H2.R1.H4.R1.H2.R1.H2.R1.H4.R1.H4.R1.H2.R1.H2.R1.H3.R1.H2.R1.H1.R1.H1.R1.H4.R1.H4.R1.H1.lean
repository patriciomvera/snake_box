import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s40543 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16712130803) (lf 9002947947960004640806) (lf 57349)) (node (lf 11745419399) (lf 810737552788455440) (lf 11745419399) (lf 11745419399)) (node (lf 175926223028284) (lf 123158724870216) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510321741) (lf 135250333057046) (lf 6510321741) (lf 6510321741))) (node (node (lf 1122313) (lf 2040049) (lf 8560226107782356140102) (lf 1122313)) (node (lf 130304812916909) (lf 1080959579020197934) (lf 130304812916909) (lf 130304812916909)) (node (lf 4899528713) (lf 1008893184392675358) (lf 4899528713) (lf 4899528713)) (node (lf 15638241477) (lf 1044931879700856840) (lf 15638241477) (lf 15638241477))) (node (node (lf 81604190059559036492267526) (lf 3227943) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16308953267) (lf 7084324422609508073488) (lf 16308953267) (lf 16308953267)) (node (lf 61028331806735) (lf 8855392014166615818286) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722662989) (lf 1062927584632946702) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 30238650327047) (lf 3211609) (lf 30238650327047) (lf 30238650327047)) (node (lf 16711622839) (lf 117658348077086) (lf 16711622839) (lf 16711622839)) (node (lf 134704470319301) (lf 8265096220299510841420) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507191877809) (lf 114361021104150) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1335431) (lf 9150697582724241866934) (lf 1071964475265761348) (lf 1335431)) (node (lf 15637880999) (lf 11677491246) (lf 15637880999) (lf 15637880999)) (node (lf 1614019) (lf 16912449614) (lf 1614019) (lf 1614019)) (node (lf 6376054815) (lf 134152231018612) (lf 6376054815) (lf 6376054815))) (node (node (lf 1122437) (lf 3195139) (lf 9003083079038570184784) (lf 1122437)) (node (lf 11142112669538808283150) (lf 918844286085726280) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912455614601) (lf 7822203208151649861676) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 8707754990291166740488) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361898505) (lf 3359031) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322573461) (lf 8855247882485865283600) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535523123217) (lf 1116991671688085556) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104396091565) (lf 7674728318260832927758) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1269899) (lf 3162467) (lf 1269899) (lf 1269899)) (node (lf 1007679) (lf 136350985551916) (lf 1007679) (lf 1007679)) (node (lf 47834326425623) (lf 1117015860944044110) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443662547) (lf 1044943972181000214) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2483200005) (lf 16712130793) (lf 1071986465498316908) (lf 2483200005)) (node (lf 1044936280432230536) (lf 14228414548) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 125908377247941) (lf 7527046288075924013086) (lf 125908377247941) (lf 125908377247941)) (node (lf 942181) (lf 1099008061853302892) (lf 942181) (lf 942181))) (node (node (lf 42332338626571) (lf 3211529) (lf 42332338626571) (lf 42332338626571)) (node (lf 131404458745999) (lf 1080981571400237142) (lf 131404458745999) (lf 131404458745999)) (node (lf 15772246155) (lf 7822338316140471222316) (lf 15772246155) (lf 15772246155)) (node (lf 66528037642341) (lf 9002650696090946486284) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 114908697043081) (lf 3506497) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424767508503) (lf 8265006115321614434320) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709085556937) (lf 7822320312737077985344) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856897071) (lf 891809493175287828) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1581201) (lf 3342703) (lf 1581201) (lf 1581201)) (node (lf 4362575917) (lf 109963242962996) (lf 4362575917) (lf 4362575917)) (node (lf 8120885321) (lf 698134917183275016) (lf 8120885321) (lf 8120885321)) (node (lf 112434676557187077582389332) (lf 936845490522816548) (lf 112434676557187077582389332) (lf 112434676557187077582389332)))) (node (node (node (lf 1543577607) (lf 16980549869) (lf 9076861034940148318264) (lf 1543577607)) (node (lf 59926403964965) (lf 16912449603) (lf 59926403964965) (lf 59926403964965)) (node (lf 118210990497927) (lf 7379562407478526738462) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925283) (lf 96766150230024) (lf 1925283) (lf 1925283))) (node (node (lf 112711552835717) (lf 3162391) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686289) (lf 9664315408) (lf 11879686289) (lf 11879686289)) (node (lf 121510062301381) (lf 8264961095818015064110) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638241481) (lf 8707691942095406694412) (lf 15638241481) (lf 15638241481))) (node (node (lf 945853788618653843) (lf 3457357) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1107989974220161190) (lf 8855391997673941401616) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728595) (lf 9150548936441364922432) (lf 1728595) (lf 1728595)) (node (lf 62129856946257) (lf 936838887815544854) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11611185285) (lf 3424633) (lf 11611185285) (lf 11611185285)) (node (lf 4228309039) (lf 131953610063926) (lf 4228309039) (lf 4228309039)) (node (lf 778267) (lf 85221680791566) (lf 778267) (lf 778267)) (node (lf 9298276040563618513108) (lf 9076734923155465437220) (lf 9298276040563618513108) (lf 9298276040563618513108))))) (node (node (node (node (lf 90119) (lf 16712130775) (lf 882806693846089784) (lf 90119)) (node (lf 15503515783) (lf 900809545336029200) (lf 15503515783) (lf 15503515783)) (node (lf 12953575601) (lf 13690847308) (lf 12953575601) (lf 12953575601)) (node (lf 8389369933) (lf 1062939682415673380) (lf 8389369933) (lf 8389369933))) (node (node (lf 9740205138888510980100) (lf 1974465) (lf 9076734941847163109446) (lf 9740205138888510980100)) (node (lf 130303739076749) (lf 98966985883700) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120437257) (lf 8855392005370522796062) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 1107982274484158472) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938927759) (lf 3375405) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339638579237) (lf 9150359758868735950864) (lf 31339638579237) (lf 31339638579237)) (node (lf 100949364644900102929465414) (lf 8855446057362144362542) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792233005) (lf 7674584203072756809742) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10256777031044682629126) (lf 3359067) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16711622837) (lf 138549069316126) (lf 16711622837) (lf 16711622837)) (node (lf 134705007206549) (lf 9298167931624653324364) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175177937) (lf 134152230699030) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 1597579) (lf 66528440393785) (lf 1044943977013116998) (lf 1597579)) (node (lf 15637815461) (lf 12214362166) (lf 15637815461) (lf 15637815461)) (node (lf 1613893) (lf 136353669906516) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 891820488761327684) (lf 1843423) (lf 1843423))) (node (node (lf 13490069641) (lf 3285391) (lf 9076897090125446414440) (lf 13490069641)) (node (lf 11142328850567594819598) (lf 1008916278633300040) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128106595131529) (lf 810742496161595436) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 8560226073697495678984) (lf 16040927463) (lf 16040927463))) (node (node (lf 1225023080250834952) (lf 3178809) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 134702322458773) (lf 7379517363785671557136) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843418185) (lf 9150593965840568942644) (lf 62127843418185) (lf 62127843418185)) (node (lf 130307497500845) (lf 8707800029585975410702) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 52231030431767) (lf 3211625) (lf 52231030431767) (lf 52231030431767)) (node (lf 1548467) (lf 105564793733166) (lf 1548467) (lf 1548467)) (node (lf 135804653068487) (lf 9298122900026426048596) (lf 135804653068487) (lf 135804653068487)) (node (lf 16309182643) (lf 1107994367903711254) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 10000343173) (lf 16712114361) (lf 7305793459875714990136) (lf 10000343173)) (node (lf 7181017131) (lf 14362001475) (lf 7181017131) (lf 7181017131)) (node (lf 8412670172896167502018) (lf 7084333437505344225310) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106994141370981130044981282) (lf 792710509358055432) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42334217707533) (lf 3326217) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959783715651726) (lf 1080987068958376032) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928820162629) (lf 8265096202707324796972) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282196222757368004680) (lf 7674584201973245181964) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 11879456905) (lf 3195205) (lf 11879456905) (lf 11879456905)) (node (lf 93696104730989123407855654) (lf 7822320286348798918672) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709085556881) (lf 918839882334961728) (lf 123709085556881) (lf 123709085556881)) (node (lf 110620845065368920025317422) (lf 7674674278363839266836) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 303139) (lf 3482023) (lf 303139) (lf 303139)) (node (lf 8389107757) (lf 117659824472116) (lf 8389107757) (lf 8389107757)) (node (lf 8120967241) (lf 96766151057416) (lf 8120967241) (lf 8120967241)) (node (lf 139104664576213) (lf 1098975077108449316) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 2617368583) (lf 16980353213) (lf 8707755023276515573828) (lf 2617368583)) (node (lf 11068316684945203691532) (lf 819744752982736926) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1035937878814244998) (lf 8265006123018195828766) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876069) (lf 7231862342004387381256) (lf 1876069) (lf 1876069))) (node (node (lf 918828891648401546) (lf 3408159) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12953460881) (lf 131951059927056) (lf 12953460881) (lf 12953460881)) (node (lf 130306155323533) (lf 7896107279136445759534) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712016073) (lf 8560226075896518934540) (lf 16712016073) (lf 16712016073))) (node (node (lf 1243039678052057092) (lf 3408207) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 66524816023607) (lf 9150666003643397701648) (lf 66524816023607) (lf 66524816023607)) (node (lf 14295916691) (lf 918844280381472840) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792662171728) (lf 828753594659684374) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 15369281669) (lf 3375485) (lf 15369281669) (lf 15369281669)) (node (lf 12953575599) (lf 112163071557696) (lf 12953575599) (lf 12953575599)) (node (lf 1810643) (lf 1062934733740933134) (lf 1810643) (lf 1810643)) (node (lf 9298262528114529304756) (lf 891809494383247398) (lf 9298262528114529304756) (lf 9298262528114529304756))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136905775308983) (lf 1062950678941237304) (lf 77978150488493595035746308)) (node (lf 11879637157) (lf 1008895936393117712) (lf 11879637157) (lf 11879637157)) (node (lf 12953526449) (lf 131955086458956) (lf 12953526449) (lf 12953526449)) (node (lf 16980353237) (lf 101166882185272) (lf 16980353237) (lf 16980353237))) (node (node (lf 1188989885118226436) (lf 16980582593) (lf 9076861042636729712710) (lf 1188989885118226436)) (node (lf 8707709976289488486540) (lf 1135006073083625524) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7047094345) (lf 8855446048566051340318) (lf 7047094345) (lf 7047094345)) (node (lf 9003074085041038983332) (lf 8707691939896383438856) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 711647915559436422) (lf 3522861) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64325255864357) (lf 7084333429808762830864) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644900102929432590) (lf 8264961099116549947444) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873101) (lf 882802293517877262) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1515669) (lf 3162463) (lf 1515669) (lf 1515669)) (node (lf 516157) (lf 105564659515436) (lf 516157) (lf 516157)) (node (lf 1098999269653364884) (lf 1080980466318344270) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16175145137) (lf 936849882931986454) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 1089541) (lf 8121131113) (lf 1107994371796418630) (lf 1089541)) (node (lf 12416589961) (lf 13423108168) (lf 12416589961) (lf 12416589961)) (node (lf 97926681079912863791333380) (lf 136353804124246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 936857584546742342) (lf 1843297) (lf 1843297))) (node (node (lf 9597722763) (lf 3350935) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155279) (lf 1008918479804039244) (lf 105015240155279) (lf 105015240155279)) (node (lf 1044945627757707400) (lf 7379517379178834346028) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577847527) (lf 9076734907762302648328) (lf 16577847527) (lf 16577847527))) (node (node (lf 114908697059469) (lf 3359035) (lf 114908697059469) (lf 114908697059469)) (node (lf 9002839869819446395028) (lf 7896026197850478526480) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62127843418129) (lf 9150485880549023481910) (lf 62127843418129) (lf 62127843418129)) (node (lf 8855504637150434525356) (lf 9076861011850404134926) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10551960982613777399822) (lf 3391851) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564843) (lf 116559910174766) (lf 1564843) (lf 1564843)) (node (lf 135254360342726) (lf 9298239993616737894484) (lf 135254360342726) (lf 135254360342726)) (node (lf 66528306159669) (lf 1108013059601661974) (lf 66528306159669) (lf 66528306159669)))) (node (node (node (lf 11074117765) (lf 1024123) (lf 7674737348549831868472) (lf 11074117765)) (node (lf 11611234443) (lf 15033172035) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172895966150788) (lf 7822230222052832739358) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 7674485120582419595272) (lf 1876163) (lf 1876163))) (node (node (lf 81000834017446539126980612) (lf 3162383) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751783085) (lf 86871082516496) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928551661581) (lf 8855446056262632734764) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145191) (lf 882802293383659532) (lf 16175145191) (lf 16175145191))) (node (node (lf 7674638247921714299016) (lf 3342661) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 135802102669479) (lf 918813494055895056) (lf 135802102669479) (lf 135802102669479)) (node (lf 132505178546321) (lf 954868679756595264) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175194343) (lf 9076734914359372414996) (lf 16175194343) (lf 16175194343))) (node (node (lf 1400995) (lf 3195253) (lf 1400995) (lf 1400995)) (node (lf 12685058221) (lf 138550545711156) (lf 12685058221) (lf 12685058221)) (node (lf 1549304248956272712) (lf 1044920334828765192) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 139104933028021) (lf 7674728330355460833316) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 4765048839) (lf 2023615) (lf 8560226106682844512324) (lf 4765048839)) (node (lf 97318390292621) (lf 918828892922937388) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120453701) (lf 7896107270340352737310) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 792724803009429512) (lf 7047258149) (lf 7047258149))) (node (node (lf 17043571204107) (lf 3178789) (lf 17043571204107) (lf 17043571204107)) (node (lf 1466419) (lf 6715326490739862650896) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 9150503890549486485550) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 738668406630432782) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136283283) (lf 3539279) (lf 117110136283283) (lf 117110136283283)) (node (lf 1405189058732695604) (lf 95668115193886) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 8929188018558074372242) (lf 1135017065582280776) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194349) (lf 1044926379994693654) (lf 16175194349) (lf 16175194349))) (node (node (lf 8412526040113556504708) (lf 3473789) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564855) (lf 123158187999296) (lf 1564855) (lf 1564855)) (node (lf 1827019) (lf 828747553519894548) (lf 1827019) (lf 1827019)) (node (lf 66528440279095) (lf 1107982276497424422) (lf 66528440279095) (lf 66528440279095))))) (node (node (node (node (lf 1335429) (lf 16577781975) (lf 891820490170613828) (lf 1335429)) (node (lf 12416589991) (lf 10603749406) (lf 12416589991) (lf 12416589991)) (node (lf 565315) (lf 14362001486) (lf 565315) (lf 565315)) (node (lf 6510338135) (lf 114361021718608) (lf 6510338135) (lf 6510338135))) (node (node (lf 13490004103) (lf 16712081601) (lf 9003056057440805912656) (lf 13490004103)) (node (lf 25841409253391) (lf 1008913531129298998) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455614661) (lf 9298275992726942973982) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274567) (lf 8707745983091911983112) (lf 7047274567) (lf 7047274567))) (node (node (lf 783713206178758790) (lf 3522863) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593337364) (lf 7084360451406527102992) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843434573) (lf 9298023803242437673012) (lf 62127843434573) (lf 62127843434573)) (node (lf 130307900154029) (lf 1062946278613024782) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1269787) (lf 3473761) (lf 1269787) (lf 1269787)) (node (lf 1007677) (lf 116559775957036) (lf 1007677) (lf 1007677)) (node (lf 1761367) (lf 1080981565829988430) (lf 1761367) (lf 1761367)) (node (lf 1990771) (lf 1044942872669356054) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4630585349) (lf 13872496543863466164280) (lf 1098992670099800144) (lf 4630585349)) (node (lf 828759099600830600) (lf 13690830915) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 125907840344261) (lf 138553498501216) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305041) (lf 1044949473161969744) (lf 15101305041) (lf 15101305041))) (node (node (lf 13624270987) (lf 3514795) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971407) (lf 1008922877850550356) (lf 131403384971407) (lf 131403384971407)) (node (lf 5302231115) (lf 7822284272944942678060) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 8781713103371979554824) (lf 16577781927) (lf 16577781927))) (node (node (lf 14026940559) (lf 3375425) (lf 14026940559) (lf 14026940559)) (node (lf 31339772796967) (lf 7379562399781945344016) (lf 31339772796967) (lf 31339772796967)) (node (lf 62128917192721) (lf 9298167919530025418806) (lf 62128917192721) (lf 62128917192721)) (node (lf 1957999) (lf 792723704303091732) (lf 1957999) (lf 1957999))) (node (node (lf 999903581552459918) (lf 3162479) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1400987) (lf 136351119769646) (lf 1400987) (lf 1400987)) (node (lf 5839167561) (lf 9298276029010826690656) (lf 5839167561) (lf 5839167561)) (node (lf 66528306044981) (lf 7674593222366639472676) (lf 66528306044981) (lf 66528306044981)))) (node (node (node (lf 13221798021) (lf 14020088513050675347516) (lf 9002947957855609290808) (lf 13221798021)) (node (lf 15771984011) (lf 16644333688) (lf 15771984011) (lf 15771984011)) (node (lf 98531217785703672605851654) (lf 7896026205547059920926) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892547) (lf 7231790284410349322248) (lf 1892547) (lf 1892547))) (node (node (lf 112711552835723) (lf 3522833) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702673) (lf 100065222246416) (lf 11879702673) (lf 11879702673)) (node (lf 130306155323595) (lf 9298276000423524368428) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789388489) (lf 1098975075497836556) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5570224147) (lf 3260743) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651925158) (lf 954842291477528592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1080978823225868432) (lf 8855392024062220468288) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16040911023) (lf 96768029392918) (lf 16040911023) (lf 16040911023))) (node (node (lf 10773348927599370608674) (lf 3252619) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1564735) (lf 12214452278) (lf 1564735) (lf 1564735)) (node (lf 1007709) (lf 738675560435449868) (lf 1007709) (lf 1007709)) (node (lf 139104664461525) (lf 8560226089090658467876) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 11208351879) (lf 2072825) (lf 9076734940747651481668) (lf 11208351879)) (node (lf 103915728511141) (lf 1008913530458210348) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436416071) (lf 8855355976573503766558) (lf 5436416071) (lf 5436416071)) (node (lf 7852564517) (lf 828759097586679816) (lf 7852564517) (lf 7852564517))) (node (node (lf 25840603750411) (lf 3309861) (lf 25840603750411) (lf 25840603750411)) (node (lf 12282405043) (lf 9150296708473952649232) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 1116988373153202222) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 882783596853772302) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136283269) (lf 3359063) (lf 117110136283269) (lf 117110136283269)) (node (lf 136901614297269) (lf 109961766567966) (lf 136901614297269) (lf 136901614297269)) (node (lf 5704818709) (lf 9150666034429723279432) (lf 5704818709) (lf 5704818709)) (node (lf 132507192074449) (lf 1107976775717404694) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10847144912193109418018) (lf 10939924496) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1581121) (lf 112163608428616) (lf 1581121) (lf 1581121)) (node (lf 1663131) (lf 108862053597206) (lf 1663131) (lf 1663131)) (node (lf 13798705064518622167126) (lf 8707745999584586399782) (lf 13798705064518622167126) (lf 13798705064518622167126)))))) (node (node (node (node (node (lf 90117) (lf 136905775538391) (lf 9076734924254977064998) (lf 90117)) (node (lf 15503581351) (lf 819744752043212816) (lf 15503581351) (lf 15503581351)) (node (lf 175926223028280) (lf 131954818023496) (lf 175926223028280) (lf 175926223028280)) (node (lf 8389402717) (lf 747687708499165220) (lf 8389402717) (lf 8389402717))) (node (node (lf 40133315338247) (lf 2040033) (lf 8707800060372300988486) (lf 40133315338247)) (node (lf 130304007577741) (lf 1116988376039227438) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259986953) (lf 1080950779504345118) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 1062946278210371592) (lf 15638241445) (lf 15638241445))) (node (node (lf 81605370723237347941498886) (lf 3260711) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16308920467) (lf 7527046280379342618640) (lf 16308920467) (lf 16308920467)) (node (lf 61028197556295) (lf 9150539919346505515054) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930637) (lf 1071934784021905422) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 47832447049751) (lf 3277145) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622839) (lf 123155906297886) (lf 16711622839) (lf 16711622839)) (node (lf 117112149942421) (lf 8265105227498765598796) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175177961) (lf 127555160834070) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 1597575) (lf 2039929) (lf 1098986073030033476) (lf 1597575)) (node (lf 15637733513) (lf 12080930868) (lf 15637733513) (lf 15637733513)) (node (lf 1630403) (lf 117661971955796) (lf 1630403) (lf 1630403)) (node (lf 6375989279) (lf 135251742646390) (lf 6375989279) (lf 6375989279))) (node (node (lf 13490004101) (lf 3219847) (lf 9076897076931306881104) (lf 13490004101)) (node (lf 11142328850567594852390) (lf 109962102161480) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128106595147913) (lf 7895990184446622285868) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798663) (lf 8781541966586139164680) (lf 7986798663) (lf 7986798663))) (node (node (lf 44531361882121) (lf 3408183) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025317) (lf 9150395787665754980368) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192783) (lf 8265096207105371308084) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057627309) (lf 7674737325460087685134) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1302559) (lf 3195235) (lf 1302559) (lf 1302559)) (node (lf 417835) (lf 138550008840236) (lf 417835) (lf 417835)) (node (lf 65426780905495) (lf 1117024657037197390) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662515) (lf 1062958370958917654) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630683653) (lf 16712130745) (lf 1108015262517346412) (lf 4630683653)) (node (lf 1044936280432214152) (lf 14227767363) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 117111747289221) (lf 7822194193255813709854) (lf 117111747289221) (lf 117111747289221)) (node (lf 827459) (lf 1108015258624950299) (lf 827459) (lf 827459))) (node (node (lf 42334217674763) (lf 3227913) (lf 42334217674763) (lf 42334217674763)) (node (lf 7010555477762724118670) (lf 1117010368419266646) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1053954476615417994) (lf 8265060173910305767468) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 66528037642313) (lf 7231790286609372577804) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11879456909) (lf 3522881) (lf 11879456909) (lf 11879456909)) (node (lf 30239992635415) (lf 8855301925681393827856) (lf 30239992635415) (lf 30239992635415)) (node (lf 132505178579145) (lf 7896107289032050409536) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856700463) (lf 936845489449074708) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1843345) (lf 3375473) (lf 1843345) (lf 1843345)) (node (lf 8389140541) (lf 112162266251316) (lf 8389140541) (lf 8389140541)) (node (lf 6510256201) (lf 698136016694919176) (lf 6510256201) (lf 6510256201)) (node (lf 112434528969722038816768052) (lf 1044931881579905060) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 2617319431) (lf 16980549853) (lf 9076897063737167347768) (lf 2617319431)) (node (lf 59926403964941) (lf 774708756708950046) (lf 59926403964941) (lf 59926403964941)) (node (lf 127008023044231) (lf 7527136360068471586846) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990851) (lf 936823494652641288) (lf 1990851) (lf 1990851))) (node (node (lf 774698310208405636) (lf 3277079) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16174686381) (lf 116557896908816) (lf 16174686381) (lf 16174686381)) (node (lf 130306155323589) (lf 9150404811357684154414) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803273) (lf 7674728317161321299980) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1220629) (lf 3490125) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 9150539902853831098384) (lf 1515577) (lf 1515577)) (node (lf 5839167571) (lf 9298122889031309770816) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913489) (lf 1044925280483049494) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15369347237) (lf 3449251) (lf 15369347237) (lf 15369347237)) (node (lf 4228309023) (lf 136351656640566) (lf 4228309023) (lf 4228309023)) (node (lf 680011) (lf 747682759824424974) (lf 680011) (lf 680011)) (node (lf 9298276040563618513076) (lf 9076861023945032040484) (lf 9298276040563618513076) (lf 9298276040563618513076))))) (node (node (node (node (lf 155655) (lf 16712130743) (lf 891813893100847160) (lf 155655)) (node (lf 100617059360903) (lf 900827137522073616) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581247) (lf 116561923440716) (lf 1581247) (lf 1581247)) (node (lf 15101305045) (lf 96768164585510) (lf 15101305045) (lf 15101305045))) (node (node (lf 9740205138888510980100) (lf 1843393) (lf 8781695123058330501190) (lf 9740205138888510980100)) (node (lf 6936768500368374268044) (lf 954862087988478004) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7047028805) (lf 9150539910550412492830) (lf 7047028805) (lf 7047028805)) (node (lf 16443547845) (lf 7231952413996934955016) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938911371) (lf 3391789) (lf 96217938911371) (lf 96217938911371)) (node (lf 29140480991253) (lf 9297933711458680799248) (lf 29140480991253) (lf 29140480991253)) (node (lf 100948774286038799349235726) (lf 9150593962542034059310) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016824881924623630630988) (lf 792724803412082702) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10256777044238822162438) (lf 3391835) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16711622837) (lf 95669054717996) (lf 16711622837) (lf 16711622837)) (node (lf 134704470204565) (lf 9150666036628746534988) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175177905) (lf 135251742343190) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 1335443) (lf 8121147497) (lf 1062958375522631750) (lf 1335443)) (node (lf 12416491657) (lf 12886237248) (lf 12416491657) (lf 12416491657)) (node (lf 46734412161093) (lf 138552693194836) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827031) (lf 936856485035114564) (lf 1827031) (lf 1827031))) (node (node (lf 1646729) (lf 3293443) (lf 9076870070726705397868) (lf 1646729)) (node (lf 97318524510351) (lf 1117002669690388552) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035209) (lf 8264952087519248678956) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 8707800026287440527368) (lf 16577798375) (lf 16577798375))) (node (node (lf 79724190736521) (lf 3211577) (lf 79724190736521) (lf 79724190736521)) (node (lf 6936804533563976614036) (lf 7527091316375616405520) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 44535388905489) (lf 9298167918430513791028) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127393965) (lf 8781587005880947834894) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10551816850382935736334) (lf 3260777) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548459) (lf 109962840309806) (lf 1548459) (lf 1548459)) (node (lf 1108007568553951430) (lf 9150593983432754987092) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1108019665060905138) (lf 1044949469739221014) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 11074084997) (lf 136905641238713) (lf 7674728341350577111096) (lf 11074084997)) (node (lf 3154468875) (lf 14362894422) (lf 3154468875) (lf 3154468875)) (node (lf 7822338331541218279556) (lf 8264925058224903012382) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 7674476113383164837896) (lf 1892581) (lf 1892581))) (node (node (lf 42334217674757) (lf 3178765) (lf 42334217674757) (lf 42334217674757)) (node (lf 8781505959783715618958) (lf 1117015865977405536) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535388872717) (lf 9150539918246993887276) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282196226605860044872) (lf 792724803277864972) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 14026940553) (lf 3227973) (lf 14026940553) (lf 14026940553)) (node (lf 93696104730989123407855638) (lf 7896107262643771342864) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132505178579089) (lf 8265060184905422045248) (lf 132505178579089) (lf 132505178579089)) (node (lf 13503516619794991923246) (lf 7305793440084505690132) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 319523) (lf 3539313) (lf 319523) (lf 319523)) (node (lf 12953559221) (lf 123157382692916) (lf 12953559221) (lf 12953559221)) (node (lf 1549291054145634376) (lf 882790748243132424) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 139104664576181) (lf 1107982276363206692) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4764852231) (lf 1139544861982818492) (lf 8781541999571487998020) (lf 4764852231)) (node (lf 11068532865973856059428) (lf 89620801503262) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8486466154191170060422) (lf 9150449838557864919070) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315726437) (lf 7305649318299359805448) (lf 7315726437) (lf 7315726437))) (node (node (lf 918828891447050372) (lf 3440927) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16174817457) (lf 136349106503696) (lf 16174817457) (lf 16174817457)) (node (lf 130306960629957) (lf 8265042160611307880494) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150666052579048063176) (lf 9002947933666353479692) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10182981059645083369476) (lf 3440975) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524816023605) (lf 9298239956233342550032) (lf 66524816023605) (lf 66524816023605)) (node (lf 16309215443) (lf 963880277192065096) (lf 16309215443) (lf 16309215443)) (node (lf 1657386792662138960) (lf 882796790993436694) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 99517413499013) (lf 3391869) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581247) (lf 12885540928) (lf 1581247) (lf 1581247)) (node (lf 1810635) (lf 96766955577364) (lf 1810635) (lf 1810635)) (node (lf 9298276040562678857908) (lf 936845490657034278) (lf 9298276040562678857908) (lf 9298276040562678857908))))) (node (node (node (node (lf 1106053) (lf 16577880279) (lf 1071957878195994680) (lf 1106053)) (node (lf 12416508069) (lf 1080953530431176720) (lf 12416508069) (lf 12416508069)) (node (lf 12953526449) (lf 136353133035596) (lf 12953526449) (lf 12953526449)) (node (lf 16980353229) (lf 101166881923128) (lf 16980353229) (lf 16980353229))) (node (node (lf 9731907719) (lf 16980517089) (lf 9076897071433748742214) (lf 9731907719)) (node (lf 8707709974640019669132) (lf 864791194952532022) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436416009) (lf 9150593953745941037086) (lf 5436416009) (lf 5436416009)) (node (lf 1892455) (lf 7305793433487435923464) (lf 1892455) (lf 1892455))) (node (node (lf 783705509597364358) (lf 3359023) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64324987297813) (lf 7822203192758487072784) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 7822284277342989189172) (lf 1712209) (lf 1712209)) (node (lf 132507057873069) (lf 891809492772634638) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12416360585) (lf 3318163) (lf 12416360585) (lf 12416360585)) (node (lf 499763) (lf 109962706092076) (lf 499763) (lf 499763)) (node (lf 1098995421161226388) (lf 1117009263874179150) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132506789224625) (lf 1044936275599491094) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 872488965) (lf 66528306077753) (lf 1044949474571255888) (lf 872488965)) (node (lf 15637881009) (lf 13422362691) (lf 15637881009) (lf 15637881009)) (node (lf 97926681115941660810297348) (lf 138552827412566) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457348688) (lf 1044943975603830854) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 11476770955) (lf 3416479) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221903) (lf 1080976071694614604) (lf 131403519221903) (lf 131403519221903)) (node (lf 1044949476249747592) (lf 819749695416352812) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040911047) (lf 8707908112678497615880) (lf 16040911047) (lf 16040911047))) (node (node (lf 97316511015049) (lf 3391803) (lf 97316511015049) (lf 97316511015049)) (node (lf 9002857884217955877012) (lf 8264961079325340647440) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62128917192777) (lf 1008906378532208694) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368015970476) (lf 747678904554274836) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 86441664369572064459407374) (lf 3457387) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564827) (lf 117659421818926) (lf 1564827) (lf 1564827)) (node (lf 135254830145734) (lf 9298276023513268551766) (lf 135254830145734) (lf 135254830145734)) (node (lf 68727329415221) (lf 1108015258624950294) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 13221601413) (lf 1007723) (lf 8707755016679445807160) (lf 13221601413)) (node (lf 15772000427) (lf 15033983072) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 9150395795362336374814) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 8707502788712033533960) (lf 1876131) (lf 1876131))) (node (node (lf 9887797121270128132100) (lf 3244303) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 97318524526737) (lf 94567664025616) (lf 97318524526737) (lf 97318524526737)) (node (lf 100344827939109294114947140) (lf 9150593961442522431532) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835915977) (lf 891809492638416908) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1204243) (lf 3162439) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 8855355968876922372112) (lf 135801968418983) (lf 135801968418983)) (node (lf 132506252353681) (lf 963875879145553984) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192058031) (lf 8707908119275567382548) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1466531) (lf 3277173) (lf 1466531) (lf 1466531)) (node (lf 16980091061) (lf 105565330604086) (lf 16980091061) (lf 16980091061)) (node (lf 1549304248956256328) (lf 1062934733338279944) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 136905641205973) (lf 8707745998485074772004) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 9597689991) (lf 1958111) (lf 8707800059272789360708) (lf 9597689991)) (node (lf 130304007577771) (lf 918841537910636588) (lf 130304007577771) (lf 130304007577771)) (node (lf 4899528773) (lf 9298059819944828796958) (lf 4899528773) (lf 4899528773)) (node (lf 7315693637) (lf 7305658325498614562824) (lf 7315693637) (lf 7315693637))) (node (node (lf 25840603766799) (lf 3195173) (lf 25840603766799) (lf 25840603766799)) (node (lf 3691421747) (lf 7084261372214724771856) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 954858784151945262) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726091) (lf 747675606019391502) (lf 15906726091) (lf 15906726091))) (node (node (lf 12147925125) (lf 3178833) (lf 12147925125) (lf 12147925125)) (node (lf 106115288719541) (lf 98966650126366) (lf 106115288719541) (lf 106115288719541)) (node (lf 1744981) (lf 9150539933640156676168) (lf 1744981) (lf 1744981)) (node (lf 132507192107217) (lf 1062940778772611094) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1368103) (lf 3506557) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 131954281152576) (lf 12819226783) (lf 12819226783)) (node (lf 1826971) (lf 1062934734143586324) (lf 1826971) (lf 1826971)) (node (lf 66528440148023) (lf 7674674288259443916838) (lf 66528440148023) (lf 66528440148023))))) (node (node (node (node (lf 1597573) (lf 16577781943) (lf 936856486444400708) (lf 1597573)) (node (lf 11879637129) (lf 11544059948) (lf 11879637129) (lf 11879637129)) (node (lf 581699) (lf 15033172046) (lf 581699) (lf 581699)) (node (lf 6510338127) (lf 127555161251944) (lf 6510338127) (lf 6510338127))) (node (node (lf 13490004103) (lf 1135043461647171776) (lf 9076843033735778336848) (lf 13490004103)) (node (lf 61026049810471) (lf 1080971125167358006) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595147973) (lf 6715398563727063498796) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 9002893888271801679880) (lf 7047274535) (lf 7047274535))) (node (node (lf 1187857) (lf 3375413) (lf 1187857) (lf 1187857)) (node (lf 93091568025196665124454420) (lf 7527082309176361648144) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 44535523155985) (lf 8265042163909842763828) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057823949) (lf 1098975075632054286) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 253979) (lf 3490145) (lf 253979) (lf 253979)) (node (lf 516147) (lf 117659287601196) (lf 516147) (lf 516147)) (node (lf 7986667591) (lf 1117010363385823310) (lf 7986667591) (lf 7986667591)) (node (lf 7986913395) (lf 1062957271447273494) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1409392645) (lf 16712130805) (lf 1107999869354557520) (lf 1409392645)) (node (lf 1044936280432230564) (lf 13691805772) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 112713432342661) (lf 136355548954736) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843421) (lf 1062963871671484496) (lf 1843421) (lf 1843421))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015105872015) (lf 1117009266760155220) (lf 105015105872015) (lf 105015105872015)) (node (lf 7181295691) (lf 7896071249239915102252) (lf 7181295691) (lf 7181295691)) (node (lf 15503777959) (lf 9003074032256896827400) (lf 15503777959) (lf 15503777959))) (node (node (lf 114910844559503) (lf 3408193) (lf 114910844559503) (lf 114910844559503)) (node (lf 65425170178103) (lf 7527136352371890192400) (lf 65425170178103) (lf 65425170178103)) (node (lf 101553901283135817486237712) (lf 9150666024534118629430) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856929871) (lf 7674584206371291693076) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302673) (lf 3211631) (lf 1302673) (lf 1302673)) (node (lf 855787295240175770) (lf 138550143057966) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 8120885333) (lf 9298276037806919712880) (lf 8120885333) (lf 8120885333)) (node (lf 66528305913909) (lf 828759099465728036) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 7231862348606289805445) (lf 14020088513050675216444) (lf 9076734934150581715000) (lf 7231862348606289805445)) (node (lf 8633859947400709554314) (lf 16643981379) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217821732469624815622) (lf 8264961087021922041886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892515) (lf 7305577260705321746440) (lf 1892515) (lf 1892515))) (node (node (lf 95117487743109) (lf 3178773) (lf 95117487743109) (lf 95117487743109)) (node (lf 16174686383) (lf 105562780467216) (lf 16174686383) (lf 16174686383)) (node (lf 130305886871749) (lf 7822230230848925761582) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145189) (lf 1107982274752593932) (lf 16175145189) (lf 16175145189))) (node (node (lf 12013707411) (lf 3293511) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974287311026) (lf 1080943082922950672) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1080987069898653840) (lf 9150539929242110165056) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1080995317913796782) (lf 828752495148040214) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10773348923200854310916) (lf 3277175) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592311) (lf 116560447045686) (lf 4362592311) (lf 4362592311)) (node (lf 761883) (lf 96767426265100) (lf 761883) (lf 761883)) (node (lf 139104664461493) (lf 8707800041680603316260) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 13355835527) (lf 2072817) (lf 8707908145663846449220) (lf 13355835527)) (node (lf 97318390243469) (lf 819750800632234030) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874311) (lf 9298077834343338311710) (lf 57729796874311) (lf 57729796874311)) (node (lf 6778560549) (lf 882802293115224072) (lf 6778560549) (lf 6778560549))) (node (node (lf 43432789794827) (lf 3326245) (lf 43432789794827) (lf 43432789794827)) (node (lf 12148170899) (lf 9297870661063897497616) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 1135002771931119662) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1071986469458493610) (lf 891790796242731022) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 954862087049461892) (lf 3424599) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953526455) (lf 112160789856286) (lf 12953526455) (lf 12953526455)) (node (lf 7852433429) (lf 1008918473160114252) (lf 7852433429) (lf 7852433429)) (node (lf 132507192074417) (lf 101166881374230) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10847144907794593103878) (lf 9664225296) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1441187619047702584) (lf 13422411848) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 999920077649821850) (lf 114359611818006) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 13798705064518622167094) (lf 7674737338654227218470) (lf 13798705064518622167094) (lf 13798705064518622167094)))))) (node (node (node (node (node (lf 155653) (lf 136905775538359) (lf 8707908129171172032550) (lf 155653)) (node (lf 12282290311) (lf 864780748316999696) (lf 12282290311) (lf 12282290311)) (node (lf 175926223011896) (lf 136352864600136) (lf 175926223011896) (lf 175926223011896)) (node (lf 6241820749) (lf 96768030367780) (lf 6241820749) (lf 6241820749))) (node (node (lf 40133315338245) (lf 2040001) (lf 8781587036667273412678) (lf 40133315338245)) (node (lf 103915460010125) (lf 819754099167117364) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436416069) (lf 1116979577060179998) (lf 5436416069) (lf 5436416069)) (node (lf 16443613413) (lf 1071953477465128968) (lf 16443613413) (lf 16443613413))) (node (node (lf 96216999387275) (lf 3309863) (lf 96216999387275) (lf 96216999387275)) (node (lf 8929043885775664726162) (lf 774698305979777040) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61029271330887) (lf 8855401021365870575662) (lf 61029271330887) (lf 61029271330887)) (node (lf 68727060930605) (lf 1107963581577740302) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 47832446984199) (lf 3293529) (lf 47832446984199) (lf 47832446984199)) (node (lf 12953526453) (lf 131951999451166) (lf 12953526453) (lf 12953526453)) (node (lf 134705007206597) (lf 8855446073854818779212) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057856721) (lf 129754184122390) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1204363) (lf 66528440393833) (lf 1107993272284790852) (lf 1204363)) (node (lf 12416589989) (lf 12080144436) (lf 12416589989) (lf 12416589989)) (node (lf 1663171) (lf 123159530176596) (lf 1663171) (lf 1663171)) (node (lf 12913153249393488019486) (lf 936849887965347896) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 13490004101) (lf 3252619) (lf 9003074085033454960744) (lf 13490004101)) (node (lf 11142328842320922066958) (lf 954873083104755784) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107132035269) (lf 8264925065921484406828) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986798631) (lf 9002902895471056437256) (lf 7986798631) (lf 7986798631))) (node (node (lf 1225023080250851340) (lf 3424567) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702591025301) (lf 9297969740255699828752) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750412305) (lf 8265105214304626065460) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127590605) (lf 8560181040999756775438) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 34636696838159) (lf 3342691) (lf 34636696838159) (lf 34636696838159)) (node (lf 94905178124558540946620442) (lf 98967723868206) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 103367511432038389123694614) (lf 1135039055815114830) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577880275) (lf 1071965570347876374) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4630814725) (lf 136905775456441) (lf 1108016362028974190) (lf 4630814725)) (node (lf 1400875) (lf 14228676692) (lf 1400875) (lf 1400875)) (node (lf 125907840311429) (lf 8855211861385427648542) (lf 125907840311429) (lf 125907840311429)) (node (lf 827427) (lf 1108015261108060268) (lf 827427) (lf 827427))) (node (node (lf 24740152582149) (lf 3260681) (lf 24740152582149) (lf 24740152582149)) (node (lf 8781505959783715651750) (lf 1135024766928781398) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1679437) (lf 9150503889449974857772) (lf 1679437) (lf 1679437)) (node (lf 13282196226605860044900) (lf 96766418665484) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 14026940557) (lf 3547567) (lf 14026940557) (lf 14026940557)) (node (lf 65424633159703) (lf 9150449830861283524624) (lf 65424633159703) (lf 65424633159703)) (node (lf 114912724066449) (lf 8855337980866691924032) (lf 114912724066449) (lf 114912724066449)) (node (lf 61030076637231) (lf 1098975076034707476) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1843393) (lf 3408241) (lf 1843393) (lf 1843393)) (node (lf 4094074925) (lf 12080234548) (lf 4094074925) (lf 4094074925)) (node (lf 8120967253) (lf 96766150270984) (lf 8120967253) (lf 8120967253)) (node (lf 136905641320661) (lf 1062946280089419812) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 4764803079) (lf 16980549821) (lf 7674737355146901635140) (lf 4764803079)) (node (lf 33538124849165) (lf 783715955963707422) (lf 33538124849165) (lf 33538124849165)) (node (lf 1035945575462789314) (lf 864777995108745246) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990819) (lf 1062924286098063368) (lf 1990819) (lf 1990819))) (node (node (lf 918813498284261508) (lf 3326231) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 106114751766673) (lf 117657408552976) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724033677) (lf 864786791201767470) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712081641) (lf 8560172032700990390284) (lf 16712081641) (lf 16712081641))) (node (node (lf 46732801122323) (lf 3539277) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737953558581) (lf 9298113855443775946768) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430150867) (lf 9150593972437638709312) (lf 14430150867) (lf 14430150867)) (node (lf 62129722695761) (lf 1062939679260966934) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12148056197) (lf 3187075) (lf 12148056197) (lf 12148056197)) (node (lf 4228243487) (lf 138550679928886) (lf 4228243487) (lf 4228243487)) (node (lf 104576584825608356753915930) (lf 96767426281486) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9298276040563618382004) (lf 828759099599945766) (lf 9298276040563618382004) (lf 9298276040563618382004))))) (node (node (node (node (lf 286727) (lf 136905775440087) (lf 936849889374634040) (lf 286727)) (node (lf 127005875364007) (lf 918823943845543952) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953559225) (lf 117661435084876) (lf 12953559225) (lf 12953559225)) (node (lf 15101305037) (lf 1062940781927301158) (lf 15101305037) (lf 15101305037))) (node (node (lf 1188989884648439812) (lf 16980582641) (lf 9076843028238220197958) (lf 1188989884648439812)) (node (lf 8707709976289488486564) (lf 1008913530995081268) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 4899512329) (lf 9298113863140357341214) (lf 4899512329) (lf 4899512329)) (node (lf 16443547813) (lf 7305739390291907379208) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911367) (lf 3457325) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987412517) (lf 6641611572038928285712) (lf 64324987412517) (lf 64324987412517)) (node (lf 100949364581849158054887438) (lf 9150666020136072118318) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 110016382146554406048989228) (lf 7674593210272011567118) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10256777044239291965446) (lf 3473755) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1581241) (lf 98967589650476) (lf 1581241) (lf 1581241)) (node (lf 1098999269653364932) (lf 963886874261880910) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507057660081) (lf 882806686598234134) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1597587) (lf 66528440295481) (lf 1071965574777389126) (lf 1597587)) (node (lf 15637880997) (lf 12885450816) (lf 15637880997) (lf 15637880997)) (node (lf 42336097181701) (lf 123159664394326) (lf 42336097181701) (lf 42336097181701)) (node (lf 14967038111) (lf 1044942876092203076) (lf 14967038111) (lf 14967038111))) (node (node (lf 1138699) (lf 3318163) (lf 9076897092324469669996) (lf 1138699)) (node (lf 97318524477583) (lf 963882483530252364) (lf 97318524477583) (lf 97318524477583)) (node (lf 1044949476249747652) (lf 9297969755648862617644) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638257863) (lf 8781587002582412951560) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731956877) (lf 3277113) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424759972) (lf 819734302253563920) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192781) (lf 8265006136212335362102) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167116) (lf 9002947934765865107470) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10551960965571011592206) (lf 3309929) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548443) (lf 112161863598126) (lf 1548443) (lf 1548443)) (node (lf 122060220809414) (lf 9298167936022699835476) (lf 122060220809414) (lf 122060220809414)) (node (lf 2007157) (lf 1107999865461932054) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13221568645) (lf 16712016057) (lf 8707746009480191049784) (lf 13221568645)) (node (lf 7181033515) (lf 15033172003) (lf 7181033515) (lf 7181033515)) (node (lf 8412634141899923931268) (lf 9150368773764572102686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 8707493781512778776584) (lf 1925349) (lf 1925349))) (node (node (lf 9887652990688889487364) (lf 3195149) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959233624260750) (lf 1135030262339436640) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 9298113870836938735660) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282196226605860028488) (lf 7674593209172499939340) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 114910844559497) (lf 3260741) (lf 114910844559497) (lf 114910844559497)) (node (lf 93696104703966975552176150) (lf 8855337954478412857360) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 132506252353737) (lf 8855355995265201438784) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194347) (lf 7674728321559367811092) (lf 16175194347) (lf 16175194347))) (node (node (lf 1351843) (lf 3359091) (lf 1351843) (lf 1351843)) (node (lf 12953559213) (lf 131953475846196) (lf 12953559213) (lf 12953559213)) (node (lf 1549304248956272724) (lf 891797947497889800) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 134706483601589) (lf 7674674287159932289060) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 2617434119) (lf 2023663) (lf 9002902928456405270596) (lf 2617434119)) (node (lf 11068532865973856059404) (lf 1008913529518686238) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1035945575395639430) (lf 9298023791147809767454) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852597349) (lf 7674584199774221926408) (lf 7852597349) (lf 7852597349))) (node (node (lf 918828891648401540) (lf 3473695) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16174686353) (lf 138548129792016) (lf 16174686353) (lf 16174686353)) (node (lf 121509793800333) (lf 9150485876150976970798) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976939) (lf 9076861010750892507148) (lf 7449976939) (lf 7449976939))) (node (node (lf 12147925139) (lf 3457359) (lf 12147925139) (lf 12147925139)) (node (lf 1405189058262908980) (lf 9298275985030361579536) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 14430134419) (lf 1080973869248528456) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792527921232) (lf 891803990382395414) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 125906229502117) (lf 3416479) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 116561118134336) (lf 12819292335) (lf 12819292335)) (node (lf 1810587) (lf 96767426330644) (lf 1810587) (lf 1810587)) (node (lf 2023543) (lf 1062946280223637542) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1138821) (lf 16577880247) (lf 1098979475960266808) (lf 1138821)) (node (lf 11208532105) (lf 1116982327450206224) (lf 11208532105) (lf 11208532105)) (node (lf 1581241) (lf 138552156323916) (lf 1581241) (lf 1581241)) (node (lf 1135030266232471756) (lf 107763951951940) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 9731907719) (lf 16980517057) (lf 8707908152260916215888) (lf 9731907719)) (node (lf 8707709976289488437388) (lf 954870335600754742) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874249) (lf 9150666011339979096094) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 7674728314962298044424) (lf 7449944167) (lf 7449944167))) (node (node (lf 783713206245908618) (lf 3408175) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 93089501971846011145191444) (lf 9150368766067990708240) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 44535523156041) (lf 8265006135112823734324) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127639757) (lf 936845489046421518) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1515657) (lf 3375457) (lf 1515657) (lf 1515657)) (node (lf 499755) (lf 112161729380396) (lf 499755) (lf 499755)) (node (lf 9003002017000365523092) (lf 1135023662652096590) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16174948529) (lf 1107986671322202134) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 1409359877) (lf 8121131065) (lf 1062963873080770640) (lf 1409359877)) (node (lf 15637815433) (lf 13423370312) (lf 15637815433) (lf 15637815433)) (node (lf 97926681115943859833552900) (lf 131956428636256) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101321425) (lf 1062958374113345606) (lf 15101321425) (lf 15101321425))) (node (node (lf 13624254603) (lf 3449251) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 123158389325902) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044949476249731208) (lf 7822239236948668891180) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040911015) (lf 8781695088973470040072) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697059465) (lf 3506491) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857885867424645268) (lf 9150404794865009737744) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750363153) (lf 1116992771199713334) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298226494919463764140) (lf 96766955536404) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12819095695) (lf 3195245) (lf 12819095695) (lf 12819095695)) (node (lf 1466539) (lf 123156980039726) (lf 1466539) (lf 1466539)) (node (lf 1108007568553951430) (lf 9150666047623862812768) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727597867093) (lf 1108019656671526934) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 11074183301) (lf 2072701) (lf 8560226100085774745656) (lf 11074183301)) (node (lf 11745452171) (lf 16107462768) (lf 11745452171) (lf 11745452171)) (node (lf 47834058006599) (lf 9297969747952281223198) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925351) (lf 9002650693891923230728) (lf 1925351) (lf 1925351))) (node (node (lf 95117487743115) (lf 3457297) (lf 95117487743115) (lf 95117487743115)) (node (lf 132503030849709) (lf 95667175669776) (lf 132503030849709) (lf 132503030849709)) (node (lf 100344827939109294114947084) (lf 9298167914032467279916) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16712016103) (lf 936845488912203788) (lf 16712016103) (lf 16712016103))) (node (node (lf 1543675923) (lf 3211591) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322663) (lf 9150503874056812068880) (lf 135802505322663) (lf 135802505322663)) (node (lf 1080987069898653896) (lf 1080969471202017344) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175194287) (lf 9076861015148939018260) (lf 16175194287) (lf 16175194287))) (node (node (lf 1351717) (lf 3211639) (lf 1351717) (lf 1351717)) (node (lf 16980091053) (lf 109963377180726) (lf 16980091053) (lf 16980091053)) (node (lf 778333) (lf 698136016963354636) (lf 778333) (lf 778333)) (node (lf 136905641205941) (lf 7674737337554715590692) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 11208302727) (lf 1958079) (lf 8781587035567761784900) (lf 11208302727)) (node (lf 95119232770189) (lf 94568939372588) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259987013) (lf 7896125284738862252062) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 7674593206973476683784) (lf 7315693605) (lf 7315693605))) (node (node (lf 43432789811215) (lf 3227941) (lf 43432789811215) (lf 43432789811215)) (node (lf 3557187603) (lf 7379409277394614468624) (lf 3557187603) (lf 3557187603)) (node (lf 8707800064226900869260) (lf 963865983540903982) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726059) (lf 96766552883214) (lf 15906726059) (lf 15906726059))) (node (node (lf 14295408773) (lf 3244369) (lf 14295408773) (lf 14295408773)) (node (lf 12416639157) (lf 100066161770526) (lf 12416639157) (lf 12416639157)) (node (lf 5704933445) (lf 9150548940839411433544) (lf 5704933445) (lf 5704933445)) (node (lf 132507192107185) (lf 1071947978161569814) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 30239724199943) (lf 3539325) (lf 30239724199943) (lf 30239724199943)) (node (lf 1564847) (lf 136352327729216) (lf 1564847) (lf 1564847)) (node (lf 1728715) (lf 91269867290646) (lf 1728715) (lf 1728715)) (node (lf 65428660084791) (lf 7305793449980110340134) (lf 65428660084791) (lf 65428660084791))))) (node (node (node (node (lf 1138823) (lf 16577650871) (lf 1044942877501489220) (lf 1138823)) (node (lf 15637815463) (lf 11543273516) (lf 15637815463) (lf 15637815463)) (node (lf 614467) (lf 16107044942) (lf 614467) (lf 614467)) (node (lf 6510338079) (lf 129754184507500) (lf 6510338079) (lf 6510338079))) (node (node (lf 9731907717) (lf 3162371) (lf 9003074071839315427408) (lf 9731907717)) (node (lf 34637770711055) (lf 1135007172595253302) (lf 34637770711055) (lf 34637770711055)) (node (lf 110514274869385) (lf 7379481350381815316524) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986864231) (lf 7674737322161552801800) (lf 7986864231) (lf 7986864231))) (node (node (lf 9346855575561) (lf 3391797) (lf 9346855575561) (lf 9346855575561)) (node (lf 99517816152213) (lf 810727102998806544) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750412361) (lf 1008905279020580916) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057823917) (lf 1107982274886811662) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1302683) (lf 3514795) (lf 1302683) (lf 1302683)) (node (lf 516139) (lf 123156845821996) (lf 516139) (lf 516139)) (node (lf 5839052823) (lf 1135024762163740750) (lf 5839052823) (lf 5839052823)) (node (lf 111830139851395719213236274) (lf 1098986069003108374) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 2483134469) (lf 136905775554793) (lf 1062977067220303976) (lf 2483134469)) (node (lf 1044931881714614408) (lf 1335374) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 125908377215173) (lf 138554572243056) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843409) (lf 1062977065811017832) (lf 1843409) (lf 1843409))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 131404458746023) (lf 1117009268907638868) (lf 131404458746023) (lf 131404458746023)) (node (lf 15772262603) (lf 8265006130714777223212) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 9076861008551869251592) (lf 1908841) (lf 1908841))) (node (node (lf 9731940489) (lf 3440961) (lf 9731940489) (lf 9731940489)) (node (lf 31339772698647) (lf 864770298527350800) (lf 31339772698647) (lf 31339772698647)) (node (lf 101553901350691461298454544) (lf 9298276005921082507318) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856929839) (lf 792724803814735892) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1581215) (lf 3244399) (lf 1581215) (lf 1581215)) (node (lf 1548349) (lf 100067638165556) (lf 1548349) (lf 1548349)) (node (lf 6510272585) (lf 11812429947) (lf 6510272585) (lf 6510272585)) (node (lf 68727329300533) (lf 882802294994272292) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 1105927) (lf 14020088513050138345532) (lf 9003056044246666379320) (lf 1105927)) (node (lf 1417261) (lf 16644595832) (lf 1417261) (lf 1417261)) (node (lf 98531217821735768159698950) (lf 8855256897381701435422) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990891) (lf 7674512142180183867400) (lf 1990891) (lf 1990891))) (node (node (lf 112709673787525) (lf 3195157) (lf 112709673787525) (lf 112709673787525)) (node (lf 132503030849681) (lf 109960827043856) (lf 132503030849681) (lf 132503030849681)) (node (lf 112713566560397) (lf 7379517380278345973806) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835899593) (lf 7231952416195958210572) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14161191059) (lf 3342663) (lf 14161191059) (lf 14161191059)) (node (lf 1107986675685277862) (lf 1116971880478785552) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1080987069898621072) (lf 9298113881832055013440) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1974385) (lf 882795691481792534) (lf 1974385) (lf 1974385))) (node (node (lf 10773348927598900822020) (lf 3342711) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592303) (lf 117659958689846) (lf 4362592303) (lf 4362592303)) (node (lf 778315) (lf 936833944040112140) (lf 778315) (lf 778315)) (node (lf 139104664330421) (lf 8781587017975575740452) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 13356032135) (lf 2072801) (lf 9003074065242245660740) (lf 13356032135)) (node (lf 130304007577765) (lf 864786796906020910) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120453641) (lf 954849988058923038) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906709733) (lf 891809492369981448) (lf 15906709733) (lf 15906709733))) (node (node (lf 43432789794823) (lf 3162407) (lf 43432789794823) (lf 43432789794823)) (node (lf 16308936883) (lf 6420241635954756255760) (lf 16308936883) (lf 16308936883)) (node (lf 61028331806791) (lf 7896161322331974303790) (lf 61028331806791) (lf 61028331806791)) (node (lf 1941613) (lf 936826793187524622) (lf 1941613) (lf 1941613))) (node (node (lf 30238650327059) (lf 3490135) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953526455) (lf 10603839518) (lf 12953526455) (lf 12953526455)) (node (lf 64327135043605) (lf 1080976068271784012) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194321) (lf 107763951239190) (lf 16175194321) (lf 16175194321))) (node (node (lf 10847144912192639614982) (lf 13087408144) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1441187619047702584) (lf 116561655005256) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810525) (lf 129752774836246) (lf 1810525) (lf 1810525)) (node (lf 113038991888536552793096246) (lf 8560226090190170095654) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))))) (node (node (node (node (node (lf 548869) (lf 16712130791) (lf 9076861025044543668262) (lf 548869)) (node (lf 15503646887) (lf 900799095143424016) (lf 15503646887) (lf 15503646887)) (node (lf 12953575609) (lf 138551887888456) (lf 12953575609) (lf 12953575609)) (node (lf 8389369941) (lf 936838892849070116) (lf 8389369941) (lf 8389369941))) (node (node (lf 1188959098322862084) (lf 1974497) (lf 9002947965552190685254) (lf 1188959098322862084)) (node (lf 130304812884133) (lf 864790095440904244) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874309) (lf 1134993975838097438) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 1098975075229401096) (lf 15906676933) (lf 15906676933))) (node (node (lf 96216999387271) (lf 3326247) (lf 96216999387271) (lf 96216999387271)) (node (lf 1482805) (lf 8855211853688846254096) (lf 1482805) (lf 1482805)) (node (lf 61028197523471) (lf 9298122879135705120814) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722466349) (lf 792723703900438542) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10256632915856606773254) (lf 3342681) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1515701) (lf 136350046027806) (lf 1515701) (lf 1515701)) (node (lf 121510330671253) (lf 9150593979034708475980) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507057856689) (lf 130853695766550) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1335435) (lf 8121147509) (lf 936857585956028486) (lf 1335435)) (node (lf 11879620745) (lf 12215148598) (lf 11879620745) (lf 11879620745)) (node (lf 1728707) (lf 131955623329876) (lf 1728707) (lf 1728707)) (node (lf 15101321431) (lf 1062950677531951160) (lf 15101321431) (lf 15101321431))) (node (node (lf 1187977) (lf 3260675) (lf 9076861061328427384936) (lf 1187977)) (node (lf 11142328850567594852366) (lf 963880284506996808) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912455598217) (lf 7084360466799689891884) (lf 114912455598217) (lf 114912455598217)) (node (lf 6912794663) (lf 9076689871766028861448) (lf 6912794663) (lf 6912794663))) (node (node (lf 1225023080250851336) (lf 3506487) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 103915996881045) (lf 7084369458605781860368) (lf 103915996881045) (lf 103915996881045)) (node (lf 62127843434513) (lf 8855446060660679245876) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104127590573) (lf 8560226076996030562318) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 52228882882575) (lf 3178857) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564861) (lf 100067235512366) (lf 1564861) (lf 1564861)) (node (lf 135804116164807) (lf 1135043453861691470) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880243) (lf 1098987168514752534) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 9463472261) (lf 16712114409) (lf 1108019660563857524) (lf 9463472261)) (node (lf 3154485291) (lf 14362632278) (lf 3154485291) (lf 3154485291)) (node (lf 125908377182341) (lf 9150359766565317345310) (lf 125908377182341) (lf 125908377182341)) (node (lf 843843) (lf 1108015258960576620) (lf 843843) (lf 843843))) (node (node (lf 42332338626565) (lf 3293449) (lf 42332338626565) (lf 42332338626565)) (node (lf 8781442908838841073806) (lf 1080987066810892384) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 42336231399437) (lf 9298077842039919706156) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282160193960349040712) (lf 792723703766220812) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 114910844559501) (lf 3178821) (lf 114910844559501) (lf 114910844559501)) (node (lf 93694038668630720082395158) (lf 900799095546380304) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132506252353741) (lf 9150485886046581620800) (lf 132506252353741) (lf 132506252353741)) (node (lf 13503521126143666995246) (lf 1107982275289464852) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 123158188507280) (lf 3457393) (lf 123158188507280) (lf 123158188507280)) (node (lf 8389107765) (lf 116560312827956) (lf 8389107765) (lf 8389107765)) (node (lf 8120868937) (lf 96767426232328) (lf 8120868937) (lf 8120868937)) (node (lf 136905641320629) (lf 1071953479344177188) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 1543626759) (lf 16980484285) (lf 8560181070686570725444) (lf 1543626759)) (node (lf 59926403915789) (lf 810737553727979550) (lf 59926403915789) (lf 59926403915789)) (node (lf 963880284776317062) (lf 7896071241543333707806) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8929278100447367282850) (lf 792723703497785352) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7527046280383705464964) (lf 3359007) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132503030833297) (lf 123154966773776) (lf 132503030833297) (lf 132503030833297)) (node (lf 130306960662733) (lf 7527172397661583638574) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175145161) (lf 7674737324360576057356) (lf 16175145161) (lf 16175145161))) (node (node (lf 46732801122309) (lf 3359055) (lf 46732801122309) (lf 46732801122309)) (node (lf 66524279136309) (lf 9150593946049359642640) (lf 66524279136309) (lf 66524279136309)) (node (lf 16309199059) (lf 9298276011418640646208) (lf 16309199059) (lf 16309199059)) (node (lf 1657386792662171752) (lf 96768163627030) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 15369412773) (lf 3219847) (lf 15369412773) (lf 15369412773)) (node (lf 12953575607) (lf 109964048269376) (lf 12953575607) (lf 12953575607)) (node (lf 1827037) (lf 936833944174329870) (lf 1827037) (lf 1827037)) (node (lf 9150688575524852891828) (lf 882802295128490022) (lf 9150688575524852891828) (lf 9150688575524852891828))))) (node (node (node (node (lf 548871) (lf 136905775440055) (lf 1044936280431722552) (lf 548871)) (node (lf 8486322024707295297670) (lf 89619861979152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581245) (lf 123158993305676) (lf 1581245) (lf 1581245)) (node (lf 14832804045) (lf 101166881374235) (lf 14832804045) (lf 14832804045))) (node (node (lf 1188989885118226438) (lf 16980582625) (lf 9003074066341757288518) (lf 1188989885118226438)) (node (lf 8707655931444491223180) (lf 1080971125033140276) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259970569) (lf 9298122870339612098590) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 7674674271766769500168) (lf 15369543845) (lf 15369543845))) (node (node (lf 6420178585566483398790) (lf 3506477) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339638464533) (lf 6715398548333900709904) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644900102929465358) (lf 9298276001523035996206) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824868412175078228012) (lf 828759097989333006) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1220745) (lf 3490139) (lf 1220745) (lf 1220745)) (node (lf 2039993) (lf 100067101294636) (lf 2039993) (lf 2039993)) (node (lf 990909030104334484) (lf 1008922871206674510) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16175145169) (lf 891813885987192854) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 7158066364012550996100) (lf 8121147449) (lf 1098987172541661254) (lf 7158066364012550996100)) (node (lf 15637717129) (lf 13087801408) (lf 15637717129) (lf 15637717129)) (node (lf 97926090784102505085681668) (lf 131955757547606) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1826975) (lf 1062957274601717828) (lf 1826975) (lf 1826975))) (node (node (lf 1006739467) (lf 3326211) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221927) (lf 1008918477656555596) (lf 131403519221927) (lf 131403519221927)) (node (lf 936859236700815496) (lf 7084369473998944649260) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15638257831) (lf 9002947931467330224136) (lf 15638257831) (lf 15638257831))) (node (node (lf 97316511015053) (lf 3309881) (lf 97316511015053) (lf 97316511015053)) (node (lf 9002857885867424759956) (lf 7822239221555506102288) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750395921) (lf 9150449851752004452406) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007368016167084) (lf 8781695092272004923406) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10551960982613777399830) (lf 3342697) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564851) (lf 11677581358) (lf 1564851) (lf 1564851)) (node (lf 135254830145746) (lf 9150666041026793046100) (lf 135254830145746) (lf 135254830145746)) (node (lf 68727597867123) (lf 1062977062656868374) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 10000375941) (lf 1121531563521933496) (lf 9002893914660080746552) (lf 10000375941)) (node (lf 11745468587) (lf 15033720928) (lf 11745468587) (lf 11745468587)) (node (lf 8412670170696942895236) (lf 9297942726354516951070) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 792711608869699592) (lf 1990885) (lf 1990885))) (node (node (lf 9887797105876965343236) (lf 3244301) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702701) (lf 1135030264486920288) (lf 11879702701) (lf 11879702701)) (node (lf 51132458639373) (lf 9298122878036193493036) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789404873) (lf 828759097855115276) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14027202705) (lf 3293509) (lf 14027202705) (lf 14027202705)) (node (lf 135802102669491) (lf 9150485859658302554128) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085524113) (lf 9298077853035035983936) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192090799) (lf 7674737328758622568468) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1368227) (lf 3391859) (lf 1368227) (lf 1368227)) (node (lf 16980123837) (lf 136351522422836) (lf 16980123837) (lf 16980123837)) (node (lf 1549304248285167688) (lf 936833943771676680) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 139104933028053) (lf 7305793448880598712356) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 4764917767) (lf 2023647) (lf 9076689904751377694788) (lf 4764917767)) (node (lf 97318390292645) (lf 810742501865848876) (lf 97318390292645) (lf 97318390292645)) (node (lf 1646665) (lf 900806792127774750) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 8707601867903835865096) (lf 7047258181) (lf 7047258181))) (node (node (lf 1171471) (lf 3490079) (lf 1171471) (lf 1171471)) (node (lf 8855301943827497320592) (lf 6641539514444890226704) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 130305886822541) (lf 7896125293534955274286) (lf 130305886822541) (lf 130305886822541)) (node (lf 109412288176133265261412394) (lf 792714907807285262) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 14295408787) (lf 3490127) (lf 14295408787) (lf 14295408787)) (node (lf 1405189058732695606) (lf 94568603549726) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 16309182611) (lf 1117002666804363336) (lf 16309182611) (lf 16309182611)) (node (lf 132507192107241) (lf 936839987327189014) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 125905692565637) (lf 3441021) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819292319) (lf 117660629778496) (lf 12819292319) (lf 12819292319)) (node (lf 1827027) (lf 96766956363796) (lf 1827027) (lf 1827027)) (node (lf 66528440377399) (lf 1098975077242667046) (lf 66528440377399) (lf 66528440377399))))) (node (node (node (node (lf 1204357) (lf 135805995245751) (lf 1107986675215024184) (lf 1204357)) (node (lf 15637733541) (lf 10940039198) (lf 15637733541) (lf 15637733541)) (node (lf 1581233) (lf 14227767374) (lf 1581233) (lf 1581233)) (node (lf 1826911) (lf 108863463579718) (lf 1826911) (lf 1826911))) (node (node (lf 1122439) (lf 16712081633) (lf 8781695128555888640080) (lf 1122439)) (node (lf 1433647) (lf 1008906383028650038) (lf 1433647) (lf 1433647)) (node (lf 7047028745) (lf 9298239963929923944478) (lf 7047028745) (lf 7047028745)) (node (lf 7986815079) (lf 8560172030501967134728) (lf 7986815079) (lf 7986815079))) (node (node (lf 783713206245908614) (lf 3506479) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93091568025198314593337380) (lf 6715425569931664982032) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750412365) (lf 9150449850652492824628) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127639725) (lf 1044931880103510030) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12349243528) (lf 3408225) (lf 12349243528) (lf 12349243528)) (node (lf 499739) (lf 11543363628) (lf 499739) (lf 499739)) (node (lf 1098999269653250196) (lf 1008923970718318670) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8892402629997261095088) (lf 891820483057057814) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 2483101701) (lf 8121032761) (lf 1071971072335528016) (lf 2483101701)) (node (lf 15637880969) (lf 13691543628) (lf 15637880969) (lf 15637880969)) (node (lf 117111747322053) (lf 136354475212896) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843423) (lf 1071965573368102982) (lf 1843423) (lf 1843423))) (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971431) (lf 963886881576763476) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663051) (lf 864785691690139692) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 9003056017858387312648) (lf 16577781959) (lf 16577781959))) (node (node (lf 11879456911) (lf 3350935) (lf 11879456911) (lf 11879456911)) (node (lf 1499191) (lf 9297978747454954586128) (lf 1499191) (lf 1499191)) (node (lf 62127843385361) (lf 9150593966940080570422) (lf 62127843385361) (lf 62127843385361)) (node (lf 9298240007367613317292) (lf 1044916484389912596) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14966579343) (lf 3244397) (lf 14966579343) (lf 14966579343)) (node (lf 1466523) (lf 131953073193006) (lf 1466523) (lf 1466523)) (node (lf 6510272597) (lf 9298240000213807661152) (lf 6510272597) (lf 6510272597)) (node (lf 68727597867061) (lf 792724804888477732) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 13221666949) (lf 14020088513050675347548) (lf 8707800052675719594040) (lf 13221666949)) (node (lf 15772016811) (lf 16107044931) (lf 15772016811) (lf 15772016811)) (node (lf 98530627489893313900199942) (lf 819741998834958366) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990887) (lf 792714907404632072) (lf 1990887) (lf 1990887))) (node (node (lf 112709673787531) (lf 3490065) (lf 112709673787531) (lf 112709673787531)) (node (lf 12953460911) (lf 98965710602256) (lf 12953460911) (lf 12953460911)) (node (lf 114912724082885) (lf 9150666019036560490540) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257865) (lf 1062946278478807052) (lf 15638257865) (lf 15638257865))) (node (node (lf 3422740499) (lf 3227975) (lf 3422740499) (lf 3422740499)) (node (lf 855785096552530086) (lf 9298077826646756917264) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1008921229187940496) (lf 1116998268757852224) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16040943791) (lf 747687700647411734) (lf 16040943791) (lf 16040943791))) (node (node (lf 10773132750418740527108) (lf 3228023) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1135012671898681516) (lf 112162400469046) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 761931) (lf 85221546573836) (lf 761931) (lf 761931)) (node (lf 136905641074869) (lf 8707755005684329529380) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 13355786375) (lf 135255903944894) (lf 9002947964452679057476) (lf 13355786375)) (node (lf 130303739125925) (lf 1008900885470511148) (lf 130303739125925) (lf 130303739125925)) (node (lf 40136939708425) (lf 8265060166213724373022) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 8707610875103090622472) (lf 7852564549) (lf 7852564549))) (node (node (lf 43433863553039) (lf 3260709) (lf 43433863553039) (lf 43433863553039)) (node (lf 7717969971) (lf 711647911196475408) (lf 7717969971) (lf 7717969971)) (node (lf 8707854109071898132620) (lf 1008901980485697582) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943819) (lf 828740400520019982) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295670933) (lf 3424597) (lf 14295670933) (lf 14295670933)) (node (lf 12416639157) (lf 105563719991326) (lf 12416639157) (lf 12416639157)) (node (lf 7852433477) (lf 9298122893429356281928) (lf 7852433477) (lf 7852433477)) (node (lf 16175194345) (lf 1098969576328445974) (lf 16175194345) (lf 16175194345))) (node (node (lf 10846928735012479320070) (lf 3383707) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1564831) (lf 138551351017536) (lf 1564831) (lf 1564831)) (node (lf 1728667) (lf 11812429846) (lf 1728667) (lf 1728667)) (node (lf 65427854778423) (lf 7674728331454972461094) (lf 65427854778423) (lf 65427854778423))))) (node (node (node (node (lf 1204359) (lf 135805189939383) (lf 1062957276011003972) (lf 1204359)) (node (lf 12416508041) (lf 11678277678) (lf 12416508041) (lf 12416508041)) (node (lf 680003) (lf 16643981390) (lf 680003) (lf 680003)) (node (lf 6376054863) (lf 130853696135278) (lf 6376054863) (lf 6376054863))) (node (node (lf 9731907717) (lf 3187075) (lf 9076861048134287851600) (lf 9731907717)) (node (lf 61026049777679) (lf 954870336271843392) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035271) (lf 7527055302971760164908) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927751) (lf 8560181037701221892104) (lf 7449927751) (lf 7449927751))) (node (node (lf 44531361898509) (lf 3424565) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322573477) (lf 7822230214356251344912) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843434569) (lf 1080962874132250676) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091597) (lf 7674674275065304383502) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1269907) (lf 3539297) (lf 1269907) (lf 1269907)) (node (lf 516123) (lf 131952938975276) (lf 516123) (lf 516123)) (node (lf 7986667543) (lf 1080987063388209230) (lf 7986667543) (lf 7986667543)) (node (lf 16577896691) (lf 936857579513495574) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4630618117) (lf 136905775554745) (lf 1071984266475061352) (lf 4630618117)) (node (lf 1044936279761125512) (lf 639043) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 117111478853765) (lf 138555109113976) (lf 117111478853765) (lf 117111478853765)) (node (lf 843877) (lf 1071986464089030764) (lf 843877) (lf 843877))) (node (node (lf 24740152582155) (lf 3178761) (lf 24740152582155) (lf 24740152582155)) (node (lf 131403384938639) (lf 1008923977362178134) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980235) (lf 9298059827641410191404) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642343) (lf 792711609138135052) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 97316510998665) (lf 3473729) (lf 97316510998665) (lf 97316510998665)) (node (lf 65424767508519) (lf 7822284257551779889168) (lf 65424767508519) (lf 65424767508519)) (node (lf 101553901350691461164236816) (lf 900825483825446976) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856897103) (lf 882802293920530452) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1843359) (lf 3285391) (lf 1843359) (lf 1843359)) (node (lf 4362575925) (lf 105565196386356) (lf 4362575925) (lf 4362575925)) (node (lf 8120967255) (lf 129752774959212) (lf 8120967255) (lf 8120967255)) (node (lf 68727329169461) (lf 891809494249029668) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1006706695) (lf 114852565098911132447113276) (lf 9076843020541638803512) (lf 1006706695)) (node (lf 24741897609229) (lf 16912769148) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023060679) (lf 9150404802561591132190) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925315) (lf 8707529810309797806088) (lf 1925315) (lf 1925315))) (node (node (lf 112711552868493) (lf 3277077) (lf 112711552868493) (lf 112711552868493)) (node (lf 12953460909) (lf 112159850332176) (lf 12953460909) (lf 12953460909)) (node (lf 130305886871693) (lf 7896026214343152943150) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712016101) (lf 7674674273965792755724) (lf 16712016101) (lf 16712016101))) (node (node (lf 14161436819) (lf 3391821) (lf 14161436819) (lf 14161436819)) (node (lf 1107989974287311014) (lf 1134986279256702992) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8855446076609772716176) (lf 8855401031261475225664) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856946281) (lf 891802890870751254) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12148121765) (lf 3375481) (lf 12148121765) (lf 12148121765)) (node (lf 4362592287) (lf 123157516910646) (lf 4362592287) (lf 4362592287)) (node (lf 1007711) (lf 1062934733606715404) (lf 1007711) (lf 1007711)) (node (lf 134705544077493) (lf 9002947946860493013028) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 891803995215036551) (lf 2072769) (lf 9076861041537218084932) (lf 891803995215036551)) (node (lf 103915728511117) (lf 918829992434565166) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047028807) (lf 963857187447881758) (lf 7047028807) (lf 7047028807)) (node (lf 16443580645) (lf 936845488643768328) (lf 16443580645) (lf 16443580645))) (node (node (lf 43433863667727) (lf 3211559) (lf 43433863667727) (lf 43433863667727)) (node (lf 12282388627) (lf 6641602564839673528336) (lf 12282388627) (lf 12282388627)) (node (lf 44535523106831) (lf 8265096203806836424750) (lf 44535523106831) (lf 44535523106831)) (node (lf 68726792478797) (lf 1044913185855029262) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 47832446984211) (lf 3178841) (lf 47832446984211) (lf 47832446984211)) (node (lf 1515703) (lf 116558836432926) (lf 1515703) (lf 1515703)) (node (lf 102762974726246480931749908) (lf 1117004865827618892) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175194289) (lf 108863462883350) (lf 16175194289) (lf 16175194289))) (node (node (lf 12282355879) (lf 734173610343907344) (lf 12282355879) (lf 12282355879)) (node (lf 1441187619047702584) (lf 117661166649416) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321749) (lf 130852286480406) (lf 6510321749) (lf 6510321749)) (node (lf 13798700558169410289718) (lf 8707800042780114944038) (lf 13798700558169410289718) (lf 13798700558169410289718)))))))
set_option maxRecDepth 524288 in
private def p40543 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fb441587f30eda270c45e89670a221fd639c87f1a28621da387c06100c6019402f800f000219cc21889491146260419d834d1242249449388bd116a22e44ef896b12fa14442d2875f0b9615dc41c433b8fde1fc485c431b8ff212ec26385e30bba175c1f083a10722048c041912b0fea15dc19d831b0e1e22f44f4885b063626f2387c06100ca017c007800112ce25e428885a50ba225fc4c0889f114626e44a487470c7e10c21b8c39d0722003c00480010fed0c6e3fa833b0106131c3fc84bb0bc617742eb83db0246003c004800106e20c6c33987050862252c45288cf01a50c6e041912b0aee15e41d0839b07220184032805f10be25ec4f489ef0a2222f445a873f12f2273448f85a50f3a0c6a1b8c08302460e441cd83a107b617742f184c709761fe43fa833b06e21c3c4d04371a25615dc2bc806100ca017c4e189c5117a22cc4b38979139a247428885a50f3a1cfc18dc5d12172261433d88ad063624bc1b8470f8106131c89585770af2178c2ee806100ca003c0008673086225244a588a3114a24ac4c089b706e2174438785a504ce444a3fbc8cd1292034c218867b04d51fd626387f90976178c2ee85d707c20e841ce839b0722048c032805f001200043fa863f0ce619dc33d87f713ae217c4f489f1117a22dc4b3890d0a2209ac3a380d31372279446549d78fee26f61ed89bc8f171e243c5878320651fde1cd85dd0bc6131c25d87f90fea19cc3378083096e10a409180bd00c2018c032805f0eda270c45e87f713ad44ae00780010ba644a42174c6993ce25223fac08300c2018c032800f000210c44a488a313021fd42e849d787c60f641cd892112ce0d3428887ed0e7244ac43b86290c5e31da3fbc6fd227a0f8c1ed83d907360184031806500be24844b3834d0a221fb439c88770c5218bc649888518d11fd64eb87f70fea42e289ec8bd138626863b4876d0e7e44923fcc001098e020c00787f90b8a10bc4a588a5136e233c4d084bb0bba175c1d0839d0722048c00480d3227a20d41b38c750c66265c459890b13d609ac42d86730e1544f602f80650246268489e87f8a25f26dc4ec894a8ff3268426385e30bba175c1ed83a10722048c041806100ca1fe419d8633132a265c45e88b312f227ac2d2912f0aee216c4de51138636444c4bc47f9934212ec26385dd0bae048c041913b0ff1450e315862f170144f600084c70106003c2e2842f128e227c4dc91430bba175c1cd806100c644f28a1c4bb0bba175c1f087f10c661d1c4cc8511228322dc4b6513f93da242a89ec34d124244ee45e89950c6544e6863899692f70e841c8808300c201944b3896b117a22d44f4897b10be16942bb912e93af0d3489c85a48ff30f841cd806100c6019402f892112ce0d343fc8510937b26f45f9887b1102359a4dec88910fe22146dd47f9801e000434e8747137226f444f88a5128e275c218842f0c8216dc3fc49a18bae268445e8995216944e64be899d124d44de3928666a243253445488df02d126862eb89a1116e266485a4c75801e0034000867b086207744e3c94f132623e24d0c083098e048c2eb85dd0bc612ec890805f00ca259c288873f224a27344bc83a1073601844e389a10676169489785770f3a31d485c51358c2613e2899c2d7079a440a898c6e9096944be0078001085e44b62e791299292279c4c050b9801e003400084310c9242e44a349a1938e020c26381230bae17742f184bb2242017c03289670a221cfc892892107360184031834d134231d6339876c93431fb404184c70246175c2ee85e30976448439f91250e7212dc21483e307b202f4007800d000210c44a3889f134219243fa91290dfa44ac43b862b0c5e31d2895c4f90bce21da894c9c702461db2893c24f21e9449600780010cde10c436491239292279c4d4512187420e6c030806300ca017c007800d00021714319842f132a26644a388bd116e227c4908967139a271c4d085110e7e447c3b686730c921fbc3ce88350699447e41b882b069944760ce81a10221446e3db83c710b5446607a90bca22f1bc43975115923e278c4f7511393ee246a888c24f0589443e35586eaa21b093c39481e30519442e14583bb03aa0bc418b510982f2110c2cb5107916e271a882c1d103a60eea881c24f0521440625f85faa1ff0f54395886aa1b70f6c86d50fd916e235409250fba1c20ff287cc941024a235e45c88d6a1ef0f4412782cf03be43d4274828ca1eb077c1e8828aa1e724ec878c9ed1239282e21284270bf528265058a09005d43be07081eb05254326864876ca1db2b745fd90e716f143ae17c90e4a1d30f0c60350e781ea188c86150e5849e0f441dd50e390a20dac3db83fd10b24386863893aa17b21441e487050ed2270c4e288bd1166259c4f5885d0baa42f286fcb4701fe2bd286ec86d202d436e179834aa1b31a2c22750d791e243564f288fc822b045400e8116a1a724e41fe494387fa22ee45d8942923322ec48c50d1913e268432450cf854e270c489c9f7122543362b28590a1971da442e90c9938a431e4f689eaa18b01cc08850c383360f7c20081b1218324e485fc9f711cd23be4ce88eea17b175c28750bb87a20a3285cc9e5134142de30d861d190942d629184058c3618ca201c4050722100a859c19b0c3a0f7c0d750b18e861daa857c4bd09e1) (ReplayFast.packedGroup 6 0x444e33790ed8d92448c21950b98b9e40264c08f1393ce23740b44f0d80c23e026a6c63d02360b6c2ad4d4b8c7a071a517c9bf130527ae3d1830491cf18f4473497981720442004c00902460184031805f12f222b44e78f8093bf108c23349cf9dfa0ab47b748ad837e046c030806300ca0174456855d05b625b2456c1bf098a10a4041806100c6019402f808100ba003c0008543115a273c7798f6d0566127c7ba8f710cde0cec34a8431104620c44a48f771146226c4d488610d8e1d7c7b949cf87e6067415681b90c5a080c10e885f096122b60df808300c2018c032805f001e00340008f7f1ece3bd424f82bf1f063e1c337833b0862208c41b8831129e3dec7c488ad0426226c47c8f5910c2076c1338f8492f3002421481230106046c05e806100be01744bc88cf0c1a273c27984bf02223bf24e7c54117ce0f0487649bd884611a24d0c861113525e621481230106046c05e806300be020402e88e712f226841b88541096a12fc088821d1e1926861678b9292f3018431e8f8092db3dfc211897892cf1acc35d82c491cf0024467c11b038d22f62118966916f078401748b39166239a18dd14111d90026091811b0012131418d48a5a276239a18dc06105ae0714444855b1f01002602f806102460c6c0de82d7116e020c05e800f0012000406988cf114a252c218866f0ce626845c98bf916f20f340cd81ab2206239c39188bd1806270c3b6485790a2215a45bc1bd0636048c04180c900c2019402f81c513422de4600819b0356187447388ed117a22dc4ca896d137a2fea4d0c2d7134126f628585d70c652686030805f1dea01847c0838d00c2018c032808113420afc7bf8f7b1f0e127c7c1883706752686120849f1fd11c3e127819d02163e047bf8f670ab600bc35d83bb0e260c0c33345a590561a5c892431b8246020c030806300ca017c040805d06361c3c1f183e107b60f642d28b768bc70ab477c45a58b4a178c5d4498b841e1ad435c88768bc7178c7be898b084225e67bf8f6712cf1aec23445e3859e2e422d2cbe713162ea44a680c9134210845f88be717d210e421b82db17da17fc5158bf10c5e06745f5861b0c66265445e896712f2142c28884b70bc61ce443b87ed0b4a2fbc40c8813101206e4333889b05561c5437d49a18c5e06740dc82ad1ed51fc60e7820e8e1f0f8c1f0870f0fe206f41f180bd05ae2dbc5bc824f071a43d45b98885170e0d9c806900b093240224c5cf7d1f0212647bf47f181920f8c1f081bd0e1e0f8c5bc8b7b05ae0e347be87f11e2a126478947f18fe23e024bec62b10ed1fc62a184e3094a12645c28241205240ac15f875f20590c6e1f183db0fe20c6c4a6c1bf16ed237e12788de86370f6c3f8831b17d5237e16782c89173259c459c9f713290c6e3f8831b07c60f841ed81230106019402f88b3099e0f6c5f8861b117122ce5bb8ba912fa0184032805f00ba003c005800117e228bc51588b317da10bc4a688a911be05a477a810b0ff23cd24bec62f033a0f64030806300ca017c02e800f001600045f88a2f145622cc5f6842f129a22a446f81690372042c1568f330ff305bc0ba802e8fe307143fc87f092f719743f1496b849e0b223fcc05f00ca048c18d87f891670e841cf861b0bfe142c4b488b3131615d42f249278c1e163a45cc50b2276259a445c6b710bf108c23647f987c61fe40de861b0a16259c45e899507c6217c43f8b8890bf180c31947f9837a2e0a3fbd1390c651fd621186bb08d90c6e18d83db17d60c6c3f8c3e3037a2df23c5c1cf0d76083a387c1bd16e112ee4a489e712550dc6306854109e50d362b2859486771a54892431b8106048c2eb85dd0bc6131c25d87f906360cec38783db069a0dc444588871a990dc66c288891a950d3602f806500c6018405e8083024610a425b85d70bba178c26387f906360cec25d870f07c225ec3c589e913e222f445b8967069a2434288836718ea0dc437e84f51802150c61a4371873a0e44007800900020dc413588a301a626ec4678747114a18fc4a584308f17175c25b83a10722216c42e87b50dfa13e43078c24869b0f8c1ec839b1242259c1a685110fda1fcc3fa470f87420e6c1c8806100c61e2c387885d13d227ac45e88b31242271488f876c8f170e841cd839100ca017c41b882f106a216c4f489eb117a22cc4b389cd138a14443ce876d0e7e19cc85c433b817a0f6c21484b7098e1fe43fb831b024626844de833b106e1e2c4bd8c34867702f404181230bba131c25d831b0fee273c1ed8429096e1fe44d0885f0676178c1f0839b00c2018c032805f069a24844928927117a22d445c890913be25ac4be83710a22169445189811376172c3a385770d2a20e219dc3e307b20e741c8806500be1fb43f9833b0fe219ec39c826b0a22242465ec9f712cd275e4df88de939f003c0008673086244bc38549b793b226da485c79f0fc11fde18d87f9098e12dc21483db073a0e440918083017a1fdc41b836718ea242c37e89bd1341242e3b689c51166242c13589a110bf217c4dec4f5226a18f461c49a1981e21f44458d4e90bf217c4bdc63d123b1834279485f987221fc3958cbc8fef0c6c3fc84bb098e178c2ee83a10736048c041806100c61c3c3fb834d1242248c45e88b31386273c3b686bf0d8220c43ce90b88fef0f8c1ec806500be)) (q (ReplayFast.packedGroup 6 0x18c030805d22423dc441b8f688017018c007806100ba017c77991211ee237d4211811b0562045c08981b5036e005405c858900160cec7b58499228626f423385fb0c9623ea2c4c00f13720174030806300be003c779811b0562045c7b38589037e178e3ca855c8b13018c00780611ed201748908f711ece020424c85891ed50ac6031800f00c2017402f8ef322423dc434a8f670106046c14b82b10bc6002c19d8f6b093244ec3a38f72867701840318f670106239c1128f568017018c030805d22423dc47b3835f1ed21adc4de84991ed60cec0058f328bc7003c2f189b980c6018402e91211ee23d9c0048083044a3d5c4738f6b09320e3c69845e380ba0184031800f22423d9c08d82db0bc63dac24c896d8c7a15722f1c06100c63da47b88f670102162619d8196801f018402f805d0d76003c2f189b912da1e2c10e82190b1126e677a8f8722420afc7c18f0d0f15178e00786bb0846020c030805f00ba178c4b6878b043a26e47818eff0f0211b44de875b103a12643788f051df23c0426885a49373178c007805d00be01844b6811b0226009400a8117036e06d435d842308da08643c58081097712ec0cb496d855a0abc78145e3801e1aec211806100c6019402f805d1dea25b47c3846d09320afc7be878b06fe0184041859921723cd402f8ef500ba046c15f8113004a005408b81b7036a12ee40e89ea801f1aec030805d001e178c3c5821d043212ec2c4c42308da16247c9882f103a3ec22c4c837105620747ca44bb801e178c10c8211043a0024041811b00c2017c006800109763bfc7788ef70d2a19c436489a91356228c45488f3125a076c1b7825d04ce0fe4177878d1e0112ee007805d0d760864108821d010601844de849909763e347c988e71eb512ee02e85e30236044c05c80b7004a005408b81b7036a1aec4de8499084611b488e800f0432084410e878b0012020c03085891ec63e6425d8f37004a005402e86bb084611b410c81bd037e27ac1a985a7077617ec4dc81770c1e18442ad82e307ad26e6012801502f60c1c1e98c75098a18522c4c08300c202040df819713d6169c7b28f5d0bf626e4183831102f616247ce4f658d2a046c89288e7098a13448a58f6493d70d6c2d782f90aca05ea2f1c00f00c2017c15685e3043a086477f88371ded178e00782ad03fe003c041806100be178c10e82111dfe239c778400f8d76108c08d806100c6019402f805d1dea25b4890846d09323e0c2cc8f7d13d61e2c0898015004a003c786c83710563dec1a88f8a801f01840418f831e1a3cd434a800f11ce15cc2bb8f591f124576194817a93d7018402f8ef501060ad415d89eb106e3dec78681911e6927ae34a8df7039e449400788e7217213442bb8f591e6a3e147c4805506521a140f881ff050e0eec0ad89eaa2b716042c285faa2b318c40e346418ffa19043645113804a0442007c00f0002444a8abc3010775455630784f6a2a70be41ac51518786100284dd09b20aa20ac82d509b906e20bc84d492ba25e24aa8a7c25d05dd12ee33d800f000215e4187843309760db28a4cc1301922e828a2c3f9038d1a764df892c80130cdc091808300c2018c032805f00ba003400080090d3a3e7c77d8f971efe3db415681cf041e192c32a86930d721abc10882191f523e847af8f8f0ce220b436489a9114623cc0ed825d04ce45147d1469d866e0184031805f00ba1a747c08f6f139e1e2a34ec423066e046c030806300be01742f18f6b1bea3d9c779849908ce450c4de864b0d661adc7ba8f7922763dcc34e8117022606dc00a80b9229123ee2b2844e8d3b018c030805d22423dc4041829710561a722f1c06100be017435d878b11f6178c7be514d8842073402c802ea2971e342ad5149889e451e2b285faa28b138c3c68730937300340008695106e19c44dc51438c7213842ab513d8936447a89dc4e30f1a1562895c9e711b926e636481dd129f44bc4d448fb893226f244fc68f00b2113234ec69d0e8f19ac3af86ed0d92269c44f89b90e8d1c3e4c9894e8017018c030805d02463dbc8908f71106e108c041857921721c3c2cc8f750d6611b2004c009066e048c030806300ca01740058f9f0f163dba005c009066e020c030806300ca01740058f7f1eda073c10786b90d6a1abc10882191f523e947d08f5f22563e3a005c33700120184031805f00ba1e2c779811b022602e40128015022a06fc0de91211ee23d9c21480bd0102002c0c88f6906763dd435987810eb60bbc2ad86f1047e13e40ef860f02f5002e02e83370f16018403191211ee219bc041800f0016000447d8f32a17315e40058001217144be4f388f2a25720b447351238b32173a19dc08300c2018c41b870f0676239c2bb84d11eae3ddc7b981cd00aa1a2413e832903e1448624f911f8d5a26f2876c15b07753c36337800f0016000447dc579224210ca473c6950cde0034000833b0d9203244d781db116322c447d40bb834202ea387c00f000219bc34a883721d9002608d80091e1a239c0df855b05b6046c0df855b0eba155c1f9812301060184031806500be0174007800d00023dfc7b38ef50846127c0e782bf1f063e1c33786950d8e26a445188f3129210c421984d1019215e42bb8f8503b63cd47c48f5900aa1a1419481f1050e1c3a786c12300c2018c02f89cf1e19) (q (ReplayFast.packedGroup 6 0x72c19e81fd23ba23f28ebc6ab0d4e072c20d88c11192231c8eb89e7126e264c3bd89a312ba24147ee91df0dda1e6432451df8836072c35381fd08b60cdc2cc8820a3af1a9c0e5841b1182232446389e7126e264c4d1895d120a116c0fd8599052e475c41051dd93ca22fc04751d992b647440fd51d78cba1e643ad86490dda3f728e7c86d1fb91a8e20d86a30b36116a8b4c057032d09fe02e91cf1cda01dc03a80731faa3d847dc91691e1211fc0e5841b0b3a116c4ad8993120a07ec14f827ea39f125c8e751b1a362241a8e7cfdb00ba475c03e8fb91ec21a6c8ec8f3b006a473a8ecd1d903223f328ecc69b067a20dc8ce8f6d2395475e8ec8fd50d32106c02e808d119224dc4ae91d6a3b7254c4f288bf011947667ea80351e76064434c841b00ba3f3441b9185134e27944a991d788b616747b051d58d36473e04688c9118e24dc4c989af120a1b1c3af827fa39e3f72138c27f04e20eea8e9cc6912a947464c98904a39f46cc4368fe088630a0c07384c509de3f4401c8430a39b004c00e866b1fb619bc1418fd109de039a8e5c66b0d91472639791c78cba1f828e2c4190cee470e2bb8432a38308747e051bf8836068c4ac88c508ae023404780f5235a046c85c8f089eb7108c24e8f5a8b670c1c3f345b18b6217bc2d948bd80fa22f28dec5650b5d46ee3cf868b0ccd46e60c78f3aa36f15e421950d9884243628dac0610316001404651b3868a46728d8c937135e1b128d7c83710623f341928fdea35b00dc0198ec8a357106c22d8189231a25628d4c6a30b46116a8d3c9ad234b02348d1c993118d0d7e35b807708d50d761ae83af06bd4686023812b22c5467e03380af002135360e48d4ca33b072c8cb490191021d6a469c90113b2234a8cdc1cb03f646667bb808ca32f1a6c03681fca32b1e7c41f8820a327108c23251918396055419e81fd0316463e481918d937e238a656c07b08d10cd60f2817906630cd41d48330994f18b42d747eb894a1a0437547e58fca34641e48ca68fcb0f0c1df83c119591cde3f5864f0fc91cce39b864d0e65462e2a0860d09f5462642886090192239c384826d230f27c4486c9c9121935763db87bb1ab924464a28910a30b1a643645183848e0a9a8c0c68f03e145fe2c185faa17b149c85e517d8162038a8bdc79f0fc545e63cf868b0fc545de1f783f3041d45ce1f68356a0ab459c8b99054a2e3149c8b85055a2ce41528bac68709de1cda8b9c835213145c607b87431e5545be29385390a6235ea8b6c0c9181d45ae49b89aea2d31a6434d8ffa83b7072401e826703b5459e41b883120b14596058810ea2c702c407351618f3e1f9a8afd035206e1d7c8195151839e1ae410745a587d216928a5c11304a202c414951438842182c3068450924b278c492513b851a0a5412880e4a24b02c4072511383420392865c5670f5527464f389d0a17302c40884fa983a209440174fa580ca3daa7d1c33f03f93e7601086669f331a9c22cc41b08b13e4e418883720c53e3e056811293a723dc4df89d29f1b0be41dd4f79839e1ad43334f77a1aa22fa7bacf75164a1ed458f4f758f6e1eec5b24f73811623ce4798f7193ce23027b6d0d5134d25ce78089729ed7106c22c8f6981163d964a989e5117d3d8e00f91129ebf093c161497793de278c4bb4f5d90a2432a7adc04d089d3d5e33387a50bf53cde02b844e93c30f741fe48b5916a2782799c3c310b13c3630188569e0710642184ec3807a01147614f0193ca254a77fc5ed0bf213ca77cc1c903b5216642888589def21441e388589de71064337848708613bc63d085fa9a9b0c3c338804103b934c6337848b0d9124a61b688fd13ca24a263ac24f016e043a076c62d037103a6074801501d9273e307843709e526e60cd83e501fe06c2496c3dd22a123ee3ec87c90ccd239e1e4870910b922b61e186030c3222a631988a388021d1e4cd899d1281169612782d10591162630887cf10d512ee3048703219511b602b844a8677009400f862d02210ac646081178022228c45040838dee130a007c3f510ed00363408448801719c40ed400980c2018c032800b1efe3db410e8fa1001a3e9410c8f8f001220b4007400980c2002c03280631eda3dfc10e8fa1001a3e940048697001f21b47d4400d80c2002c03280631eda3dfc10e8fa1001a086441b8f8e801b0184005806500c63db47bf821d1f421a54004c061001601940318f6d1efe017c77d82ad043a3e840918f9f0012020c08d800d0002084410c8f5f1f1e19c436489a91356228c45488f3125a076c1b7825d04ce0fe4177878d1f45002e091811b00c2018c02f808100ba108c0058f811dfa3dbc4e786bb0f16086408b811308da00540128efd036e06d425d400b81060184031805f00ba003c7b38ef322423dc40058f750d660acc3c089bd0eb612643788f6b1ee613442d2886d1ef1002e030806300be003c779805d0236162408b81b7036a1ce400589bd0d6e21da005c06100c6003c7b3800b00be3bcc02e811b0b12045c1588411022602e441191211ee202f424c88311eee06fc3ca889b0676156a2c4c00f00160184031805d22423dc42c489bd0d6e20ac7bc458980c2018c0078f670016017c77982b10822208c02e91211ee2046c05e84991ed620c416d8d4d1eee1504456889b12f20cee43091348563) (ReplayFast.packedGroup 6 0x9fc0d180f323dd47661e983baa39b072c916829f23b110c608e808a84ff046c7e08e6d08ca00748e6843104fd277634291f68c8326bc4ee864091cb24dc46488e52369470603092092382466290cc66d10624612904c035011947e603d885ea3e71e7c8c8c68b241145ae37985fa8feb01f43fa4fd990c21cb2703c8c922d61b1a4e0d16b1191238e7bb80868f8316a490c44659fb247e4232474988461d2237fc6ff0f811d16036919088d3183c2c84465a3e63f64356874508de108c232807708d1119691d8fb91f9a47cc211874508de3f647368063247a004c7b0833d08ca3f84352859f091a48948c88fd11fbe3cec34087878b16113a232d23d0042004c2328e6d1fb247cc35684230e8a11bc703848d1fa21a04227844d0c1e1e1c2d385a9100617ec25e86668f0f47cc2118fd90e8a11bc91c474988de11a2232ce6d0e8a3f642328681091a3f42232cfcd1cda47cc91e8f6124763ee419e807b1e12018c0e58fd90d5a108c3a2846f0dd608e43ae877b0f0e3f747ed86a1053e1bb40fe890711fa240c49b89e5137e270445f88e30e9211942cc818d031603d40028086a44b018c3528829244948f68f9874508de447c7ec523b9fb247cc35684230e8a11bc03e8468a463161c0cb49b593ce26d2494c33f12523cda468c9e511a147ce7ea87451fb2120473682351f8146e68c891b8a39f1d244838937138124c64fb89310749470647189bf11891d167ec8745238247e403e8fb900f63c2403b8e6d1ec201740098023003a3f348e791f3246148e63568464a4630cf40e586ad03fa23f448189e5137e22fc471808d236a00e42cc8fd1093611928e7cfb91f9a3d8419e8fc124621a943508fe11fba1dec9028fd1007202344638993120a473a902c6ad240948c619e8fc103961ab48ee81fd0236047447e8ec913ca22fc04680391fa21a0424d86eb05c6038a8e0c7451fb247040ca9230a46f05542bc804302d548d62bd85cea4633f649188744a4670f441995231a4623ee48e0805d1ec239b47ea86a70836167422d895313ca22fc90b5231844247028ffc59d23fd48be378876f0e6148b634f850708b148ae32e875aa3ff106c8ff522987a60caa8e0cfd51ec23f3420d805d0b3a47047dc91ff8d4e47fc8f6c33d23c51d163a28e6d1fb247b4913c4230d5a128c23452259e6e1e6c906c7fd241a241a2cbc81106b9164e2c985e90b2d3e8e0388fa2a44720442d851ed9fb21d14736819523d94886210844ea3ff268c22d51f58c9a1d6a8f6d1ed1fa947be8b28f08a3db088c7b08fb90d4e01c47e6841b067a47fc8f151e793ca23823a2cfd923f21d147e6492f809e05ea3a2cf610e8a24bc8f68061011a231c4c989050c8a47047dc46458c8a18fc8dfc33d03f9448e210805323cd24be7ea8fc10e8a191431f821d04663ee47e691bf125d3e8e35189a31e6d24be032808d118e264c48291ef03f91d163a2892f22453cde0e58fa2925f3f043a288230dbe08747dc81cb00c624bc7ea91ef23da023446088c9118e279c49b89931292261c48281fd0d4a3f8441e8f371fbd24be7e0821d1f72018c3a288411fc224bc8fa521f929215e44f389810ba524be4978906a3ff241c49b895d23a3167422d519982aa062a3a2d20323823ee48e88fd50e8a3f848f68fc1233247d635281cb03fa0cfc1198fcca3db1ab421191eca3af196432d802ea3a301943a28fe123823ee47b091a988360d148d491e3134747444ad492f926e25741aa47459f8208747dc82331f9a1d147ea91f5125d1d167e091d704663f3410e8fb900c647fc46088c9118e279c49b89931346257448287451f3148764a489e71182023290dc4230cfa014c24d91e789de11328ebd1c11f72475c7ea91f523ce3f028fac4230d56381c0188039235a3f44340849b08d611342d385a923e313b426e85faa3cf018c49791f51f9924be031808d1182231c4f389931292241449791f123de018c0e586ab03fa0db432386a1060e3f748f3877b1fa248163409204a3db00e48f652198b4e17ea8fad1f50119475e8e08fb900c63f6c7e091d700c647fc7e692178322023401a8f3aa3ff018c04691bf800a3d843538063067a16740c591ab11c626fc8df51d7918e475c4c9833723fd485614b8112a427013c07252119002199a1aac0650d450d4e1a983550775483e3b79200a41b24dc4ee520b93ce268c32452098b160c943f351c3816204bc0895123909a3f3279bc6ad1e6e126c7e884190072470a79bc42308d6448c2b98f36a40f072c0318fa38d4a3e8a048c3f50775023e04780010121481624d86eaa40701847b052018de21d6a8ffc90523c547f63b786a90eb51d1635381cb03f60a5c20d8744a3f71e0c37547458d56477c32e87990c921d147ee876f0eb5471e8e3872ca3ef1e7c43087e0a3eb23044f3894923ee447c24d8fd123ea3f841a28f60a3f308cc7e051f5883247d28fbc0630396230446389e71326252448281fd0c8e1a947f0911f09363f448fac039086647142bc91e71fbe0c9479d51f38d4a21047f051f180c620bc7f091cf23df0cf47b051cf839607f435091ce9e6f15dc2bd8fd11e6e3cea8f6cfd1093611a27b8cf71129147ae183817aa3d300e48e251e7807210cc8e285731fbe19fc8b051e583961a941a281fca3c7072c35381fca3c3044c0dd8118a3bb)))) (q (q (ReplayFast.packedGroup 6 0x108422749c988fe48624dfc33f244919160368644936710848dd49b180e246a24d2c07123d9002e0e4800a91cf2144473494d838a25324cec60f221106ae0cd81aa8363066c0d841d9839207620ebc1c903ad07760e481dc885f10642174435883210d24cdc36521b506ce0cd81b2835f066c0d741ad833606b20fbc1cb03ed116e20d845a83f7072c0fd41f9839607e24c9c2cf22192646428911a90b7214442d44578836115a22ec41b08b92176428885c931f122c76449459076277246cc94511b124ce4ce893292df26744cd4963933a25ba49bc99d12c522be49b88ae919324dc46448ab932622aa4c2c9931309256e4c9895a8ddf272437749619392258246ac9c911a9247e4f1891e931327b44c448a793da229a4afc9ed12bd1e764fb879c926b27dc49a492193ee24824c6c9bf13b525d64ec8974919b279c466462593ca189244ec9e511391e764e6879c8ddf26cc377498993621bba324c9a50c9118964c886248bcb26342f2493593121792499c98f0bc90e9649a83a4914f24cc1d24011914e004244ec89d002122ae4558010915f22bc0084fd190c21a148e44fcd8d4e01c47e0c4ff08b13ee635991929f3301ac9164f6d80e2478a1afc42306bd0d562408354995b108c6564f61839e45da7adc1cd2301076e33a81da9e7701c47cc4ec380823b0a076c19d01d9020e21280829373188c4dc446d884211b2006c421001905860cf816084b7074412d44c3884a130a0f8c1cd03e1112e210844a88a31084228446b884611aa182c1d3060915c62138570837306740dc444d88421132224c42108911e2e03e878a913f108444f49af8c2643fa227c4e508990a561da83b106b1083e2b285aa83fb1a6c0e5820f03f90016002844f04363f02147c28f07560a52321c49d1379113e321844e91bb17941d288dd131d241e03681cb2332463c8cb478789161e1a233c6b713791196211859908cd113e0028f611f7201b422784650d363f34483846f2372108c7b68004920f3d842278423000a11947e688371e763ee40e5869b067a465c4838937130e26bc69886c91fa219a424e8f5b0ae6173c7b6c5990b3e0d7c7f04f3b9f82086c0024f0980ee26f2764c0430f0d39b603b89838d6626f24a9c697041e46ca4a4c6f10e5923f6343912291c30fb487548dd933a24d2463c937120d113e002818f089d228625f84f6905b04cc088444f889e190e0ca80048c8318ac007444f9faa11947e6883708fe3cec34c841b000a3d842ce845b12a627944bf85cf0ae615ec2bc8fdf1fa21a2c210804d0156113a13fc6f10ccd083e7b686c8800b39b423284970009001e03e89bc800b39b44c18fb900c63d843208f3b1cda083c4c18fb911ba119434d8fc1247a3f4400286c90d96472c336875d1fb63f7c8f791ad011a231c4c9890523663f8441f91f2800b190479d84651cda20b410789831f72237434d923d1fa2015c0e585991352269c4d689e713ca264c4a488e111fa231c0fd808d011e0a5c0038005235a046c13f81888c833d847e08e6d105a083c32089831f722374232869b247a3f4490488c9126e26bc36486cb0eba16644c392351fbe472c7ed91ef1d92072c4638993120a07ec14b8643117e279447088c113ce228401a8155002206248cf80ad03463c2403d8fdd826e043a46ec465104620ac4188fe11fbe1e7c7b088dd1e7646bc8f98fd10cde00e48ea8fdb0d0a21843f14983a486083a46ec465006a48240aa88c11192279c49b886d129223744d78fdd0d2a1e1c7e888e51fb619ac3af86c691cb1a2c8fb88610ae645e4183816a8f0f106433791b68c83083c41685991cda119435e8fd50966106c34c806508b6256c4a9899313ca26b445f921924123f7c79d8641230a34c43348fd10842015c3c34641a4123cec232882310563f848f98fd100720232107ce6d24063f3490b84650d7a083c03e823e841f20b42328fcd106e485c7368f610c823f8492086b7032e108c7e0898311ca1a5434d8fdd1f720abc40e820e91cb119491e88e51fa1260e90b84651cda3d843208fe10d6e20dc41685991f82269c4d589ad13ca26fc4c988e111fa260c46391bf0ba2023404791b51f7218c4002811b066e083c0c482d70346071a920c4650d7a48fe0e7823ea42f39b42328837105a166435e8fd50966106c34c806508b648f44ad89531fa2264c4f289ad117e1b248e5808d0cd23f6c89191aca3df21848f7482d9ec220b49228fb9248239b4030921708ca1a6c46488c7126e264c4d789050d9246cc3368fe1247e3f7a922c82d248708647e05241905a39b47b0846510563f844188fdf06a23ee40318823247e48240468f3b007247cc7e8523f88ca0d447dc869b1192231c49b899312ba24148ce8337232a1adc7ea91d1883647421a8c6b906a2465291ec039234e34c28f7c28322e920b623286bd105a08fa320c59f0c8120b63fa882ca2ff05742fd4d6b8b0e45fa472c05708ca1b248e586690cda3f6c7ef879f0b1646ec228871510761f82416cfcd1ec239b47ea806508ca1af42598fc123fe16747dc91ef19d20ab41578f091fba141c6b54641905a0d0447286970c8148ee0e5829f03f510ce20c8432a473072c0fe51bf83961a6c8df51ef852e119434c841b1cda019422d895313ca22fc4aa89e71292023c046811b006200148d691ab04ff) (q (ReplayFast.packedGroup 6 0x3f8c01c907f006a3d5428190ad0cda046c85586950ec61b1c4d691a3011d140e347858b0652114406f81f0826342ac47190a70d2a039c75e845300ca140c08d813108b23e944ad8031007226b483f91db213e1d8c259853a8263141c27e8f310262427a281c0e71d7a019485588e3214e1a54281803100a60144027907f1fc63d54337927b234e1b1a93dc0e71d7a019493d91a3241149ee47190a720861d74337890511f2492c005906104ba104c1778219052e49e68ff90068a07039c75e80652156140c79889db1f32401c4ae895b119226b404690ab1e62141c47190a701ce3af401b91db1fc6427c3b1812116b608443cb45638cde158a8edc8e3214e039c75e8037007200d47f1907f1eaa1a3c27284511393162c4e490ac8a07039c75e8503006e3f8c282d17d04f6410a281c0b10a0641fc282909f09ca0392282c0e71d7a019485588e3214e1a5427e91db08b1140e0738ebd00ca487447190a70cde039c75e8065017a42ac34a8e431c8e023445f8f0108b2116c281850509fa158a471c8e32085458e33d8f031df2131412e9162a4ef1a0425285e4a4eb015c88445e580a6113a2b1c4331e0618142b184d512c21792939c681249949be2cc885ea4d3039c75e8037045a3f8a89ec07d227949861889268a4bf19fc42386ea93af039c0438ebc91c742ac0738ebd13ae497c7768033043a401c350926124de3cc408e829f11c607ea938d1a3010d49be0738ebd249e42449358493213d49b633d8f02a4d71ab492852578d4200cc08e9256a4d319e40ee5267919202327b6c67b1ed949960bb832ea4c712f437d492b85f20d6a1b6c92b06d9275e0738ebd00c60874803416b93ae05aa92fd0ab043a401c35080e71d7a018c1148fe304664184931925f01ce3af401b8905234602342379227891a41fc0299226a4c7039c75e909f09264986855821d200e1a840738ebd00c608a47f180370466418404688bf21aa497e9248fb2a29f453c0eb4fd5852e3f5292ec07b223d496e07384931d79496635080630242495e14f808b24ab3ddc0fd5253a0fe039c2468ebca4a3127c656524f81ce120475e524d893611327b5c69f00ca00cc27e81231ed5492e021830f03b94926036833d2471253e022847503ba253c8c2524785f20fb41ad52458bce16ba921c3d12205490606f84f4a47b05dc8665235808a19ec916830f12a222c40ee522d8af210ca073c0e72085489e340844ea44b167423c845aa2471aa489151a187620a42073c0e72341487e03b922681cf039c0c78f55046a08c411390a720c23f8c34d8d4d129e48928f7c1dd1fc5039e23780e71e6201a40c78f55046a429c23f869b212201dc118822720c23f8c6a688f121aa07ec14f89832155086e03b911e826744bc0ee40e7846a429c073907f0916039c099907e81cf02ac02682271fc608d485380e71dda00f4338823120c2086c80391ef1eaa44248568fb3062201b40ee90d7237d47be1189061046a429c10d9007106e089c7f1830f1a9a23dc34e922c93af275c47b4133826608d485351a18436401a099c21b0462401c8308fb300da0cf40fe40e78266011c05880e7213e487c10d8231044e401c7f1869b23de41fc24391a0a3df1244338869b20c201cc36389a9134e26ac89791ef0d3a35348488f55093a44248568f93062248b61b69219867a3eca073c0b1026601cc91690ab0d2a011c11380e71fc6486483f84e52249486624591a1808a19c436389a918d244bc7818ef9098a09748d040e7816201cc10d90070d36053491a846f2432129c848907f23de269c0735235829a1d744b6522d8566044a912c231044e41847f188370ce21b2290cc0730942486484f40e7825602c402380730cde1b2490f909f094242448f7883711e2251c830822b1fc6011477c8f0304ba039a90fc07324331d8c8559217a086485615991c2a40723c40ee51ff8d3607ea8fbc8c1117e44bc86a81dd1df207ec91c83c50616091c1f088a723e7248c1a544fb80c6482227ac4f50bd613ea8dac043236947be353807121aa48540fd49578e461e5a29dc69908f611644ab8f0112ea269c29d51ed857e1ad43f851e387de0d6a8efc6991352269c6348f011de6146c22c418782aa061a8e8c06f23a147563b18fc6a39f0be419551cd8602432a8e4c2570ccd46ee2cf87fca373162c22851b78caa1cb24f1c6f90166096a078c6a7083601a40e581550086045c07889e2a36b15e421751af945e25628d6c6a30b36256451785d0a3571acc42f51a980da46fa8cfd21f131d466e305858e81cf131407351978c1a13c20fec66f106e07f28c7c66d10661b227efc03f1fbd45de33b84328a7714ec36384c522ed46262cf8fcaa3030134340844ca2ef19a422649a3867a268a891c7770dd5446e307858f0bea13ca4a5c97512951b36366863f0d9544362ce8f58a213162c86c50ff80ee277a4f3c07713cd43ae31781b8a1b712fc05d4fe1876a0d82455c8ab12093db62658f029e7719bc36349a39e76268c7b64fdf89963bca7eacfd51e753f6e08188d303f53f564ae8ec9918e07ea4fbc48508f23f3a4f6c6ed239d11ae35d846a93cf1ab423540f981f2045a472c83b11c9279603891de93c701bc8d549dd80c6466a25dc8510975276e34f91cc9253018c49449d980e247fa4e6c3c92311262e0e7898a889f) (ReplayFast.packedGroup 6 0x4c484f8121010e230445f912f21aa07ec8218297229e0bbc12e8b1903ae3f8a8a7c77f00012c660738ebd1eaa00d4798805f0242021c46088cd04ba09ec77680af019904c6209863f1eaa039c75e830b20c2001c80380351e62017c58c9043026202344ee88c1052e233489782ef04ba075c8fb8fe293af24e420041d7861e075a098d0431eaa2c640738ebd0616418401a8f310262429c4eb88c1117e08a489790d51fc6470c1878297229d104e7aa80e71d7a00d4798805f23de429c20984970119104e003900723de429c209909f20863d5458c80e71d7a0c2c83080351e62017c46088bf119a44bc86a8d4d23fe3f8c14b82ef04ba47de13d8eed015e047406651ef8826427c8218f551632039c75e830b20c200d479889d7118222fc89790d509f60a5c8e149d781ce3af402f89d7011a047423792271dd9470e003900701ce3af4798805f243207da58cc0010f02410a209cf5501ce3af40039007006a3cc402f80010242021c8d189ad08261d74821877b214e1a6c24a86c68827410c0738ebd09260c2c8308007200e039c75e8f55006a3cc402f8121010e22fc86a88c1225e104c85384fb052e07dc7808c691f9a4244916907f09362ce4114836523dd13ee177822904ba3be47f1441381ce3af47aa8035000e401c18590611e62017c0908087234626b445f90d5118244bc34d8d4d092a47fc91c8fe320861b2414b82ef06ce0da40ef8b188617039c75e8f55006a001c8038f3100be42ac853869b2086125c27d88c1117e468c89790d5135a47fc14b91db0d8e1d7420992791eaa42ac853904323b6104c85590a72086050c7768007200e3cc40738ebd00be125c27d88bf21aa47fc14e8299006a390c72391c3015e1a6c460912f06c6072c00581dd23ee099418581551262045c49c83fd145949e6177822504ba002c7f151db8ce2470e1128fe2899f1a3c26751a78ef21faa855c23320853f063d183049c0f039c75e805f08de126c7e09090800f001c82148e381ce023c75e48d38d1e0164228479d816a020a365c93b07fd179637c825a800f001c10e90a6800f000435a8f3101ce3af42f286cb08de120c00390908d97039c75e805f042218967f18037011917962f282111fc5179600086b50ce208648308465212201f43a480010efe000415780e71d7a1ad43388037118244bc0ee83070432418493090ad08ca424403e88c5145e140e000885f0eb6166432e864d106e173c2b987e710f21fa2232d1a3135a039c75e8483106e4612218c65d0c9a1f9a0b5c03300be10c2000c0011f65055e108904280070024047400182d6039c75e80011dda00cc030808d02d642ac47190a70d2a468c4d68003213e1d8c365850302ae17947f14003a34626b445f8f0121aa055c7f180e71d7a01840b590ab11c6429c34a91d12122000c23286cb106e41842f2c2252085119682185e520fe126423245e5a34626b485588e3214e1a542f28d3088cb238c85390ab2086468c4d688c5145e05ac34a868f00b2488423286c90bcb20dc112906088cb15cc0b588e3214e1b0423285ce899f0164910415781ce3af4030816b00023bb485588e3214e1a5433881a9213e055c84884cf0a7722fc78091d0899f05ac0738ebd00023bb40308033011906a6019869502461d8c703808a82af238c85386710392039c75e806102d60004776803321561a547218e47011a230445f91a318d244bc4d6800b03ba1b1c364825f04ca0c1c821875d104620dc41890ad02ae41fc24c853a82af10649168f030866131c26780c30aea17142dd889d02ae0c6448d89350f3a24c486881a90e76189229dc0e71d7a05ac0008eed0066023445f90d50006231451789df137a14ec2cc86570c9618c43f385730b9514ee0b580011dda42ac0738ebd137a157435d813b200e495c798416b91c6429c098c0e7092e3af2001c8e3214e42ac03e807b200e000c798400191c6429c0738ebd092e0002081c16b03b9000682180e71d7a000402f8f3100c6401c02e82ad2385000647190a702063f8c338800121561a540738ebd011a230445f91a3225e43544d6800b03ba1b1c364825d0eba1d8c821909f028e04c480382190a0720dc8304131a156238c853869523fe48e414b836705de104c83041038002039c75e81311e62017c04681311e62040c821413180a2073400081312122108c47190a701ce3af4058807b005e054c09690b90346141404688bf21aa479c281859903123eca282c0e71d7a01847d9450380f6044c42f82970d7649e2081c0e71d7a017c47190a7215622fc86a8211200e000e14f91fe800304c484888e3214e42ac0738ebd000200c4001803700723f8c83f868f0a76427c3b185030bca14148d38f3120860844803829f0206234c8ff51a78d1e14ec05880e304f61e5c5ad450581ce3af409085051e61179628181312122039c75e803920fe00dc7f1868f0a76427c00088e3214e42ac2808f31016201ec08982970bca269c86a91ff20860ab480345e581ce3af401a8f55007241fc01b8fe302624244347853b213e42ac2808f31016201ec8a6815b0a06044c85c83f311c6429c3b180310d2a391436386cb0cda208c856858b06521cdc0f883d504ea0eea281c1312122039c75e803920fe00dc7f1868f0a76140c84f453b89321792281c8e3214e00c40738ebd006e))) (q (ReplayFast.packedGroup 6 0x104c8488217200e140c2828265117e43540c6415788de14140738ebd02ae0234281c0d101ce3af401b8fe30452410a0abc0d102ae126c84880e71d7a22fc86a8503006e49a47f1858520c1140e06881570936424445f90d50b9e3c04252909f0a0a140c8308221200e1a9c9128fb28b9f14140038001052e0afc803857d8d4e07ea281c0d102ae140c45f90d50936424437380010d521d6c32e86f70df215f47f18585842e0634803457d81ce03440ab8363118244bc37486e1000e000472281d524c208e485684fb07e215f42c2858110e617ea2bec7e70fc20be48ec4503917e435406881570936424410e8233200e41840c6c9a51f65055e06886e70dd21b8423780010d52001c0738ebd20fe00e482182b3046608a48308fe30cf61d6c32e80f9118231a4897843324c207742b985b3215903e6282826481a3039c75e818d1fc60344031815681a3410c0c68fe301f2424485380010d66001c03d874901ce3af40688f55006a099445f90d5044a08448309007237e3eca160c15b0609034685380f921220004359800700f61d2442f818d1fc6039c75e80d120fe00e4337808d118223148d18c69145e26b48e28433215a15cc34683290582208c3f387a110e616ba160c18d1fc60ca485380010d66001c03d87490d921b3434d875d200e0afc109850320c10346000800700f61acc0c68fe300aa429c3a480e71d7a39141608eed0066000c4628a2f0afa234c26280d10d36055a2bec001000e01ec359885f0b321d242b9858b0b9e20c485640d181ce3af47228001000e06347f1805500f60b047768033214e1acc3a48003234626b446088cd0826126484f81230d1e0644830918f215a0ca40f8904304ba0acc09b8f8f01a103e60c68fe3214e039c75e84530afa00c401c8035006641fc7aa8eed0d1e03e44e4922111a6139425940f9a14e1a640738ebd090626b407c8fb2858302c43478421039a00bc0ad816d02de07c4469828504ea037c1dd82c10225055e0ab90068afb039c75e90a70906099445f8f010d3247447d944fb80f247b2132c0e7011a3af20c6d0a7000e03bc000873901ce3af47218e47006e063484880650906099403c9007011a11963388037118222fc89790d5001607748ff83c5048e13ea132c0e71d7a429c0c69091090600dc2be8eed08ca401c322826488cb039c75e8483208600dc10c9061000619c4232457d800e485c000418d83aa001c00080e700f6063477680b1242a08f415f857c831b0004359800700f61d240738ebd006e0634322c8f92346000a0c6c001000e410c85386b300f61d2433880e71d7a00dc0ee830704ca401c10c906124c242b40c688c50007000c046418d84324184003800100f647b419b82b30d66217c2cc874901ce3af4517850305da04548c68fb3034601840c64265a14e039c75e80370016097c132825d0ce20774000800720860acc0ea80ef0e72390c72381f300c61a6c11f84fb120a43548d189a701161b1c08d875d08220bba27dc69b00c647fc91c82f307c213ea312c0b10afb04b408944fb914e2454153441380f6260a1b7c039243a4712185c03524123dc43c3429d8afa45da07cc95b23a1001e07c8191000d04c634d88371a61001e1b79061053a039c75e8f3100be04c483f80390616022c45f90d5118244bc6348007200e00047d9833d237e19140fb90a71e060a5c821877b09f6050c0a78eed0996427a1b7c3f920c20a740738ebd1e62017c098907f00720c2c04588c50d3a22fc86a88c118d2001c80381c1038a3ecc1ae833d0c8a2ccc1b785c508650c2e79880e71d7a048484f863d0002039c75e8f312086048484f878101f2046c14e813120fe00e4003900700be023445f90d5032241847d989d9237e4244853849f0ab90a760989252853319c401b869b00be230445f912f21aa002c0ee91ff24720bcc1e28299053a24c4484826c826304c47768f3101ce3af418590a724ee427c090925b08250c2e18581311dda039c75e8f3100be125c209811b0242410c84f84e501d209ec312441391c60c2e003900701ce3af4798805f117e435433690a70d360c2c91c904323b6104c830466d918a28bc45f8f0102623bb407c8057000e401c79880010d521a0493b909f24b63f34848849b244215cc8c985990b9e208c891430ba34626b445f90d502623bb407c8057000e401c0738ebd1e62017c0008e450d36125c91c86c90826208c4189061215a1a2c2c5919108a213b426e88731de104c607c8057000e401c79880e71d7a04c4853869b06164424856866d092e20c40b589c10d910c2e003900701ce3af409890a70d363cc4237816b117e435402f923908260c2c8304b198cae48aa209c0072432401a185c19101f104c679880e71d7a04740198007200e017c09890910d4e120418584a5213e3da4703430b81f2039c75e8131212212043408f31023a02bc0198057089a13140b588c1119a033a098c68101f200043548057093648842c181310be216bc8c9413181f21a0402b849b244200043548e451ad618ac8c940f9800e401c0738ebd1e62017c7aa803506164184098811b010e03e47d941d780a613b42264187806a123491640f9917e479c86a88c10396492419e81550c8e07dc07c8186826304c420b904282633d540738ebd061641840039007006a3cc402f84130c7e) (q (ReplayFast.packedGroup 6 0xee414586610cfa2a143c287310dd6138c70a81cd1c0a0eb42f683b70bee497c4268e210b1a3844196857706222a2a542c1cf1c16073470283ad07720a2c330867d07660edc3c187310e5e1bac77f92210f9e388442688411c220d641968e2306220cfc5424b1b839e382c3538f0123a237da531c19f0342475a187c48d118222fc6348f0123d20d54710883d1c4500360068e150062191433e83b9075a0c3c3b786f114c6371c0258049051638146f687310cf615e4262843512a222c411b924b1c21298e18786a90c8a19f400c801b0de2199c3b7800d1c2a00c46ed848d14c6448470b800314e3019424688c1117e31a478091e90d4638843cf8e2294c7020470a8ddb1c323bfc58d873103c2016a187c00d1c2a00c46ed830f1b8e12345318e1909962c6c6f68a7123692c6e246803100aa38147b68a7192a223240014a63801a38541878dc7091a00c43228ddb07720eb43c28a6300aa0a2c702867b0006230463491e91e06388426288610e65298e3228785001a38541878dc7091a387c018867d1bb60ee41d98ded00b6000c4608c69030e46d431f84c5042e078470582c50e6227745318655053e385c9288de4861f003470a85ed0bee01246f6858f0af20c3c1118e1f07720ecc70582c5257e379414f8bb0861f003470a80490096376c70c8eff09960c3a531c0710342067423b925714e10c3e7028ded07720eb41d983b70342067404f8223046e0b14708832b021e0c3c6f2811f163500363228ddb07720eb402c828b009a371c0188a63001a1abc35686ab1c16385c711859b02ad298e0268dc70cfa11bc21d84a50936386470b8f6b245e387a006c04d1b8e015c02c8e050bda17dc531878509c61fac00687330f9e1642531c0310cfa38640918493011e230489787830dd6497c4268e2124c23842322ca631c3a376c9648e15009a371c322846f0902125c9634645809a371c02c8e05006219140ed52c99bb6387453185f90bda17dc21484d109f24b241338e0500aa37b42c7857918154b1e9638e1aa59317b42fc842909f2376c70e84d1075a0ee41488b94a58f447c70b52c580c2021a938d27111f13dc67818f71011546660309198a57f06840ce92be94eb06840ce811894e304646f24a63875a0ee414885f9033e17b40d0819d1c3a376c9628e0504ce29c427c8421005e073c32d8a631c164b0c0ed8e1711e21a9c03890d503f60a5c08c8a7501fe3792538ce0504ce067c0d08a71099a134470c8e15084200bc0e78653089a129c252823ca58b376c70e85f9033e17b40d081cd229a00bc27c8e1509a228ea539c3df07fd29c60cf81a114e229cc01752c3937a4b0624e849b04794afe09a810ea57b046c88e52bb840a090295cc1ff06fe090295bc177070e065a95ac5c30b8a2d3a959c7110e36199a958c427084616b2957c6870d0a1632956c60321914aae31688110b5d0d1e1ed834725530ffc953c92512794a9637b85fa8e3f07440e782c28d9f150c38f86130aca10dc367858d215e23ea951c5650b1d4a36194928ca5430954164529f8f961f6c333529d896a12bc356885e91b323644cf46cf8d9e117c256529b8bea17c42d75299a0e23aa423b9080a52f08141ae493390a224ca94ac6f309854a4e35e823ca42f029c1769216a5230f0490e528f80f616d2946c68d03e14a2e100823885970dfc1028238858f0b2c1d882c6a51307fc1ae493392662172943c81d06b54a160ff829505894a0e8fb802ea503244c150527f8c06264293ec247139949ee2b681608e930a9c3a4850ea4f3182442e526982ba496e3d2857085831e9c1605253854e23bc48b524f87460c5a915c3ab074e0ea40ff82c510da0d62913c913054d4876123826ca433020411f48e78c12239a90bc38f0dca090a90ac4b909a947fe3148876a3ef082c8b951ef8e3a1c4c33351ed8a621da28edc3c70f7e216a8ecc1df05f60caa8e1c1d50dfa0a4a06ac0db01a946fe12782d307ea0b228c7c1df0655035606a802ea2ef0b840ef8238a29f17c427b512d8d0e4882499c93313e5445687d885aa21308141ab50c987fa42b6870885ca15717d427b44d38972134a853c1770b21427e0f98348934b0f1c4d2885a83670f8c31081830fe606cc1a59091924a23aa83fc68b089941863aa83f5058a01e41645043822a3c6a803c56902c13f8e86488569f67077c7c7886105193e3e0ef832c9ecb441c3b54f558aca16b2798c4b90a1d3bb603c802e9d7b025c1214e478a6212ea721c7231c0f037c14849e7864a1cda4ecc31b0a1d27268c3826a93831adc8c949a5a22a0c624adc3b5051924de2b2858c92330ec414649158c0e1ed442d49098e1230f2471c3e905911e8613088a68e9324644b8469d8d6e3c22336c93713e5173e26185fa8b0b27c44b084d48a0b1a143f185038cba1cb21b6c1ff0585099646a88ec82af018c24086a7011a3d9422d40438af2010c896843281f3128c4f340d1a4c20c441b640078cfe1a0483e40018002001c0ab84132122034410e823301f2401c83088bf21aa269207cc2650a0603e2073c0d101ce42ac830418d871e1baa073c265031a140c00081570a0a034435480e71d7a0234460912f24c242b492f80d10eee0002132c001000e055c209924f21210636000800702ae104c84880e71d7a12040688fe3045a4184000800702ae) (ReplayFast.packedGroup 6 0x13c4717812f1bd2050c70480011bbe0524889825d008e374c090848900be06a633d80451ee63be2097c1a9025d0ab65538ef8825f00046ef8e1d025e447403c8e0d1c3a00046ef812f033a0ab4232c2b302290ab671a86a700e238740008ddf025e44740398dd308fa067471f84fd1faa04520d4c0011bbe144c70e812f029206840ce807b059e043a0a4c5f90bda068407480e300a613c20a1c0011bbe01440d08e1d04f6050c07140a584523872000c0bd000237a471b80a5055a3832052c149014a374c09180011bd2144c05e81a91c7a1194114864488cb018c0f9807b045a47120d4c0a51ba6048c0198063011623046348149000237a428985f90bda02f427b819f03421af47ef8e2f229a227c03d84b2829302946e98033024600046df81991c12052471e84950ce2191c7068063035211940454647800237a405e82ad8342067403c8645055a3f720a4c0011bd202f40a48e0d043a01e400141499c12052471786471c6f0294416c4931ba5191e0528dd300c61a040198123000237a428985f90bda02f427b808b117e3c04323844d15ba004c09b86448c8f126c71a86a7244a37f20a4c0a51ba600cc09184891eda38744a8821d11923834031808a814b00046f480bd03420674039882d0c89000628985f90bda02f427b819f0342047c0008dd30c8e140427f8e3f1c6a108c35980771c6e26f43228e2f099602940178149141938de03b804d1bb21274329844c8c8f38740008dd3023e0524570421988f638f2000c11f01de144c05e808100020864001815100fa38dc71a42198432389c0008033033e124c108821d02d6382471e88c10ce231a489781dd1eda49846a683071c5e39046f980570b1605ea10cc2190003124c0b58f77015e047c02f8e0d11a238fc6fe81cb006605ac46088bf18d244bc7808fcd1c6a38740009239233a191c71e811702aa08cc6f98e27245e08a4704522f8a2617e42f680bd09ee3db49308e2f000e015c9264001868a21b40004fdba4aa05aa468c29f0d4214047ed408988de0222080c1cb11a243540fd81f70202191c0be889c9c6f13fc570494b92963c0a08cc0790231377670c84fd1c2d375628084ff1c6d370e486893e9b83370c6e0811d023e373a6e0cdc1024237726e1cdc31baa048c6f351fd833a071a8eec9b921a742fc86951c59c1a37f471a8e271c761a9c23e91dc9a9706746a551b58a0e33d266fc8090b55316600183b90be60ecc2fb8ddb236a379408e8dc700ea01dc6fb82c31c2e16b42ce81951c1637dc1d983b7033a38441ab833d18b203cc66f51b580e601ec03c8dc71c2e382c6fb8fa3806638ce2ce81569c5b38b42458e329c5b38a423f8e2c9c6711cc71947318d0e013425387309ed31bc48fe4dd9833e0684210804d005d29d61dc83b314e934c61c3823894eb0b1453a497b92f61cba553d0d703f528ee240848d1c51254e01b80331bb10c8e02a928c84ff01947b483548263230404340438ee21cba006c6f11ef1000e3228ddb001a386c1918e11106e010c6e38033092e000c46091a318d244bc4d681310842108c70a8e170d3234c2098c83712a6385433791c5026234c48da8e211c161a4c34a8e230d0a1e7c0e7827f1c3d254e0cf81a1229a28ec702802f0ce2073c364869b1c15010e0068323008623960e681cf0475010e0068e1b0646384432288e512a620dc0cf81a1005e10842118e151c2e19bc0c78ded1bee16740214953809a012c0248e151c0a48d46f648e58916254c917483f8842108c2584323907e003470d8645064648bc6fb819f03420654472802f0842108c70b84b10b3a2a9a472c1cd039e08f241fc00d0646067c2f981a1256200bc0e681cf032a08f2191c00d1c36376c32285f30bee0c8c705883f1c4616bc472846f08fe11ac70b48e595163e8c8da483f951600c410f8dc7092e20fc70a88e51bed0c8e1918df6a45f11bc245849123af385470c91618d0e1cc2191c323092e122c6e38953809a3852191c69b1516376c1dc83ad0bda17dc4a98e231f461b1c364875d104620c471086850f3e21844a287e302f20c8c2c7828b08861cca7d1c031135226b463491a31f46000c6e349539056254a41fc213000638144608c69225e471421981dd1c4215cc1838685107e4582472c061092e2a2c018805900ae38146f68155241223048d1912b225e26b40ee83131c4246d44728e22a36b1a5c41586c89f4701340248e15131e37b2545c66f0ce2385402c8e04950b07ac1454a3b80b2015c7028d4d1bd91cc6271844c801b17e40cf85ed03420034542802f08421cc470c84f31bb6108470a84cb14751cc66ed81a1033e0034542802f0842385401f84231c2e197c53186450cfa0ee41d6878508e62a2c1458e050e6219ec2628f0312a223247d18b1b1b8d3e8e2558a34963701940464a8b8846385c2108e1508e600fc3318a8b0956371c58d8065045a085c7088e0b011a3e8c45f8e2321aa3c044f24b1b8846385c2558dc700ca108470a8473007e06840ce830f0112046c08e81111bc92a2e23986eb042e08bc7058dc700e20c3c0464a859bb60734702803d075a0ee41458661039e003453186450cfa2a1423786e70e6213145458e191dfe4b042548e171b8e019458d8123117e022a545c46f039a3814252849f1c2a385c33d8b1b128e3c0a542c1cd075a))))) (q (q (q (ReplayFast.packedGroup 6 0x17c4648de9257a023a02ac0851c5e00ec23780011c76029402580551ba637cc0808e35093e38f44c7809b12a22324047409b814a012c6e9801300a2377c08d811d01350406052801300a2191401d804b08a6021411484b0814b04040528e3c820300ec08080ab1ba504060428e2f0cde073401d846f033e068401c81011c6a108c017805d061637cc04688c118d210cc8f4857322ba3902080c08501021af401d8453096102160008e3b010a377c0a28186810b000471d803b094e374c01984991c6a01942528e3d0d3211bc04688bf00d73c048e88dfc807701ac09f803b1bd201ec039808481e319e41898102807700ec6fe40859ba6120471a403b81e238bc0358013000238ec080803b1ba600dc0198e091bbe1a3c227403b80d602540808219027e03c471780011c76046c04281871ba6377c01d81fc820304fc0788e2f00d6000471d81010236061c6ef8c59023a374c03b82351c6a11fc71e410180d6025c0008e3b01e238bc14c81871bbe02bc07781491c1a04fc035805d0be617dc6e9807f1c3a0ab445f8101053e38fc3598781232616bc24b88090fd638f2156c06b00ba021a10cc06b00ee052471a8e0d0be60ecc1db85f7032a16b471383570b3a0cf45984149827e01ac03e80751c6a374c2418e3d043a387209fc0011c760864035814900fa38d420d8dfd00f237a409f8dd301e238bc02e80011c7606740c38ddf006604740b580af15ea281c4608205022e05f45944149827e374c0788e2f00d6000471d8e0d029237a409c807b030e38d46fe8fa31bbd05260a48dfc8533000410c8e3a829338340008e3b029208660a78e1c829304fc6e980f11c5e01ac02e80011c7606740c38ddf006604740b580af117e437c080413f833a01ac02e80011c7617cc2fb807300ea01dc0a58de91c1a38d46fe85ad0d4e16748e88c71169625740798ec881e3387409f806b000238ec2f985f7029e05246e9807300ea01dc6f48e0d1c6a37f42d686a70b3a47445a5895501e207f60c78df2829301ac0a48e0d007204fc02e808d117e3c040358dfd00fa38d48e88699043a38f20a4c1fd029237f20fec0011c76053c14c4149827e0524035805d1c4e0cf40fe82291c79052609f806b1c1219ec01c805d0026067c04688c118d244bc219922d03ba15cc8f58df2827f04fc2468dd2827f01ac03b84731c6901ae0358e3d055a38bc245813f1bbe052488e8de9082208646e9441188220ab471785ed0bee01242c78df30af22ff2208c149223a0ab4717806b1c7a067c0d08de9082211d471a8423130611ec0174411855a38bc0a4813f0c8a377c0cf81a1141204746e98195044e063c7138e09246a37ca156c06b1c7a067c0d08421055a00bc208847b130638d423f8a3088f737a40e78e0d07720ecc71f82cd053e287a208c14922390ab609f8ddf029201ac71e804d1ba644746f484970433047456e4149829204fe0008e3b028a01ac71e80011c76061c7178219006201440278e091be61e1c0008e3b030e38bc4a888b1027e389c70e82998822352a10cc06b1c7a000471d82191c6a260c71f86950846061c717866f033e068453180e30ce200bc656825d1c1a07346f48e0900d20a7c02282ac84f7435c77c421980d638f40008e3b030e38bc33781a11c3a086414c84c508f6038c12e827b1c1201143bdd26d12a222c477c447b8432000471d81871c5e19bc01880471e06374c4a8806524cd0a6610c80011c76061c71781a101ca011c0278dd31be60194185418780a6061a10cc0011c76120c23a8dd31c5e011c0c3c4e5222504be1dc83ad0342039407480510519026e88e8de880d7000471d809b224201ac71a8dd3025e49dc71784770072051488e8de90a0e38fc3bc8559098a38740008e3b24ee38bc11482331c12389c93689c7027d04be0008e3b00d6374c8908e3500ca06746ef8645043a38343538149223a37a4097811d21be3f6a0a4c645028700040a78e3a827f19ec0d08ef9249609746f9804f01c504be0008e3b090201ac6e9409b800238ec8908e3500d6374c2408bfa80d70ee41d681a1045e08d4001828d0282011c0714001833e06840008ddf025e37a40c3842100a60a643bd8e3509fe050c035809b005e2a8c11a821881370a640a1809b046a38f204dc2991bfa01d47068143025e37a43bd8e3509fe11ec4d182311c4d01ae14c818700d6026c6ec406b88de04bc6f4877b1c6a13fc0358299030e12a471e869908b2257446380011bbe050c09f819d039e283c5358e0d01e607ea0a1c513053200046ef814307720eb4146813d02911dee0c380011bbe014c14c849d00ee298c4de42998002377c0c38053084204bc6f481431c1236fc0cc8dd3006e048402f8e1d154e19c47068e371c4e20b40459259118222fc14c8e3f225e435471e877b24c23cdc9028e41107a391271bcdd30926061c21080011bbe014c55386711c1a374c70e812f1bd2017c09081431c1200dc6df819901160a641198e3c954f374c71a847d025e37a427f8e1d0242050c70480371f4a1a643538e3d043a3832338c19f0342073c03e802e8c8f126c891418782863824717867b008a144c2f685f909e204bc6f480011bbe0684323811b0ce2374c244805f011606a4460825d18d203ac02781871be519c61dc83ad0342011c09f828d01d5191e28985ed0bf2) (q (ReplayFast.packedGroup 6 0x385402281a88117050404d403b808a19ec77c40238342038c39180e48037008c7ce400b8036000401d8e1702d6069c70c81010292387c005800310da04fa005c001001619f40a48e1f01161dbc080801b0076385c0b588fd1c2a06a408d8198835300040d080e501c6131412e82891c0a19ec3bd41498002040404581a71c32006c01d8e1702d601940d0869f1bba3dac7d284591bb6046c090895511fa038c6f28c69225e385414491631c09040601981011bb504fe71181490242379403c8e0b136237da045c1a71c32000400d803b1c2e05ac04084af011631646ed80331ed609fc09f8e1e8117069c70c8001003600ec70b816b00ca068408084ef01d6444c12e82890236381404588c1117e44bc7808ef90c7e48946fb41a78002006c01d8e1702d6019400581a1030e38540d480391c2e01942f985f700063164045827f117e0c3c5388e2321aa3c0435589e51c1608142d68820833300e4032808b04fe0c3c8878e22830f12948b0416b88de11dc23e91d68077006c000803b0926123470c81a71c2900ee01d807b1bca0ecc211801b0ce20ee41618e0b00c6002c356800102d6376c92b818682d700ec1d98423003619c41dc807b0586382c031800b0d5a0004080808d117e43540b58187a41e387a01dc423003619c47058063001600040cf81a1000600bc080921b039a3854702867b091a02344608c69225e49b477c84c50349006e009800300a6385424680130006013c6f680511c0a014c70a800b0036088491a8e108037061c70b8013000600c40058081000200ec7058e190036387c92c81991bc9006e35680130006006400d867d0de21dbc0fe41878026000c0278ded00a238140298e150062006400d8001001619f403281871c22088414e8e0b1c3e29d44ed8de4830f061c17ad1a511f10ab609690b8853b1bc43b786a903fb199c14c886d03f90a6639680e10e5d061e33d924a80771ab4009800300a219f43c2849f0dd60e3c11c400b800200ec005846f11fa061a005c00b1c3508660e68051005d06a6274809b01d6046c12e828903523812005c03b0016004c029804f1c2a37b40cc8de500be0c2a0ccc12d033a42e2005c29d0332108c01d80010ce2002c10c829905ea0ab404542f5833e068402e8063005e073470142998332108c338808103aa08f210cc0010342046c0718219138e0a62156c8c118d20a62005c199084619c414e803b034203ac889825d02360ab400588f92346022c031805f025a378a156c001034203ac1448e04853b00ec0808000833300ec00081a11c2e019434c81990202022c46091a318d244bc4d68219053203ac029804f151638546f686c7230a10cc14e875d104615cc7e88e208533131427484ef1c323bcc70a421980020974144800b1c0904060d081008333019400081a102360664018803901ca13bc70a4199823600040d0819901ca026c07184c509de386412e82891c2a3bcc70289511162002a0ccc11b0d3236f405e819900a601445458e151c0a0864074825d001623c447c8f010e1e116422d8f030972187c28d85628433014c70a8a8b0d32000426284e91e0638644a391df1e023cec2938458834b09740754101806200e401b8e151c0a13bc14480ea8077000c01d80791c1604040d28e171c6637da01dc1010076385a0fec3b70bee21843d5403b8006017462c8e1b09061a6401d81fd0066022c7d288bf1e023794001800109fe141c10c8dfb1bfe1bc435a877304021d6a10cc69923a107f634c84831bae14ec047403b807606960198dda8077379424186990006017462c808b117e3c047d283b307720b0c0008f9909fe387c70c86f10ee600ec0a4c27f1c45050e10082c28203050c001807d02020ecc03d83b90586004c0008149034e069470541a7893245820d2ce1f12a6000c02e8c5902d624148d1808b030f386c2478e1482d71a840fd829f1bc904061d9800300f60ee403e82c300ba00040a181490202387c70a8e0b1bca386c6ed848f24ad040624c810082931bc435987730eb5050e001807b00fa382c6f28e1b1bb637dc70c8033092a49640b58e1f117e43548d9813f90da388a09dc7f710b90406271889e8187068414180e2814b04f40498002813713a488940858be60ee41d982cd0bee16b46f08df51bf237fc700859b053e46d2035c19f0342197c330802e80ab17cc2fb85b507660ee41618e191bca385c7058e1f1c46375414f85a319e900ee358875a800300ec0008e3b0136374c2508e35095638f434c846f00aa01ac4a340558076000471d809b1ba6128471a84ab1c7a021471780551c1219ec022846f033e10cc91685731be601240bd8193060e389c41b894e8137026c71a80851c5e01547048045007611bc6fe8b1b0076026c71a846f117e3c041aa91d11c8a1a7c4368e3e8137021471780551c12011401d846f014a0234052809b1be6015470480011c7600ec24f8e3d010a38bc33d8045039210642378dbf033e06640ce88c118d244bc2198f0303ba002c2b986050aea0c1c1e2817b125e004c6ef864504be032426380c3022e0bd40808de902862b446fe81a5034e2372081c5c5170d040609d911c814b026c6f98423000238ec02e806300be38346f48671223a013c09d86448137015470480011c7600ec24f8e3d010a38bc33d804508de48b4185895100ba) (ReplayFast.packedGroup 6 0x213c3d687d710b6175c2ea860719fe363c07b85270a1d05c60b8889a83f343540fc417194ee2f2c70f817119e93d961e18b831de7439c60d417182e2071a71bc3b507560ee47174df78a4e049a0b8c807108220ec320817107ea079c7228e3710be02ac2588df7096539161da83ab065920fe085802e8c2f079c055824282e3185c5278807108219041fa80ab107e086c0b882570e6638dc42f84b309c612c271bc10d04020b320b8c21b04ae201c420883b0c82498c37d8f6b0bea17ac71b81710b2133d66f481c694ef29dc44d4ac985fa1eaa53bcbcb1c3e21b453b86dd8dba3bca53bcbcb1c3e21b43ab87590c2e30d455a8a77158f1ba44274a7787861eb43e38a770e0a216452789f50cce22ec54c8a7987b6100253bca7714f2199a55ac495038d298e5638ac90ccd1b4e3828cc28c2f39147b2889b07a2298c55a87290e321bf41e186170da6201c00785f311c2389c200893b218e21643d6884e956b1ca438c864107ea06743178de9220a2104403821b0842282c2738dfa94c7298c1e18f8f049e31c430b86d3100e003c2f988e11c4e100449d90c7109e29b63d687d710b6181c612461794da0fd430b800f10763e72536ca6d19ea188c55a4f9d87a20fd4764821b076e073419646178be6185c67a8ec89f1f093c638864107a20fd40ce8de9220a2104403821b084243dc6fd4f7381de049a7b2ce451eca226c7b9864b0d0e19f47c74f9990ba3e4e5a589f49f1f19042ad8dfa9ee739147b2889b0e5a195437981c70c8206743178de9107621042ad8dfb1ed635ac7b6c1df0661190640486409ecb0b3c7b24e3787ea37a442088071012086c37d84c10ab638dc017810d21d53dae2ad8dfb1c6e114267ac3c3156a33d45364f65849e10661e884189eb70bec0174a6383da1b743ea8a629e773d9449f4e459c8a093c1e883f51e761ca40f6828d05663bb279dc7570eb20fd48fe8a531d9139163ab875907ea226c4368e450e5a1a1433e884e9c8b1ce41678e449de71f544274eeda1d6071a764c3d121ca441417e86669c8b093c1e883c324860a3409781cd03da439417e8667156a2b2455885270975390e307843715161632720c9b907ca494a0d5c2a1068606aa71fc0b9016213ca71ec609181d378e40d8de29c77080408682c69c6f37ec009804d10be12ca71ac8d71281096e25e84bf04b51e9600785fb0d6e1e942d388209c63014c25a4e239c4630da717d10523920eea713c3df07b6316a711c30f18493886028917c9c370f7470d4e1f870e2f2a70ed0c711ce2e7263acc7522ca43d270dc3db19c125ae1fa896a9c2f0bf41dd4e0d887a1f7c3484e0b8c9e192c41049b794120cca47ac9b711e9380e1dd910504a6199a67bce0319ee03d46254e0983da0a3a701c0f301ee3202700c251022537fe029845083b326a489781d89bfb01cc10c4dfb896a12b403b885e9bf310dc2784df78872156a6fac0b704b537ce07a8623036137b60f5828e9bd318bc1fb88769bcb1d643334de3902a199a6f0c7390ed5377e05582409bbb032428d92149bb7159c2c649e58e1227926ebc0c90249375612992629ba70f6c87d4dbf8eaa1b9c16d87969b7b18840d84d4b87be06c267ac0f5218531c63ab9262939b0f0c47389cd13ea0e745a5c8bb08012cc61f783ba96530b8c0ef843306552c6e12986fa95eb1b9c4c44aa7830618840d74aa3859e440a545c5f509e129d6381927894e310dc535c1770b25298e21c8690941f10dc2c94a09876a0a4a503c31d0525203e402880f0ccd2796064826c93b70a9c4d8c9131271268e17c91e293130b8c055895b83be090a3a9c3d105aa07b4127828c8e9f1d3c3a9866691a301a4468495587864ab24a9c48b233d026e33c809a8c8f1a04323494f87e24a1a165c0970595251e01a92c4920b0b9c72148f987a23e3a429c06f24491bbe42986ee91bb214c4c44645859e19122bec0710af9001e33e80069163181c8ed482d891a47a23c3c3c321c51dee87d8ef6864320ac7c941a98d1206a20b5c32102d5052634581488ce3108c338470f89524602235c07d08d519be02c8f5a8c8b0fd43ac8203222118fe300852d0c65181692782688aeb0814039823c8ac727d429dc8bb1259141e1e981770fba0cba27fc1ff22e5131e1e083fa892b0fbc17c837706b6202c44d426583620994093436d87da0db223dc7d7214d11663a38632889f0fbc1ab4433876a0ea420cc1df0519104616282c901623bb219cc3d112b63e3a187c3c312290c2e2cd8f04853b14c4092427fa4c6086e403921084330fdc87541fd87b6091c1fd83a506720a820d4c051051207c20d3c4db09d617ea0ccc685001905ae0ad8fc08293015c8dc413f8952086a080c0450cf610ca061c19f03420862052c685238d026e18981dc8117004c4de4085886e12d2011c00b0002013c061400b8016008c6e3405580aa38c42428e2880ab11cc23c8e2a8047029409f8001004611bc02a800322260404277809a80ab0264011c023012e000a011c13f0002022c47e802314c601dc03a8073010a38b435486ab00a9021604280008047000409f88fd0202008c0a484230ce2065411d414980020404716809a8047000409f80232226068407187290dd622140ce8883038d0216080809a80ab0154042413f8026011c001410183420a24071409b9c0a))) (q (ReplayFast.packedGroup 6 0x184c15581c7226e0eec122825723be0f4c808886b253e1d648098de90ebe1aac80742ab823647f41e983f522ba0eec1558eeca3bf1bf4430826b03aa0cb28d9cb9d0236303c29880c9024a46cc0e3515d85f60bf41da8a53217e0f4c1fa811b23fa441430991df10c21c5439292190cce0cc41018173242245728efc61323c544de3178a0b07a60fd488283b505fa1ae48ef8715226d477e17d83b507a621ac638831f23bd1ae61fa8759058a1ae46f4521985f60bf41da91fd03ca08440e3921187ea18bc5058667107e1d6416651e387a621ac8fe83b505f60c7c63881c723bf0f4c1fa91050c5e282c94f8759040637a416686ab107e028411f51c59fba38441fa889b0236294c52791fd21ca0bf416786450866386e38b87270ccd38467ee91e3070e226c1e9811b05de386c61a8c3717be2ed45ce83690782091c8e28e0f1c26384449c81c7122624c41fb82f123be0eea907c7dd141d478e7ee8e1b0236226c61a8c3717be2ed41b48403127224fc48988d5220e071c0ef83d123be478c607853123d20a4c8fac0bd23d7387409251e98dfa46e43b451e387ee1cac14980bd21d603bc60d85270249477e1fb824521d603bc8edd1b9054d475e1498861066147261d88292a38f125461c51c5898e2e727eec49510f630e224ac387092929b61ef8df2892b21545368fdd1de612545c14ef387863bca55ad0bf229929b67ee8a6d07862ad45ef83db080224e449d90bf218e30d460d87051be6294c527885d10b22e0c30387ad184a461419a883f04312ad655a8b9ca34b11842d8519f899e43f62f485f509f13f76536811b1fba43f28c2c17705f6401a87eca6d023621541838029038e220461b8c0105b60f0c5ef83db080224fc46a83691836148487e914f9c3a049a87ec081201a46143c788bd201e120c80550e38432071a7d1c1d31eb5316e268904a956b316c08d88551f462ad41ed8bde9f470f0c200893b218e316c08d885514da30d453a8c0f038e294c1fa83d1033a439488282fd21c6388e3ac87571326199a675c5e7229d316e536875505aa0fd488881cf21ee093c4b5811b11020f4467583df07b6388c62d8a99033a37a441f90e50d7207ac17e91ef0519388e8fe88e099d70f0c200893b218e388c0bb8cea9f3b094c1dd4e3587a207b43ea832c8357066c85f8913035624c270fce35024d38361e18fda99d70f4417181df1f4529b6536919f119e18bc1fb91a521fa046c53682ef10aa0c1c0148ceb176909fe13f8de899ff1c14123826a99d72f7c600811b0aba306c290900d186a1d0c7c0833d136129b6536811b1c1a0be44a78e1e94db233c31783f7234a0fdc317811b21fa471467f87391c3621541838029078629b46848ceb0a6e100449f88d5220e049c3b580810d7a3e728e2c3f70c5e4712536c3f70c5e067470d83d121fa046c42a83070052471c39c8cff14da24b449c893f1226235488382a7048a30d46008c1b077614dc858831d024e1af490c4a6da1fa4724496893b218e0f0c5368f6ca3a314dc60051c990aa226a8e3c3f70c5e43f48e2c8551bd23dac44d88411076077c11f818f066146e63a18c1a93630f7415489b1125946d649d8400a36718bc8d2c0ef0371458e0f687d5066143f68b190fd233f0be44a7919f1c3f3e3c1e18401176a24e485f8e1ea33f0be422781f3043203bc5da8617173943f68b1811b119e38361e882f91c19243e87e88ec91af049446b890ea2c7046c42a83070052458c70d83c3080224fc46a893b218e220471181771802306c290919d824e02040cb5185a01a1e3c1204fa386560cc421987ad1f4546061fd90c1035d387e5c18e1f185945ce2ea81b117054596122828ca2c7306c07b8bb4a2c30f940d850f7833e0bec87250e3833a0fdc87282fb1bd2226c41d90a711be20fe086883ea14f07ac0b983309f3b077c11f4f7991ce19b46ee4e1f81e60f946de4e0d87e2067422783bb043209440b8c079022500a670f8bcb02e23e740148e0c9c3b03bc10c4e0d91022bd47064ca5994a30da706ce1b0786100449d90c71c3a438a661c7ad14e132961b48bde92af150c4ab498983d644924b1c7ad10b50a6e8098e0f1fca0a6c4984781886e4a8a3bac963128100a601481c68c2f0f744968247250224e2014c2f9089e0fc41ad881b043201e43738989102a073c317819d129e2204089885f004a00a405b80b90162185c61b8775139a303c2a192b309ea498c8534775994a24b449d90c71c3a0c3c6618cc90a86273a30bc6e70e9a3de430b81e70eea1e0470684ad0ae210e430a85faa14f10e46f14f9da14e3e740b88e1f21ee2f2a8aecb83229b37cc60d50f787862bd45ce89cd17be0f6c200893b218e438e7118c0f02ee29c421b860f0a86249c3d685f510b21bf427850df876a0b12853ce1f1fba2f2a7efc60f1bf13f767ea81c69fb742fc4eb4fd585f207fc2274fcd886e13d27d2d0c103613e8e37e88589f3b22040b84ddd8c121c246ee417182e2226a7c7c3dd07be312a67ac6f1051929de1e883b5063a0a2a0b8c1711c3e2f2c53b8cf510e221bc420880b1f3a0bbc0558f8f04813e7667a880b10e221bc42081df015608fc7c7c1c71ed7262c03c82189b1f192c8fa4a779796387c0b88a7699ff13ec0dc4a7790ea21b449586e907861ce461a8e1b080224e465e893b218e) (q (ReplayFast.packedGroup 6 0x24e449d893f1242431c883885d10b2176c3de87b3126249e41248bb514a229343178c1b0a4e1da43b687390d2a003c320920b0fda30b447f8349069606140fd461797e22e741c0880b04324a241ae80ef176a07cc30b530385660bba980c5690ace0c1297fc3db098d179615c85e4a5fb1e7c3f186db0d1a08ea84fc7ed213d25ee342897aa5f7082c16152f985fe0eea97bc0e101b200bc3fc82ff200d0aa60ea8316854b0aa41ce82a4a5eb1a0c1474fcd8a863f3210dc8411076086c2208690a5534aa44cd47d38fa61f146f251c3878e21648e183169003200410d83050882056c2c94aa787c62a9a979c64b0fc54bc61228290a123060c310834b212206ba977c3fb21e60c5a976c01b17954bae33f87e2a5d3091449852e78fa6199a972c02700320392971c42708421632970c051009e0caa96fc3c104d537963ab8de4a46b0f04136401b803648d27eac3871fa93f768b78fdd1b09006e43f801aa5bb0f4c3ee861110d505e62218179124d1c7e30784f90bea165200dd23500360b5c38f52db8e12361296cc45f09654b5e1ed83faa5ab098442c52d38d0619fc19841998332306a38fd235070a1c7a862c2c5058e095486252bd8cba195441052918aca4a0e21b8926a497157422a9026a30f37a488cc83b113524960e881cf058923ae16482c500f242e238fd23518722214444871f05f20f2c61b88eb0f5a1ed41978177184923ae92583c90e3e0be400d83e9079630d43828a4f14a6002c42c83bb13e2091412a890d04d60754195817302da4a0a38fc1bd0e3d20ce2b2860f086e163238fcc3911122e0c925871f0e7230d460d852722311c7e00d83e9079622245c18bdf07c6221461b924b079230d4382800b25a61c7c0778833048a0ed495e9187252120ce00583e300360eec16282f103e6306c29392cb11d223b447590c7220e249442c876d106620941a452d3a49630d438283c90f5a4b4642c89e9217e4b2c60d52cf8d863002966c6550e5d4b2e1f18df28e3f0f2c1f4871f05920b1c95083b5065e05cc0b6820114a600ba916c04f00a20cc28a3c60f228d179605b85e49d7f48b475f811d02423b52964c6bd0ed94a4e0ea9292a58f15b42fd52c58782100295fc1f306ad4af60cd83c910a2217442c85d50f5a06c4474913f114e0bc4948481187de2042956ccf70236045420b8f0ea2130fbc8844b3185f22cc2951c2471c81375e28d8dd6a5230cb41dd81d5048a09aa946c3c912294a1e11d824300ea1fc212dc25b0775494678c82671e0d006e91a81bd111230d45da801b173a091c5c18cf724a13bb60b98eec84d3091c134528190160d6a93cc24710a22f7c1f08930a4db183c27852678d861db292acc3524a3306c720c7431c810ac6158808ca497006c5ce522f9bea0eea388c74d0e213c162f3858e88131aa492a440781ee04920b8c24f059e0a3200dd23510fe006a024c45111a6014c145401b8092006c1f483f3119d006e0b88bf10092101c02483e707620ebc1e8811b08123c1492581df21ea23e4146832b0d0a077c3c5922f0e3213a4277818f048612bc35787f10dd61f1c00d524b80920f9c782840907620ebc1e8811b03be43d4146832b0e4648be909801d0fe2063c35782429e0b102402483af07a23c12912c56b10061f1c5644f0583be48bc11c4409881201226fbc64111350c2e6f48843113501260249234833303d46fb4049870a0124185811b037a0b4412783d103be0a3437e800b040243d452990b921ca237c17e819920220cc433e818f048501261c2804888eb11d474e4efb85f20d5a185c387061531d629884d4861748d4925804903be06f418582f9040a23e41e882f90656294c0b9817702da0d6c7d4894505190c2e0ef878b0616090c35787f100f231d2437c82110de3d5263ac1df07a2046c67b8b8317be31d447c832b24a2211c0bb8c370fc21e7c2d88c2d03061fcc7824c75802600741da82fd086643d433e80e50e32006a185c78b0236489403a8c7519ee2e0c5ef85b1185a060c1858efa92ef25dc42b4ebf9c9e3afc0918f14a4a30f44928522d9c9e392408f8e7e8093492c0ef8239047601240ef83d1012e02ac0c7832b0662074c1da82fb0866211c33f90f50f061bac32c86552459495e3688666a4ab1aac43b5253868a3dea90cc1bd022901260ef83d10092011c90c525183da19fc196524f8ae217ea18ec31d077549360b18196a4970b7c91ac17117e148be0c7832a88bb1d0c22e522d805e036439646c988de1b22912c07522a105c61fc8170a0230fd4808521b87e643923a9c71d0ea52046408835aa43343d41da832aa423274c3e14f6b8c5e0fdc7b551e38786216a8efc81d10ed471e1e08b9ca38b0e541fd47118e22498a8d9c7d722bb05dc1984a0987a22824195513783be0b8c14750138eb2003a808c7590eae3b220b8d1c710f205c2807c723051d38462938e109fbb146c6cf407380e6065a708cdf301ea243a24ac76102490aae2638dc3252106ae85f80f30356177c0d84171892a0aac0b88c3906ee0be41e9811b038e0fb40ce844f07760ad410c41718556471c08d81c707e20ddc17c83d30236067422783bb043202dc0b842ab870e3f7470891c5194a0aaa776c1e506610aae44d83d307ea046c8fe8403220a24e449d893f227e235461a8a5317be2e741ed83c12366) (ReplayFast.packedGroup 6 0x754149824504a60a9c47d87391bd21fb440c899b185a05fc2e082b0956b2f2c5f883bf176a0f7496883fb1272244c1fb819d043203bc4d78bb51bae0eec12291da862f2fc400d8bcb077e2ed41ee92d107f624ec87889391226294c1fb811b10f230dc55a837f043226c4077881d074630b418b85bb18490c5e1fb819d220a3bdc10c8611062e21aa55ac879186e2ed4529837f156a26c4612881d0b7630b27b2c0b909853bde38b87271bc50c5e3d688610fb20c5c18c81d502c63bda4d8c21901de26c277bc86d1bc6094c37d8293017206640cb43a387460bc495f82a09baf3f0467bc025003e044a55ac219135e1cac1fb819d220a1f644f7835d040a08448a549ef90da37546f149b19bd24bf41ae491f901246f210dc1ab0236086c0e347fb901621da10dc01105c606ac00d8a5317962ed45f88c39186a0f0c1ee8401127624fc8639107116229d46128c0f0ff63dac5ef889b043637a439c838f123e213c35e86e923a21daa48fc38f17e2006c5e5836505e60f0c200893b218e24fc46a90f1127221443d6884710b617842ed81d5126208fc12280ab2386300429b91f48ff730e45f882e3176a226c1c0880b1bd21ce410c835d01de07cc4d8426f931a1fea10dc3f7033a4414317883b10020eec7ce827304de086a400c60f2602200425e85fa923710dc2ae41ab90fe00440d581bd079a006c442891f179630dc61c8bdf17061edc179836707c62ad448d42039326080a48dc3c7123627a418b8dd71ded247e1bd8def259d06ae43f81aa874b45e42c841ab87d600441e6801b05be22148218bcb176a30dc61c8bdf0f6e21441e383e105e60d9c0de8b8319ee066c4448c3513de02f462c891f048a06ac1d289e911de3d924f7d3051705247e1e3910b0522247c37e89ef1ded36b63dd8daca3731e8c3f150438022006c4448bcb176a30e461a83c72086303c8dc8e46a0874c1c9568bb5037a2e0c67b801b110a30dc4448a4f14a6410c1229254a60f2ed40de8b8307ca222461a80bd260b384460d504385be31641e6888507d60eec14883010e521c643f1811b1bc6045482188291e39410e08d8cf720854ab61bd81bd25594bf60f98739054943e640e91bc9c3b03841454d658f5215b41824d159aca345487c8d109acb359487c8e1c9acb35941b38d2ca5df0c041ac52ed85e60c5a967c2cf03fe0fb488852c98ade1eaa1a3c2f3068d499e05586ea868f0d941a34203849e080c15f86670e32498a8efc303077500b6331802d060945b6012801701c9375e37e81d502e11cfe25e88fa8bc30bcc1b292ee8bbf0f1c53a44fb83c2028412143158972146c28742a983c203841474199808e03920c2c2ff06b502fe1b583fe80232e7408d82a9038e0aa45f8801b1796004414b818510f64b4443c8c35186e45b460d852700362f2c5ef82f317e20f6c201893f220e235449d90f11272248465e83c514a2293410c80ef1bae04940938c0f018a02fc040800909f6266c1a4819903e6177c2f08315126205541319267056113ee0408bdf05e618bc5288a4d0fda1fcc6f48c2d0e7213ec8de876b062a309436181650561066617983db14a229344cd834903e60c540aa8117033223fc288873f03f50c561e28319062a1eb43dd826723be30943b68191141e4b3a8b6c2a917e2061400d8bcb00224b44201893f220e235449d90f110f630d45278a531836149c8f5916d0c2607fc31783f3078a0dfc0dc84ff251203bc17883a9024e02048ef83170f5a21ac38a87251bc5477e0ea8267259208fa87cc36506d234a20ccc41b033138761b58d369bdf21b49444deb8156065a4eed0f90805236e1b292fe8f73120435389dc8f63069c2c64495808e065a154c87f030900465ce801102360aa40e342ab87e2477a154c185112a004497e41f58f621ee4324401180222e720c4c6e7010905a63d682a88023061443d81bd0346061400d811b05de29345288bcb176a30d45f883c5048e0f7496884c71c3a24e449d82191226248407782a705421ce46f488790fda30dc15580c5017e0dfc5ef82f303ea266c0c8849502aa227400888db231a05a42dd8188892b37ac6f788a685570f7426389391226091c153893f11aa125415552d186d621e461b4e1d97e20f74123801b17960f147078e13098e24e449d891312620bcc5ef8e1d25d945ce0098112921b0fbc07648aba1822a9a0c2c1851871066603888ab0af906160c28199111224327b2d173132124367b28bf0833306145c1890d030a4c1400d8bcb170606645ef8b9d186a1c141e38885186e1edc968514d8dd20902779c8b1184906665ce8199121b3bcc5f84199986a07fc382801b17960f1c16b837b110a30dc3db885913d227c485f88d5121a45341ce826b03aa08e404081988f431e841b65305973a4bf65c18bb519ee091c92a50dfa51213fc43690de8f430ed427f4185987206f400d8851030a2f2c5ce8bf1078e220461b836b0f6e100c49d90f1218e264477b85db25fa2f7c17983db0f420c5a97ecbf100362f2c61b836b080624e4489893b06fe086407792ed176a0b6c0ff928925fa4052976c24707ba0a8445381f305e2113a93cc2ff09fd185e1ee84c6830b06f49768b9d17e230d43828185186e0dac3db840321c23bda0c2c1bd17e22e7461a870525da0f1c428861717be0bcc1b292d707b6)))) (q (q (ReplayFast.packedGroup 6 0x204c2d74abb8c0617fc6154aab98b6415a552caab0b9217145524aab9556170c55d50dd839e08e2869c3f110ed424634384489bff1a1c6ff5043875e0e9c1994fdd87e2205497747f78c3a1fda7d2c3c107862e8a7c9c8b3035d3d6e0648b7a9eaf0f7c7d24f3b9bc621da77dc2fb02da058277bc0791df53bce301860118f5353e30186011a9d3af68828f5b07752d2695a8b630b922d2271dc6570c961f82711c7ad1c3f0f0c7c991e29a63077c6984e1d861e0f0c87d4e1b8c3a0f7c6fac633116606c26a0cd411ab6170c6a34defa1a606c26e4c6a10e8935062e485c51a8137166e48dc5126136de38489549b5b387c2014d89803e004c0bd47c58f8a4b9a695cf3b0805349e105835c9a4b0b041dd4d23840e090268ec67d222d346e1e190c29a231a343f1470d8e1a36b4695470d8f6e1c3214ac38103fe0a541b64cd18d1207c2566c66f03e21a24278415787b6055a55ac01522e527be00a8013022127865058f5693630c141dd499b8476499c11c41e5870e0794050823892d71e9c182491b87c6424247ac19b1705201e308858c900343844f047a38c5a46f2386c7b51a451b4e37a8df484070efc101899a8bc30efc18c43598e0a1e1a1a4c69b0d421d9a1a3c3bf08010c361e1885c8613091c1e288a6853b23a487883188357431c53a40c1a27e229c186826a805b091c1e48851227e229c1848cfe805300a46c48cd50e0e36da014c0290e061b4a014d2db19a100460d5811b038e030400881ab00520d1c16783f500360d2468a8bf106b200b443d87551a5634e46f491110fda080e0f9817e805b006c08d8349049e0fd40ce802d068e0a74167889b07aa0eec101886d0bc2156c7ee903b04320afc7c08bdf068a3faa101c19d049e0fd41ea83bb0c8a0b3c6f4896b22221e9c0858203060a005c0728e1b220517861ea89af13261e8c6f24349a59e0dfc6f7434790f230e2014c0c100220b3c1fa81ab10aa2fc4014889b0eaa37a496791110fda07cc00d8d1517960f0c5ef817f85e60f6c96b92a7069100a600881ab01820d1c436888117e22154167801b02360e3c944817f1a3a349c0148d110a4e1574806903b06823e020bfca53068e21b41c792890e7222045f883c310aa006c5278c3517be0d941ed8e4707fe303c49d817f218e3bca1a3c88117e2215416786451bee38ec42f834710aa006c08d8d1d1a4e00a469285272496346a1a3c2cf07ea44440f986451c7621544408df710be4b3c1858bf107862f7c6168365068e167480543a383c238720bfc64507ea0e8c3ab886d0fa605fc3338567219611a418190eb02ea20fa1d1c38f07462204317819d059e37a44b591871c762104085880109f61fe4803802e87470b3c1fa81ff259e202c1c0827924560c047114359877e2f2a158c36521a50a7688283d5159900b6567802d07aa0eea0bfc2cf02fd0a6e0ff824d86fe113a0bfc1e30dbe0e3c11d82bf043103060d5811b038e004406083d5187221440d58bf1176a0f7400d8bcb149e294c1de83a7075209744968939127643c486388b1184a05fc3ae82e3110230dc1b587870f6e264437e85db0c1238f4126829b17bd09361ee82f30bc224c418c8675049a010438688f51df10a6e1bf910925ee0a6c403417f802206ac0bf80c084ff02e4063427987020d620bfc3bd176a0f5461c8bf1125a24ec8638c3514ea303c44d801b179624fc88388d5149e294c1c7829d1ed62f7c1b28279056205fa13cc38f149e294c1d582790502306c29383a304fe08fa403c37f13de0d6a13fc6bd0dbe1dac39c827e874702048a742b1875621b44038841250e078c143827e853b0e9c1d492808537078c147415786ca4aa2063c60f09f2246c27b40c18356046c0e380110356030414d887b186a0ac4607853117e2006c5e592d1176a0efc1ee8401127e235449c8cbd149e294c08d83a31ed60864077829d024e031c60d855b0e8612e418a8feb0a1a187c0ab43a387ee0efc1ee8401127e235449c891306fe47ac7098e0f043226c405e80ef1dee0a441d192e885630a6c5da872b10f630d45f8801b17960efc1ee8401127e235449c8913183603dc3a18527054e47d4978429b97e22ed400d8bcb077e0f74200893b218e30e414d8c0f1c7a29d44c88c35110230da14dc01b17962fc45da83bf07ba100449d90c7187222c461288511272293c529811b0536226c61b872306d61edc4c885db183603dc1588ab517bd0ac639182b106fe27bc78781e30db63af48a5429b877e2ed41ee84011276431c4588c251272294c1c790431ed62f7c179836505361fb40bf504390160ac26ebc6db24ad2ad617985e1126207548b2499b86d6100449e88b50bc24a4c41c429b9c26437414d4317871e1b9412042b186fe06741fb91051bd20d741ad8205076a0c0497b82910e52003210dc28b0de21a24396417f9fca494c80b40c18356046c06081c682cb26bc395886d1032375447d40c18436004417181ab0036046c5268a5117962ed45f88c3507ba4b441df83fb127624fc87888d5062e2f7c1798ab5181e14c443c8c37043203bc14e8127017a031c060800902fe30943dd831902ca171c158417f97962f7c1df83dd25a20fec10c80ef05c630d449f91070c2205fc8f4886a82ff0efc1ee92d107f624e4490891314a2293452983f7033a44143d688610bc2) (q (ReplayFast.packedGroup 6 0x1d140c78f4a84df01540a7842308424d3a0a6c055029e11bc32c8651084610844fb9065046e4124547814d0dd6497c1178223108241b41378ff520de0c4419f82790a662a3454a8a98829b108402a8423029e27dc11b90490eee41ac111818f1fea3e5c7a586391b91015623984852686053402a848b08e6053c2378423029640a43c7855c829b12142458473029e11bc2118421046a38b48408425029a178a54dc14f031e18e2531c42308422ae47828abe9417108c2108acb1586170c7828abc93ef108c21089f720ce124483249f788fe11e48384663857e044a0ecc66b06d20d940ec894a8cbf052c0a7448f8d424922213c4250ab909be211842113ee00120c6c26f1205053e2108423029e201c505846f0cbe19643288481091a123c3758823031a4c64420925f20de41b45318a9b156e109c971872d0cc641a2531c79b091a120421184210b7a170c4df8ff5042e3f3c01b867924c20c44908418d8842108c0a7880708de194432c818d091f1084211814f091e1e3c403c481092e1234833414f891e053c3c78806948b18ac2fd480788461084522867788e611fc74b44278f9e109a0a7c677029e108c237865908e6122c92f8e9e8cc7197c32c86510cc6298c5588703159d19de0a78a0b0cbe196432884230cc619dc2cc84730b7a2adc53192e3084e2ac43968acf0e063a82213c421084e201a54ad2db22a519de0a78a0b0cbe19442118421084e11cc33b8ab725c61634308872d155a3a8233bc6510cb211bc211814f08e6122c74f86eb1d4a108421386770b1a179c42085aa8cef194432c846f0846053c239848b1d3e1bac2bb838f24463a3454a867715822a7a33bc823084611cc2458e9f08420d944208ea70f360cfc33b8e73042e39a2560c46f19bd2ade55b8abf0b722ae2556caad15821c0c5624cdf891e282c0e0855c829f10840a78e7a953718ac66f414f88de123c505814f0ab9282e210848f141611cc2408dcb084929167498a3b89163a7a505c48f0846282c6e684249417123c21084231476109231cc421084e16f42dc8a532336291231ac61d07c63e4a212c425084e18d202ac4230842282c31e80548c6b18e431a85fa951f108c2128421084e38ac289863b0c6e01542fd4279951e2a6c96d82f904f14d3e11a9018a687123c211842120ca122c8408235204d123e9a1842308424d3a23ac48f08e94d3e9a78e9308f23a529a7c48508e63a729a1c48d26854d3617c83d1231d4cb61f2932ca6970b54921534985c2077c1474cdf8846109c66f52e38c1e4b8a9a3c42308421ba405584b09c5718f42108e2b141718dc31d8a0aa68b18b42d6534388461084249848120c938c62fa926c808f011c71849d38de21bd416446778cf201144e98676a68304740434f058aca3c147aa533f8fba42b299ec3c90e0a180c42e533b90761a14430917aa673013486c507f8b1e41fc2c853378d6e26ca99ac45f0b55362e2978d8a925320bc494494b8cd61d7c362453f899219cc4a5853ea667435c01d53318d1649925b5c52d0e0604ea3e1c7c316d61c245a947c38e0e1c145ab46b58d521ad411e46778aee19dc3e1532f907a45ea996c53901e64c9a995c3df0c3a22a2951c0ff25454ca61e4870502754c9e30e86031be93cee1f68f3aa64b03d42928e1aa6470da496b532187a243947ce875a8b5316a44e0531f897a13da4e9c9d303b94c7634f90d0a6370c4483b5319a092123474652bf9cf611cc73e4e699cd211cc73545eb8bea17ac2c652af8bce1632956c60f0b19271e0229261138e10d23bdc3bf0e0a1dea932c60b219926de1e881df136d45ae957916b0e5942b617c837724c927f61e18705215a4b1239fd2bf0e7e21e4575473f8e7e2b6c43f92be8e7f0fe42ff8ae3257e27e44fe92ad0bfa18c40e3819d0c5e17242df8add15ca10dc2b28ca70b1a17ec40c873ea62f1ab48c953158a462b82989c71524c54c462df8aeaa61f1c943ec886aa5930efc05f49d981fe2762720c0ff1c81483e0bb920ea4f30dfc93c4eed870e3bb2803c16f200d31c612b8c709c7b180c71e409b8082026a1dcc30325910eb61dc800b0dfa0eb41484917806e00120fec91703f9104649284108c0b0f143024933878624ca7d9c3d11f6504ee301813aa61b10fc8c2802ea617067c8ef53098ac6239a983c68109364882982c3c910b54c064738b90a3670e2c8d94ab78b7a170c55b410382062dfa0b0c16d02c14aa634092a8a2c303cc8b052fd803a004c0714f939f2618ca6ffc4ef1bfd4bde12c86faa5e317d42f58590a5d30f4c43552e7a01a39fc7f5903b137e40e296dc3af074e0cb2968c74708054a9e0e692a693130f44146898905214afe3018aeca56b180c60352ad8c022b7a884c2fd22112cc60ce8b30a553014c91052a783a20a32949c4cf09e94a1e37e800a82c315b40b05267975617245dc52578da21fc292ac6812441494e86092c4a4970f045d0523f87ce0fa43c5522b8c0217fc60551f587a64a7c43551eb8c2613c286ec1cd247d35860e690dc835b187445281ac9a87350c2e48d609aef35dc2e48db281bb037401751e987e20d5a0b0c2fb02c1476e5f791d18b7e2fd28e1cb87230f16fc5c0517387be10028b2c04d0899453e3ef832ca217180c3008c14a2131f34865410f802a004c0874e0387a2380a875c56b18b7) (ReplayFast.packedGroup 6 0x24f621b85ea8687097c1c3834291cb180c70f483987ee44121a1c0031456296412f834306c620e45138a1b149e4bfc5338939217e4b2c51e48b5944e288c5278a470bc6299a41cc1cf039a097c0018195047a1af40c8811b231e0d8c0e881d30c62071c201893d116a0fdc31783bb07ae20e447285bf148d2396308865b039e00840e68f550aca26f4960858e9073288c32981cf0cca1f9c52087bb1fde3e247a28e8710720d142cf85c923810d0e1bf825e80871984329804284bf35844729287169a286c52c83c1039e073491e8a2707b60da47bd84c71c1e384c7dd8fe51d9e0d0c49c825f12614a1e0018a2a9fe324e49624f9583063e52472c8e51082073c1ae8a271ecf4a1c7f88f671ef53fc61a28ff11fc94a1e80b8ff11f1537e61e487050a6604ea001c3eb0005103e7858f1d068a3bd2206c5431bf1000e206840f03a200840e983bb000648f600c8027027a038a206c40d03a2074c1dd81c1231d47a652f87b714b110362068d60a31f0064010802701c6000a7a7c1d103a60f34953928707753d3639583d5254d2a46274828a9513297c3828a1a9403029c6b0488f838627e40e2888f145628045334a8786ca100a500c3df14020d1a533c1bf142d280649c90bf1be628f2447c1c3111e280454881c5037e2a1c5338a891e9703d43118d1a9cb74a0c4de438187022b1a72cce591cb63d3c2448f4a9cb711dc23e8f4c9cb3396c72c84711cb9449e50d80c9146d3d5e0e28a2a923f18ac48f4b4d839e074c8f44b479eae100a585c5191e612c1e05081e104712c0e3aa887694ef1f7491e47c388662d342918b46886714d4299851d16b510663e18b03160e1c0c585428985120f2c1db8419231d0a662f985f70b550a261f490e508660fa41e58419224e0a24198824f1c2e1a14975829914ee06f4156429981620a24198868510c2093c3788771053201cc75e52eb8592003416148d9824e236431952e18a4a14bc6044a778b4a01e45584419849e0f2c1f4841914ee0eb41dd4419849e4b8420c52e38cee3a4a970d2e10cfa063c4ad52e187d21bf4005824f009e43dc959cf6d08214ac6333901d0d5212b2492c2c9124a20fa94fc01d0026039244fc943113e46ca8b0c17724c93f6e1ef8fdb22c1187e30f852108ab115428852819e6a16747a0425784ae4c4a924c7091f31491e86089b8a42b19fc48551f5916610128f7c56d0b5d46b640c88130ccd448630e91609f330f0c7cc4a4b849e292a88ac24f15720b4c525c2c32206292c14550fba17e26e24ecc9d9137109ee01b806304f648e213bc277050e0eea7f8c341067a3fc27b3cf8b067e3d9a837c5190975028e0518099005d198e03c86629ee300e424480631ee141ae03d89dea03b1bc4359866680bf017c0199340a02313d433780049feb0f0c8b94fcf8c4e083a7d4c79f1076208279dc6f3016a130a02ac0551e753e8e02a930c9c0701547014f9780aa47d27c9c0551f453af602a8ebc8f8b01543e2416580aa05926f2c0551bc91f4e02a87d2907f015441f4f6d80aa4042764c0551d9138be02a8e2e9c6f015471b4de380aa378a208c0550821003602a800c9ebf01548f7474f80aa1d3a407c055101d1fe602a87f88d9f01543674f0580aa4aca753c055253d035602a80d49ce701547d448fb80aa23ea333c0550ccd00be02a802e9cd3106c98e4e2d937a19542614e2ba242004c9394e2985ba0b1a321c0770c85375e026844a9b9b22ec6e5c36525ad372641d873722f2163a6a6c0551ac2375a66fc84725d52b3e33e87830e5d2b2e032848123592b16184893a909321243f144058a4a1012561c539115122de02a8291051a02c445b4a5d80aa0fb412782f911c243dc0d083ad25c200bc77b92fa94a70fac4be40dd80aa035c06e4a4b80aa1a2400640c380aa030c0014a0b80aa3f746f24279973a1c1c61a4055941609e4529805514ba292a560c62b0b592afe1df932a957b0ddc9234a5d8b7e297255cc24f05a60b2255bc61111352ac61f482d122212ab620b841504852a7e1339034826f04dc096800295370f7c9624a9985be256a0a6c2d102992a561e18a74951f0e049444a6b8c0629aa0d5c1ab1275120e2418e948ca30e0c3284a8d87f2456232fc3f50cbd29ae1e1932a94c7444484f800e946b0f742004a0b8c564ac24fbc5170c65269685f8aa692871f5c53547938f2615723c4c36b0f6e0f0c4c8839b934a27d41cd89428e8b146490a46c586d6100a32fc755059119668708a728ca30be41f892808c731ed421245e385e60d9c3f9891a884b0f0c88a4423878e43ec45844218c22163a1c4c3891ed9099607983e504c9015602a9347146909e621082790dce1092210c4250cb2194421184210c7a220c3758427815612ba212c421084609e431e84ac84f3015451a426f8c4e16b20c9d02b1f7e099c769414f829615720a6c3e91ebd01560a6847900aa064c4fb8421029e08d480d4193829a11fc02a842104de064c3ca901c84df1e3c0c9c46f0cbe25b20a6c42100aa108c714814d084a09bc824814f03260e3c31c8a0b0b92171c531426f88420154211826f20ce05340a788370296109c3ae87890efa41a4835866b0d2a1b144d48279031e44bc7fa8f4b042a35347e7442788de015421084231c52109c0a6427988420154211826f20ce1a6c0a78a9b1f2e))) (q (ReplayFast.packedGroup 6 0x299e17f927a94bf12646564a5982aa03c252ac6a9234d2016402830106b5293e16a910286df12341b74a4782aa0d040c54a41971222c45bf4a37833e03541d64a3187da093c161820b07aa28c406a819f25f128c61ea83ed049e0eb48ab9114944718ac87c4a1b877e275a50aca9f1da905fe1df817e881b183c2064677833a486a243c4810ced11d6243847492971a544a5440785ce101a509c76f1a39283631691ee940b0fd458149378c1624da4f2c3d3267d258e309930e927b19fc997490f876238da26fc4df1e75236e38c8dd4912f1284736420386d2080a060c3c5018107f64a081fc82ff0d940bf4157877e055a447c3c913c921a61e48cfe907318ac007825723591ee618087aa8f1b0dac5a347499122071a332c3dd0baa175c287874912e20e545a54661a1f626522f0c3d50e56381a203c0df201d0f3e304830c86870f0450d42b18cf63dc2001cf4f000509361ef82b1154d009e1b282f30bc1008630d88a8803321fc00c83d51072243a00cc11b0032009c071802083a714942034129886e37ea015c1910b1d00860948a2b0252046c43d834310fa47f4010865b0ca6006401588db079e44141de83d310ce219443c81d3080224fc46a8a550a72093433090dd0dd6065c0bd893d018d19860c88a590b9217145208a0f1461093608d80811ee6438a0e9c1cf03a60f6c1268a26879f0fdc1a1c90f0253105c1e740218686105c1a1811b0042009c48783f70c5e06e409482db022504a6487862f07ee21f408d8839025206e41a1823306fe0e3c0ce88db0f1a198432d8665004e4c0c43b84c30ab621a441087c11fca12cc552412990fa046c4878839224e0f4c1fb88db0f1a0d0c32d81cf0042073486e8897111e04a409280ef01da21ec17782970ab6217c76689170f723b9a447c88f0a5e14d43738aa0921f21f446748db90fa293a3c6c18f06860654040887d0f1a449c44b812911b62abc29a80ab1541236e297852b01562aa244bca2311aa24fc43e8a1b082e046c0e781d3038e28ac22788db144d1e360e981cd24511dce3b9878d058d0f3e0e881cd079e0a2c00147918f22187444788971409223e297853915651e464478a7d0f222812447c61d112e1e445408a7f1506223c53d4897942628545018a0d111f0da4968863e8f234484079890e8b2f180c7cc434b8f7a1ecc324433387a20caa196c3830b2d0c661ef89fc80870c640218a6f144e297c19689f910820ccc05390dc86670d2c520838b0666288a196c791149e010c447838b14be29bc51383190696290430383db03a6073470f8f990f5a0cb41e888968f23297c5378a2700860c641a58a410c0e0f6c1e18401128225bc533434b8fda0f6c1e181cd2366223c5118a4f06ca0bcc30183fd127224841a58809148e18640c18a17037622a44fc88810a72295218cc04314de289c1ed8a5f0786073418c91b3111e288c52783650c06258c3d683fd127624fc8639107061a28dc1c7884f0d7a1e443748a5514622a2429982e1059e1dac4fc8a1f0e724cb46f48a1694cf101451e4a37839e0e3c7b34963911e293c3018a23116b0d9431cc3c31ba6216a199c3db06ca108a18cca5f1482181c0218a6f144e0f6c0e981cd06321eb43df8a2307160cb41e88a1b110227f452a431994be29043038a6f144e297c1e1885b13ea22ec53c404394de289c52c836914be0f6c0218e1d1481010e1998a5f14b229bc51383c3039a010c0d18a672646293c49d8603218e178c4c887ad22ba288a021c04314de289c52c836914be0f0c3298665142e18e43f18a2323d20bcc5a68a4f24ca058c18c90f112764c8a31cc043066629645378a2714be07340bb83310f5a358452785650c56297c32d80210c72182472d8a3680870ccc5378a2714b20da432d8665148e20843f980431f2a285a021ca6f144e29641b483330cb619944108a470fe622d40e681d314d205dc19583d11bd2010c0738a8914aa1dfc80b48b58ca619943f18a2323d2418a199ca5f14b229bc51383c306664c8c49d90c7070e288c8f485e3116918e61b48a5f07b60f0c9918f451276499486389628667297c5378639149e180c8e0860314b2289c0e981cd1ac21eb43da8a4102ee0ccc1e88a1b0aca289c1ed8469249228da6b0c3c3231e178a31cca5f0cb6194c01086650c4e18e430386091ac2290451b87e302ee159472dce5b1ea918e65378a2714b20da452f83db238218e43d684248c73458431c8a40a38329bc5138a5914be0f0c5118991231f27d445d93229ac3181c520819124c92d36301865987860dac32c899094df0dfc5a648979512225c52a4a69944e291c5208a5f0cb6194c3328a590fc220841b487f30f6a418a2f1c60323c5097e12f8d6114b1097e534825f0ca6199441185e3070e1f8a41cc19d1071178e12f837f231e29bc12f8a17144e291c1c385e31445463e4118a6904be196c32981cf004219940e6838703221f9c30885650b1e4b0c7f2c62b1ea929a65348a6f868606ec4fc4a69a50e35841a1825f06c60dfc1c3819114b229a45378fe51446289c50b85e3149e291c2e28a410c224332537ca6f1fcb070c4fc4f89a18e49fa534c3df07b629a2537ca6f14be0ffc49d90c7144649fc5274f459482387452f4e13836203bc0a84e0f853e3faa6b0c38f04bd29be1df83c114dd0d0e12f838f0685) (q (ReplayFast.packedGroup 6 0x6243244fa38312434208bc189022d3b5e07b87431f4531d63818c74882f032420b8ed69f471c0c29884bb0ed20e541c890ce924b0fcc0ce872307a2093c16a87532696385c07086cf21ee24927cbc4ad0d6e37ea3d3c7231f9903068638851061a0304799477b87860f741fd893b10a227f438282470ef603062ed80c086a7093c16a83f3033a18bc4408a050eaa1ae41dd91110f4e0d4c4104f958e8619927c9c3dd132a267c48988bb238a0a9a4edc3dd048e276c2634f878c0625044b784051831287e1e48a1e9b3314946cc4f6b9ed630c27b9c3c716d5378e6f1885a9ed726445e44d978c46365a7a7c1ff21bd366629c8d9896071d3c581431b8c461d0c07f89b906362c2a7a3c0170ae1296e3018a5a9593148c9944ab987ca148c07f932694c324e44f483ff106a178a52dc8e714af44e44fb4a5187be494c4dc4a498f5a11a244cc899038d290e1688385051128fe361851f216128e621d929c94431adc5104a3394161e8a516c3371ed63d9a514c7810135289634584489443217c50ec07b043128664068803013527ee1f8881510ed1e062b58ac8883f188c07f8b46883b2074502418994320624528439f814249e404b802e831306243018a6110f206243018a610bfe290c3008a390bfa296c2e485bf146629243c0920f1066058c51287ad073e28b47a3836b144628a496b841ba1e6009a1cfc1890c0621fc5304189831228fa1ccc565086e4a0c257817502de118401780dd097e273a1cbc4370e1906261cb8a570312220452d418987321474519852513f602a428b8a390a260e5c52b85c50312290a1ccc39714ae186c20f841d0c6626544cf88bb073e296c2e285bf148629245118a29111228b41cc9322873f0e5c4408a56872f148c30d841b216a1ce43a18995132e267c5108cbd218e22ec1fa8f4f01de0e5c530887914b617142df8a4314921844511887f14ee28a45168a25077e4c8a1cbc41f083a214499e8935143a0e7c1cb8ab90b4a27ec5618a2c8837148c20d4f718bd613ca45cc2191a3a01ec05c87f902250e6e1e186030736178a20dd0b51172106a165c2ed05953d7e502889a8837106c20e861b0a11200640088e68f6315943e787b10b113d761e193229eaf0fdc0764f4f883610747a6c61b0a153d1e1df83c1144a3b3450e439987320e5c49a4f458eaa4b3a79ec04d2259241e1a289069e7712f404d4f3588121baa782c62723793b9e329802f0886163a766c7dd135d3a9e8c989df0c96004c2264e6d889a24da72dc6b7195938de38b8a0a9c0f20743d1481185f2204250cc1bf143134a617c8377129d28666948a189bcb0da470e4de38f5a217437e8e429a5321f4694400385a6000a6ecc7031f3134a65308d290786070c6ec89fb218603d451f4dd98c4628fa6eac81d0b61374e05481969ac312fc3294d29838a28b268ec62d1ea933fe35b864296af0b8c0f186db0485199607b83dd0a4a186c33288a9080a0e54913899483731fe40dc4b4180362d025a5cb570a2e2d7a581c24f07520bfc1468a4f00a200ba520ca4116e52ace1f69284955f183c3e785eb0b1a49b42b38aa58e2a026a386c6e30a8612d2351c70d1a5236ac3df8db8820301c423986a323a6040254fc2cf06d92a763c2910e952f138c84848d787ba22a2447c0c9048e235c4474a9387ea0b4c8884a5d8a4629aa51bc70315490c4e1898a3694b31e6c41391ba946f48440ee4a318d5621043754003800628c2513c003146d20e600188388147000c0514a1180064072505c0032359280e00192b09403000c52e48b7800622da06ec00301b927fe0018a0a93c3000c99b4055800601524d9c0031f4523ee0018f96907f000c4f047c580061f120b2c00302c9203e0018de48fa7000c3e947f9800620fa3c8c0031bc51d3e0018f5e8d9f000c3a746678006203a32dc0031bb1194e00187f88687000c367425f80063c120e8c0031d4d035600180d4839f000c4d941cd800623ea04dc0030ccd00be001802e811f01b48f24043881a17d494140198af6010452c400380060d0c12f801907aa2a7a00cc34304be4a9c37e800b220a0d0c0e681d104be0a2c05e92a70006010c32d8653039e0f645008191032a0e3c1bf823d0f060fdc3758875113611bc1fa887100323d344308791028a04b45138343039e073420789ff011e2844822903b1f96280c744408f8686073c0e68fb71ce23fbc04788f3013528461a181cd068a3e047ac8e611f0e280e020925893ff0d0c0e78f3d1e8e0d1479a47918006010c508879113fd280637e800300860d0c32d8653039e073411d8a010f06266c420835d1ece2a5c50180191525000e1a1840b00052a4e54985971539010e1a181cd03a2097c02183d505163d340e192e494cb189c42f4a3d901237a2513c37f144d27e628e88a8868727e417483429457491c4964a1f8e0a2aba1a1c3431455285e291874301fe199470d434393f206ec17082d90686287c5328401127242fc51e89b9142d2abe29186031eb92aa64dc8e41217e0e544eb4a6587ba0f7c5324aa58c123e624e4c3c911ce1c244e44aa18c3a29fa021c0431ead2a7e0218a2a93f327e420b8a2a93f327e40214a8987ba2a0e3db8e1e9503180c2024a7f8a724ca24fcc01913f129f60f1817094f7184c4354a7983d63e4a537c15500ce2272534c8610149) (ReplayFast.packedGroup 6 0x1ec64ca8cbd247912ee316819d097617f430186010bfe308460487b1182d12ee25d925390f2308225dc62d033a0efc40488811bd2307439c84bb1812494c60b85651066183c2d590f90fa6117c48052538f7e22d44728bd907ba2a3c5d752498c6249240e3523da47a3d5a924c62d033a49242fe86030c0217fc5e88bc3178e1ec61ea87b0a4932f1443c8405133e22ec4ca8cbd0c362f444968ba507e603b491ec0ef101237a4879c5b10e72114c288407380e62b6c03990f315ba147457050f380e643cc57585c915b943ce039873f15ae2b8430d8633133e22ec5438b1715b11076315841c9b5b2efc5fb8bf51b5a2faa860d0c1259131be64285c918dd3b0e5c48b73170e2df46d6d27f22722a02672cc170b862fea63ec40518fa18ca406c60317ed1a462ff8bec80e718c403981c68d1b03cc67240738d1a01ca272c80d21e501ce039887b1b5a35046d6873700e618c491e85571eae362c21887230f2a1e3c3be8ec311b6139450581e30d2148f603992491b5a48f4922524987e60b540768431219e17d42d8824f0e261d5437d9249141547ae40e8d8aa33f149429a8bfa9d87467c1474dad910201ce039868d8aca10c47ab4073a3ca01cc6a044318c5a329c72d85ac80e747946b686310aba10cc0398f5685eb1a0c375407381de0f54316819d04ba362c4098819103a32b46e685ad0bd217d42b6886b12d610c492f87e70d1a073c0488669000a452c8f5805d1b1237f4039929f08ea0d8c7618ef905ea36b26b6c631113510ce29284330a7235b2924c2e30db61e5a922cbcf0b922f0291ec3bf1576499c1ee84011276431c91485c31162301a914cc2b132230a2913c05122492c8e7ba8b22a43714bc4525213887e12c2591cb2316c548461ee92c8a4170f0c57651f5833e4b1a8f7c56b2229139e27385faa3d3484c0cb51e59012362a86fd0df01b200ba5adcb5b0a46145c5a94b5b96b614b45a84af5870e2bd257bc61d0c362bda8e9c253052102461278090a16f0f7c9644f6586d218e23bfc77f1bd137d630e8df499e703cc07a8cf29b1716c4209cde9082608626aec30324f5356e37b8f649917204c40c8dcd11f6281c7ce4c7d8c3a42dc2e28c7c98a7314c6454d198a72362a67dc1df05c642ea627ccfb01ea313a68bc291051e07b40f5809b1ce603b42b5928e9a27344c68b8d670f7e356a689cd5d1a321ed468947138e261c7450591c58ee237a28e0c74d0df546ee296932a96572cd42e28b2e962f488c45e832c90230de44084a5796562cbc58b8b2d14ae22c28d6c7b71169469e2f4924496472db43df8b22a31f1bec04d51278a2e386a503c3b5140d445639487190135437e86f802ea20b180c2ff8b64a1bb093c167828a9afb1f444d744838a7214942978d7c88eb4a6423a848320c906e61f981b88b1315ac2d744d98f4643742c4427389b209cc75f50f9a54a236a879c5650f8a2864873c4412559437e73990daa1bb1c9c38b8a18a19f22f420991108b9f18b408585cf0ff11eae2b587aa8b9f15b42e74a4f870e0b3c0ef809725151c863908a4e817f0efc3198747017d407622985b09fab14942978d489f9b14942978d7e9ed70d943df863888f71594307847a98a71efc3da8c529def0b54127862b07ea1d54502881310323bda6b0c7550c81308e5aa852d16d12f760de80c492231fdc43f80c48e0307fc1bf92ee89ab21f43fb426d8a8210dc25740c58fee21f406240439f9a103402192fd1ac1055e46d809a818b031443d87f6824f171461140c5985a30bc26a87f715ca2fbc4888b9b04da0f040628b810c3a433c86140c5878214e460c861b10f230c47b58939127e250465e88d5220e25bc85a85c50b92175c6118bff241e2f2409380c517b9049e317821901de0434085850f0ca61ce450782570fb20152062c70102ae05fc10c80ef024a049c28580c51c653dae6188403264640747ea8bdc92232b945f784d50fee24442ff8de118461cac4d7896598e219140e64911849e0f5460c9325080a2e044cf88bb080621e4618901d06d22cc45ee44d589aa30ba136cb9b04da303226acbef15ca3dac5d9439d8782439a136c3c10a7218040648707073a18fc2ee84d512ca22ec488826c873b0f044cb899f227e22ec136c26d073a4b12136c0c90e0e09b2868c743230537863008c0c9b9b1c9c38b809a8e031fb44158de11bd11b0636087010ed936664cf83bf1b991fde61987f7038a366280bd29f21713e1e22185929b331fdc57281bf17de0f0c60c90e717011fde6cc83f90fed36666168d99038d3bde3a788eb149d36665f78ef715ca366480b83db1f0d418e4b78404873f1b6c16d839f25713e1e4408f8717ba100c7ea901d97920dac6184d999dee2fbc6cc83db11362f74547c80b151d36665728d990786180c454861b18313bde61687f715ca407480b4e019dee380280ec3dd1765405e1e18f8708013dae7ca8c188fef405c5f78889185a1fdc57281bd203a418a3fbc88515ca06f45218d990c062e043fb8f6aa19f03d460c5063985e29fc5cd48b3880a22cc96550458c0618cc89c88e6a02f2fbc0de8c2d15ca2ecc3018c19202e2e0280ec61d1701405e8fa9120914b187445291209e8f15047214a6f9e8e48820c4c18914dd0d2e0c4834a83eb06240fa48af831222ba44ec1891139403e0c4920a8c93)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x469427b8b2902c20f4407690df076243ba332c63100e6204470081c70cca3d5c4db8e030e262cc468b8d8b1415380e12987109b17150c1e881ed08721b648a58dfd0969345e4408b4896631c4c6c591a7253646942a184f71653036408949b78c6201cc4088e01121a26da3d8c3f71b161ec444d490d921a071a408c8110c622cc23a8c3d116511d36039863102c2071c7ab8de9156a44943a8874c991747f40e383d11eae0fdc4098819156a262489d83b503da380a504c6b70d5612ca3a6c71307ee18b41e88de90efe1d3468b4811902226de3328dac90c710c46c585e90bea21b440c8dcd0df623ea18fc1c702c218b48fe83d111360fdc7ab83870f62204c40c8dcd156a44944db88630fb6322c701831f141126de55a83d125d217a42d68461229639cc18e89b68f630f446f491a70b624694359920126421ec497448118c6201cc2e7c38b244a071c8fe8879110220247ab86151bd2204440787570b9e05cc8b144d990da1362703c7df21cd380630785651c02071a68ec565194e347435b816107a23d5c3898813156a01ec8a58e73117207b48e0809a9c03067431690f90aca05dc653892708d2278468e4b319662071a53cc56514f1199631881c70cca2cc62b2807314f3329c68e8a07a56e02ac34e49258d5a16c2486cf57102320246f483f7033a0f448f285b1234a1acc0899321240202c450389b70f630c7c8a546658c6219940e34677935e1f6c3e58aa28ccb19dc40880730c5a1ec4492888110f62aec2028997133e431c45d8b31177619942018739055624323d8c67700e618c43d88e0107e6093c0ce83d11eae024487b810d02161fe453c80e105261cac44d4e0180e61ec433b88110a4a35f455d8405133223548ce47b190221ec470085c5184e3e545d84e0198763e545dc47b18cee204430d852500e635f455d87b1080919de31881c71c0e2044915840500e60f440ce86771c02093c1f9875305aa385c36782c922731c4c4c44e01902248ac2028e070cee38040395137987e17146154e019eae1c4c55a9125226d2cc649691e317721ed45d8490d987e0da45f2467780e6267c45d890d0c6214947ab810d0cee042c53c83f321ee1fe4077824f02e6226c4cf88bb133223541e88403024a0d8c05e91d6921b01cc1e8840306c644e459883ef1c02243289cd2291f2a44e2914cc3b06d22f82703c631038e20449158881080a266446a852500e6381c8cec3f302c20e2c07687f901de05cc8ce4e07880a267c45d8995197a186c43c88091eae381c6f480ef1f2a1ce418a8baca24348a42e28b7f22422ec2914cbb922422e1a89ccbb906d22e9a879c1df02e1381e61e892d176d339630988fa96431ed470f481190222b1e60b89718b8a307a408c07310222aec6be922a902318c40e3807319ca494c408880917b20f6c1c58e1f0f5a2b1a3c4c7890b861724614478997fa171460244d991b6282a206cc3f0b92301a039c40d15b618c403981c68687186c25c85170a1501ce4b890f300e62c8420684d915d61e245768343133e22ec5438e0715b10d0e30d873f216a27dc574834315bd1e2630d873f13221e244f9816312de4a4489c44d992e243cc30d807316421594206873f09b24aac5768ad9116a2a1c3d68941106625bc89cc9f715bd43ce2068ae0964310345908dad95d617145714b2192e210345708ae30e7e21e44408aed15d222c489c90b492e3103456b44e58a462c82206c40d245213945f5861b0a4a2ddc07a891f1b5a25c43008be902cb18ac0b291bc89cb0674206807321e648a492484e51b5a159431686110bf612dc30d852510f612ec6538bf3228205944cc863f17d1139630d84d917ee139454083c7132e431c42d87ad10662fa45b5888117e549262068bea92e310146fa899507c618ac65e897117a548a6914840d247b2fb42e28bf4a45310348798beb17da17fc2028997218e22c48d6c87917ed43ce2068bbe897715947ab80ef1e9a114c9a2440d897610342928539183e2f1460e86c51276431c93f887b18411036318840d038d2a8e407883892e3207487982aa881b2a8c2b29249247a186c316819d1eae381c077840d0c2217ec25b9345194e114c0b2850b12e2450445d8999150e10143008bd6881b18c47ab80ef00e62a8c7038565249248f430d84bb2452226c389934508a6142c25b85d7097210346098c15235a2f5a914c971228222ec4cc8a8715022f92551c4bb247a4924914887b1eae03bc9148aa30bfe10144cf88bb150e4a2c7ca840306c60dac5f1925917714a3e40e835ca5171b1461d4aa387aa30a4613836b1f2a27742018bb1017a25044b7840524561cac5515229957610144cb90c7245222c4943c5c5187d4926316923d09762f3c9248bd1250e2f1c308819d0aca17ec25b8f571c0e03bc5de8369080624e49a28cbd08a63d32943c4bb24db17145e75259903a4a22924c3c3150217144cf8bc7117615949918ca7103a2ef291ec62d0976307c5e2923d1842171460b8611033a15942fd807307aa0dac201893f194e4d147ab88d51032204c23080ef017204946e68113017a2a8a91ec6030f6e22d45ec85c51c0e305a25dc4bb0a7214944408c1c897718c425d81c689b30f5426c44bb80e612ec43c84e58bfa18b40ce8abb2216159441990f909ca4cd43e244bb80e6492425d84050c36) (ReplayFast.packedGroup 6 0x78c518835c853301cc2738d651562102c16f83cd0c560aa4204881904763bdc52981df0d660a6404b919d15810aa644282df079a2cc411d86eb0e520aa414683b513112cc6315840b079a078c0ef84d921da16ba558c0730816359416f862b0482221463e427384e61d6a03ac0751a2d139e0ad8b5b09ce2bdc39f8633132a42fc5984989831e025c93d90de8a07262467c80f518990e8e30d8f3086031b6c04d427384a633d20adc07302b609cc0a681bd05a2093c1e68301156201e485c8c8b06fb1364529430180e6056c139886d0c560f344c98589101d030e105830101860eea0a6c3cd05a20fa42d2814d049e0e8c12789930402203c98590de84e701cc0ad81bd07d20b4412783cd1606140c1be915704e6362468e8dcd0e9e20746938c649b13056c281807305a2093c1b645b58c5621b42da450380e6056c1688b03148606f412783cd111221fc0488d891a3a405c7b18c8b0a060c126c4c07310fe056c1688b03079a22243158a43049e0fa462486310b4a274c436879d148a46f430a4273841a09ca68ec2d1049e0f348994c59857e0d72581c00b18b204be37e812e86030c041068b02991b1eec64644218aca10825abc67d25e92ab622f86ab0b611d36900874c903f18ac155415b80e648640ad4273903e0d720adc27302b618ac05591bd0d3a3d523a6d1d30eb50b0603b8f5484e7056c039840b1aca0b7c1e682c104e61ad43918b570552448440b881f23fa026c14888db01b21ddc0cb92bb0ca509ce160863100e634746b2815b04e61d3416f878f12b6150c2898895081603b468e8aac8e9b01cc6b286311a3a056c1608273112a102c16f8ebf01b203b40cb81770ca63624373874c9b13467c556d267155a33ee301840c955b229476142738aca102c16f83cd09f63afc62c855d106610dc941816b1f3a09cc4d8c1cd08be1b5c258427398b23afc315916304e609040ef849f127a16aa27dc2df01b2065c3298fe508c23622160c15b1446056c0398d651a3a18c427d88892382102c16f83cd0ab63afc889887f0aca18ac8b1824104721b840ef8275077646e47aa91bd240a0b042c944fb8c62155c6b289b116ae01cc556844d02b6159420582df079a3afc88984fb253e03943c1802504a233ec1dd896b223e3f0495785aa955b0b7c00981e1155a495c11c49b180e6359416f8d1d0c62157c4d88ebe98fb102417a494f8142253a35ac62b0556207489081e105521ad4900415b82b601cc43f8073037a144c68e8abb18f9470616f801303c247028fec3b504a60d6c8ebc81701351ee62b587b8a3832ab411c86d70fe144861ae835b05fe081486f4a778c56102c16f83cd155a09044ad81e313161364104829914ed36263c591c089f74a7c16f824109f6195c3f849b1a53e0b7c8eb865709f61aac3548a5289f7102c16f83cd09f62ab44ad911301ca09d401289b094cf118403f415b80e622240ad494f812e299a19cc197249236240ef895b1a620ce43c592150b61056e039840b1aca0b7c1e691fd224248a4055925902b61184102807e82b7496405580e1032e437c0ad894ea4b302ac0cb924908c246946c484af141221b40ef8dff11b6073c19c524981c2437c68b823904ea3502914d1fd00e60b7c0558ebea243120c0398d1d037a48ac63ecc7d132a42fc8905227895e12cc02986e108a147f668e8788a3af1fc417a51c185ea1ab41204a67831e299c86f47b9902e1ee217ac24105ea08e28dbcdc90b2146762b68e731891458e31591518f1616b2899d133244e0a3253bca770b69452e67b80eca277406c2468e7ea2730eec62490f992d616ba877c5250a723072876c5f714ed3bde0f0823a89cf06f4039427385160a3c13984e689f3179c2f884f89c03192c8db4d8b8bee31226b2c41500e5292e12790dd1496436c0f0930b005d274e1f4824f079a44cc64589d30e5935060cf90ec9a3b22140394d178f1645442d84c8b85221a241454c85a6164452632c24f21720a2c14886890e5a1bc49424c499aca0eea53bc56b1aca3e7404d49b78f1621042d8498981ee03cc6424753878e2fda3a6c46109651c4e24b848b1d29173e3da8bf4856703fc6fa407380e60acc2e787530c56281426c87128b9f173c03986310e9a24363d8889a8e9b247c2e7471385aa093c1e88ef72272197a33bc62d0371173e159824f00e60f4431585cf0ea60b545028ef70cbe136489c45cf8b9e0acc318889b00e619dc1278631038e47f47ab8717059e26222e7c07305661904912880f07a218c44c985ce863f077c8d942b380e60acc18f86311a3a071a159c31f00e618c438982b3038e1c8c7ab89b71b161362159c2b3121a3502389c31f0c6201cc0e3874d0e260b8c645490d91020c7a431c11521bd198633090b48f63184453b468d8f621a3463247b181ea03dc624431f8c62071c8fe8073121a226c7ab831f135e1f6c26c87b0863f18c44868073063e18c403981c71eae47f444d87b10862204c40c85e910c6373412988fa921b01cc318890c8e2f18ac38b87271eda282c0074a8b8bd22a2a598cae115aa26e45684b2982ee4a42408c3db07ba2c3a332c4c10f810ace31881c70cca0fcc039824f07a2058431681b903d6204407091fd1c2e0a4c88a881907e603b4127807307a2058431681b903d60a2c1598de8936f469c94d87230a86)) (q (ReplayFast.packedGroup 6 0x1c5e38a87250f211b9612383e91b864b7a365c3c11e9d094e923825282b343c4453824502b11b061d786bf876a0bf497545ed85ba029c37292b88b4b06ec5c1441190f600fa18bc2ed014e0c5a144c3c306ca0304365403f807e303a0b6c2d9051104c61c3813102da295a0f7c205040e07ba1adc161026107be1bf82e107aa077c17c88f906561f2c0b681ee83db0f54127828d22060fd487b81ed08221d643ab8f6d0bda23ea0b4c2d303fe49e44c4837f02d10aae1f887fa852b024c01741e98706202c69380a705b20a540ff927904721c04559810503d200ba0b4c107020a2c1c017415987aa05a2098c2d3049e0aaa08bc1170261032e0b68173005d00fe5f880cb0376046c01f40fd90160fd4169824f100a0d6c40783a905fe308a01fc8f5170630d461c8a4d1236306c1ef8e3d0e06169412e84b90a32188c49989e913e242fc4b081af03621d14269815901f603f401f40cb81962fc2155ca4f055504de169824f07ea0f54001812d020e04dc8818c8b22ae3734407820d1525074617081d085130dfc3d040cb983606ec5c18c3506362ed41fa86230a3212e41ef8879186e032c1ea824f05122f7c1c987171796362c5438939217e32f40d8864981de46fc39c8ec30b690a2643c8c3707be0a240018bcb01de09e61df836b1bdd032e0dd8b83186a0c6c5da83f50c4614641ef8a4d04f22e749628939127624fc85f8921227e441c0d881af0eda1da436080ef01f603f435e86bf0e721cec05382d905924ae41228bdf115648d41b4817d0c56032c63e88af05ee192248dcb83186a30e45ce83df1c7a27f244eca0b0f0106060c0889d128d0e4e5c18c2d186e2f7c310836903061fcc48d8393100122ae5c18c2d173a2f7c4558a9a84a729cc1ff83dd189507460e882f904a63eca4fbc1eb005d19b61e189f70cda29d27a7d21d1b86185a6c4c60b0b2123be6c4919283fb26e407f88ef03f92b161ee836505e62b1430b4f3185a6440a77bc79110ed0db616c836c9d87114c2844ebda0e212347544e0f87aa1c9c53e4d89a0d63622704c80725c5362635988bd058d347625a86ad095d21ae1e88d1c862719e4189437b86f60faa0b4c28d02d221aa1f5c3eb05ae3d3a0f4c1e9101d2cee28b8b3a86f30b4c1fa90f7049e0f4432f9061020a289c06a8a851d790ace28b82b285132384127828905a6289c1bc9061020e000c44d41d185f20fc41ba88f903a2206c103915298cb09546324d65876a0eac1974d1d83be437268cc517175d345e2918c0899f33e244cb4cf5a5a242d264bc3c1077e2bfa3e1c61b1b321f0a63ec00f213e0b1a63ac52f208931961f68f8c913b227445f4c59820a0336083802e807f00fc44e80cc8f3b3f841b6437986f21e72626c3c31711312654d8b8c988b2a1c5ba471787aa0fd4169824f21ee1c5c2f6800b075a1bf406d90bb10d610440f687cb101d1c5e1fa82d3049e1c5c92190bb01b607b49594373953a2df2144c3730511308e06a8c8a96b71d0c50f4b49a3ea00ba484c70712112cee2968c1c9123224488544e78c02139a59bc0c916dd2cc664b88e718892c0e30d87c30e86265465e83a295ef40742844ac98e3a3822558d0371c1e3c520f7c0d51b9a0a4414782531ce607bc04d4a9f81922e5a54ec61b0f850aa67ea82a894ef346461149f78c1231d23e1c60113ed0e8e28b83a2886710cc3e1432789062d6a18ec32706391c061f6870094af0f448ec4a0382ea3e1a500c61b1591274e33e8a9c8ea70efc3a9472187aa1c824c5c073122126261278a9e85a320f490a428985a20a224a7c11b1605080e1ed820283b31a540ec41fd878207f2475c6f1140520061ef918081e30104078479d87a228023a6c0bb005d1ad61e18c148c2b2fcc2918bea8b4b1c0c18645858c022eb2205c3dd081513ee3818596819b232c06642b387ca0aca273d04511ce1c242ee858488b311641ff440b8e12165a1f4c3dd25890f9e9808bf686fb0f0c40042ab81aa43d2154cb3b0a2e2cf2139d2250faa026a0adc4c125ed030e7d287530fc901d612780c280e701cc4448074829b18ac155881d18b101d60ad807300ea22145118dac825f01ec2d6407580e601d40de83e905a2093c097814d04e617dc1d6911d11d601ec2da427380e606f47b1862b00ea290c1f4824f079a312487c8090825f01cc03a82d1079a04bc16f8090825f01cc03a8a4310fe056c0de8af7110a2d6c39f8633132e431c154812f0c5609cc7b1896b237909ce0398075148621fc0ad81bd15ee22145ad873f0c66265c86382a9025e18ac2d2886d237904be0ad8b5b0e7e01cc03a83e905a2093c1e686310c2a09cc1f18df501de16944e9879d067204bc00543399892291216fc00b025e0eb2154caf915de49fc57d42998d5a16aa139d10514ae2cda03ac073111201d2104cb1501fe2d720f1cb1513722d7203ac0732432139c03a894f09ce01d414c807280eb01d405584e700ea01cc0f1840b082a1e2c16f83cd0c56262c53b82090dc2085c139837c83c7139c03a807305be10548a682390482078c36b840b082a0b7c1e6887f09b2294c3a6920109f60ce203ac4e700e601d44a7829985be0dec1f386b480eb0a6403a80730816359414c878b09ce0b7c0ad88850c56262c53b82090dd62d5c27d8b488533139c03982df05320dec4a782390482) (q (ReplayFast.packedGroup 6 0xe260de8c9b0756223c06285bf194a05dc5fa87d70711329644780c50b6e2fb264dc1bd0756329464d888f121908161028112994b0eac4478881121b4744062488f8c6206f4652888f121a06f4652923c911f32940de8f5701de0584039862f033a21ec55a923d1172451c1548adb17ee2e444478be8994b01cc0de8881193721e45fb8bf317d62d6c5c84c9183ce453a62dc52501ee143a625caed15a62b845ad8ae8943f2b845768ae9143e2b4a611cd430b7e16f46a34b6997d614745f34b5f8b6e16fc6144b559bc62fb2595cae915da4cf45694b25a18e378a1d5c1bb075528ce2208a32961b1d6c35985aa939b037c3919293080d24ce59d8d168fcb16fc2e48127241e2ffa333cc270a46305a28bd10b1f4a0f7460a8c210043145c01045e383be101a093c5bf024d0fbe60c85b7182d09a61e0826884a3094486d43ab8cce2e941d5866715a90eae33383ef07562ee41fc8a930f62113e2e28bb08757199c1f78bb9075610462df898a87573e945dd860317162ebc4e685250c362a045008bad115217144cb8bb707b62ec48638ba702ee178c17c8377089e268c3d6832f22ba20541d581e70422085438884108ccf199c56b87e50cce24ca554c5251a3d24ce5e28f9510f62f323f2c66715ae0fbc33383f91266262c3f28a35128225bc5548b058c062f42554c405178924ce2df8bce8ccf24cc33383ef160a21ec586873f0b8a2aa43d88d291eae2d845958b5901de1d0c85a83691f252c3639f8b5d24962da4583c61b0a46235a582c07315530fe453cd311018924ce499898b0cce0fbc43d85bf183e3e5461d494795ea2fea499c66707de29e455483dd07f2492c7e68aff128e22a43d8893295ff18046094a798cce0fbc53c8aa995522bf643d85c5184e3e5460b4aa987f21ec4549c5bf018929e61fc89470f62483c0628a4f8b7a30124a3d24b123628d44a0896f080a307a48dc5ff1851102e5b68b0908162d52333c3ef0cce2bb439f83f907ba2bac59085bf018a29e4571466787ba0fbc333898b1236239445687ad0a6a149429785bf0b6e35bc6bf8a711b25246e2df8c3e8ccf0f741f783f91f4a10044a0896f0cce180c5408c1f1642305c1fc83dd1f4a10044a0896f0cce2a0460f85bf14f20312333cc3f184210142df910b157603145948cfa87df21e433383ef1236262c56b8ba50a720f744568bd09237199c1f7891b15fe2c94586933d21c20fa248dc66707de2e941ee8f9517a2180c4fe8ca887df246c1f78947149e2b541e1898b0c32180c52bd31511ad293e1e186031316186429c8ac311ae293a4a3c94715d928b62918b5e928f251c5dd491b92362eec3018651145a2bf440889fc945b19443ae83f905de246c5dd8539145a1fdc30c88ad14fe0f6c64d4a2d871634a44048a2d174d246e3ae83f905de3e941ee8401128225bc48d860313fa42d452b87f70c322b0c5824a57871634a44048a2d1965246e1ee8fa5080225044b789470e7e246a4a3cf951841199e4a38a5687df0f441c5819d07de0be44d18e351f3a199a52bc881176d293e1ed8ba6928f293c4a3898b07ba220461e8603115a387c2cb85130a6a120c3d686fd0b6e300c7218c26928f251c527c88115d1251e4408fa5146a25044b78c3d15023072499c6190189246e85a8b5e91f718ac40485ae86130bcc1f0830923e520e640d881504be20e2176c2f3078a24ec17690f125d922be2a884b49157243c16248a78c1e3b9a176c851127224ec49890c725a90b86900864b222d00b60e0802d17e1094e1f8880b07060612016cbcb005a00fc61c402d83760bb417082d9077e3e3c200893b11ea094c5ce8bb5005a30d2129c253173a1dec5da48738e8603fc15281f306b9094e1df8252907313d48aa84411e751f163e28380900b37a4420889a8ff70f5c1dd47138ff61c4c75e47fb890a12442498e968fd33aa423f8e9c8f97015c22643a59632363c3f442539a1232441298d9e805706441d2802a883f036c6f6435787620ed41bf83568823026c6a68d22807f00fc0e08bf0807f06ec43c87cb082200fc1ea80df0e563cc45c18ca51836107c5da47cb83761f2a3edc43724811f2e01f8b83183621ec09b83df186a2aa45da441187f210423d0c10525411e0617f9006807f21ec01f4515981e306c28a8c008b4b037407d4455839a09021fdc565148900fe0e0803f17e10e4e2b2817d0c56316c55142418a8a390a01fcc35007e2e72101cd1d039906be28f84548303151421b929c80ab18bc38a87250e2e01544078861239900fe01f85a481f713d427b8443097e00ba01fc39307f200fc3d080fb02cf059c38a87251546282c3e5878082cf184c9748c7119ca1f6c3ac883881f7471c1ef83f9048221e468a83fb127242fc3158bdf186e306c5e58623035e06c407780fb02ce30942b291bd10262a8c0bec7d921cd059e0be82f3149a0f7c1fd893f220e24ec8788939124218ac08d87bb004e4bb40b3818105b2029c1018c7d1b8a20ac39c82610ecd09061bf82408727068c3fd83928b2b258c30987570eb221b440781cd0ace432c4398a7b0b2a0edc0d347fb87f200fc3d0880506c6090605381ff05b24a2412082390d061fea402c3df238e0fec49c90bf114e03bc40248a79b7a365c0d8480582da1e823fdc86d04ae1e423d0cbb52546306a1c9c8790725) (ReplayFast.packedGroup 6 0x251c90d82b3139a00824ebd0c7165527360e08ae0928f00840fe831f07120704039887f15a22dbc93e8b8883fb07f4241c889004107f601081c103f90a5660985c5181507f60fe831f052a120c88587b12455120e2418b530cc22d42241c48311490a5601081fd063e0e2414a49058b8a2baa1e9caed19de30f214ac62b10fe221403983850c6204541e985650c1e05dc59485911c0e0a5449384330aba195425e915b0dd6379c7128e3901e620dc10443d39576312c87788a4852b15943158e0714162c3452941fd80420c7c1c4888503f9027604e829483fb07044448b7b10fe07f45358073086631bc30d89050c6507f643f8b8900e62ca40fe8a4907a6320a482c997218e23966838b8483fb07f45b743d397122d6c5be41fd96b632542e28c888043008418f838903fa2e0430082b3183107f601081fd181900861e988810042239418f81fd07a624144e689d70c020acc60f85c9128d275e30082b3172e145e9848516939b18041598ce6920b0084472831f03fa0f4c43d890507ca1ad44eb90bf137235fc57a85c91ad1241635a831f07ca24144ced0bf13723022482c93907d2331c5308cc491cb07f491e87b11a9e00845f4831f05662faa2f1cbf5083f17245f3402187120c7c1e981fd133a107c43d8ef30bc60f0c1ee802116f9178e0fe838916f5107e43d8b8883fb0f4c44081fd0bc60f4c18f841f018a21ec4728c670a960f9430e89050786273447490bf218e26545308de30c66366c28e8d74939b26e460c49058a9636745288ccf1aee1c8c3ed48e591ca28ac68248e59b6617146d4441f97de07f61e98881063e0f4c2f189cd10f618ac0b08d2903fa0f444c58723120a037c1738e03083e2b24739854b141646948de88e483fb0f940fe8c470aca183c0bb8b290b221eb46398e1f1b4e17246b84c7381fe26e470d88e9217e1474863893923c60fa465f4c47988e26e45634c479f4a0f9485f893907d2311c5308ba0988f33342e28cd883fb066c2ec860318422f940fe8ba2988702c401749cd8bc60f4c18f887b247a203459489cd1aae172469f49cd87ca03fc5b48df48bc70f4c1c4831f1102178a472c9cd1315178e5c081030aca2ddc43d8177165211a43d688e50bc6262a472ca6b07ba3e94637861b11ca22a428e8c7294d7180c5c44a49988e1714621444f8bfe2dfa1e9c3d3185e0f4c524831f071229ac672844e98cf180c6194b3b973627f4619444f90f2113a535c879191e180c633892d128225bc85a8c7e9147309c2e18c028fa32cec60843d387120c7c52483d317e62e1443c8411125a30f2208ccfd12710f4e524831f0712328c1e98411142e21e449984fb94d63082208c87907ba13ea1e9cca1142e0f741c583d3184211ec53588e50b2e144c3d686fd11450f4e91283d30fa229ec39287151432104404d4ca190f23282683cb6f267a2e22651ca49063e0e245bb8d0710f2353c6514d0787120c7c5248b7710f211ec55d8ca299df14e44524c9f81be0a3a524ca49185e0c7c64f8a4919dd34166c685c51b3533be5f78ce5942e3062524c31f193e33946778a4907ca30f461d83c314c233f685f89b91839292650b83e518422b1c3018a6b1c3e15940bb8a49126533be5f9831f19d32fdc55c8bea99cb327c6728ce9187617143d88c2699d30c7c50b8ce78f622b1a672cbf3193e0c7c3d88cdd8d22328e3308bea993f0e245c08389063e327c5bb8b8519432df45c4861b0a46180c1e188d689f72dec27d8b88993f0e243d88102933b0e245bb444f9ac62ae46a9431f81262e920f5c1c11315024e049888503d5024e0f5888103d619445d381eb089e0e2464f8b711752328418f8ca301263374682409387be0f0c30e838b16d638340d88aa701de33f4677918502ee1f5c4ce8093032d328e0f5844f0712327c5b88ba91942247c5d84ca199420c7c4048bb70b8648941e1861d16d62eac5d6854501be328a589c0a722ed0c7e440898b07be0f0c30e86030b6e0c7c5894cdd87be31d67068aa6962731d45894ca3a536469c2d884f708be445264fc44f03d60e245b88881193d32862db8bb2993f2ea45db83df0c0627f45c54c7595863402451c38b101216c4427929b234e13dc278922d260d18d61ef88a2889f07ac43c8bba88231b5442741eb977207ac0e08411071218d45c5844f16e2187442a8ad518ea2eb42df87f71652499a64ec5bf0fed07ae5dc83890c6a07ac5b88ba90b8a16fc2e48bb11a2e327c64e8af524cd327e0bb83771ba634a46744c9d8c0617141ef8bb1193e2e9c5c583691b6d07ae5dc8bb7071218d48ac8b710c3a180c2df85c90b8a32741e88ba907be0f0c70681b116d603bc6728177230a327c1bb91cf1ba6065c0f58ce70127024c86f4c9f975a2ecc2b28177165211a466e87ad1ec9327630e860317520f7c1e189fd16d6328c64e8ca11652327a31ac63519db21ec5dd4ce38bfe2ec231ac3891a122dc467186351a1e16fc6834ce39a1a16fc6824635976616fc2de85b719da340c90789e519e218d46714d178712456231ac6010a5a18d23a3c747153534265dd87b119cb113c5dc4cb38e56037c9a44635830618d21d5cbb70a462eba1c4c389075606f45d44ca98cae4bca1c4c389075606f45df4ca58f520c1264dcbd1171a29fc5e64aa98a722aa21c4c1bb0711223e51091ab1bd1)))) (q (q (ReplayFast.packedGroup 6 0x139e14a865107d60c1c066809307ca00841c4863108d2139c16b81c689cf16dc2cc87e5199a31d465a4469910a0a521f5c879052b0a5418380cd00420e241b6c5bf170d0d36066838916dd0a5618380cd004216fc1b6829501260d3423483eb17e911a62df8d6714a2369a1f5ca2b18810db60e08295060e033401080930b7e0eb41f28aeb18ca307a14ac307019a024c14a802113ca21fc2df834d23a20fa44d28938869b0c1c0668c8300410cd64cf88bb07d22dda134c3e91b8609a214ac307019a2d7c01041678bf2096a066c16705ae0334440867702ce03343188749066a1fdc30c829508d1033614a816702ee19dc1b68b6f170e03345c48a0916fa186c52d8b7b069a461a1b6c677151a0a5433b836d03822dda1b6c2950cee0db41f587f70c3211a44448b7688d32dbc5c48b8514fe2b421f5c36d122219dc14a887f0b7e31aa1b6c29502ce05dc33b85650f622dbc1b6846919122b421b6c67702ce0a545b787b117122b445bd8b3709cd0cd60bb88a2865f30fc2df8c3285fb14cc2918bfa852b059c14a82d782ee0e1c053819683cb0b641c382f903fe49e48fb81e5005e041412a836c819b0b641c381770fba4b74283833522ba35941d782fd05f6079c40792eb0f42033214ac2d70cee18c444c8b510c6219dc0b382d7065e1fdc30e8295038e05dc3eb83eb0c66224423dc5bd141e4ad21f5c327141e10ca197c38b02ee11ec6f5889e85af19dc31881c711120a545a881670cee18c444d82d70fee0cbc2df83ac865f187431985bf15d614e461d42d7865e0b5c39942958cee18c48a283870cee18c414a83eb038d0a5614a8995217e265c1c38b5102ce05dc37d8aa70fee159431581970b5e16b40558097103226f237dd0c707972f9499e8be0852b0e1c14a83eb17210a5637d8b5118fe059c33b8295132a42fc16b83cb0fed0b5e16b81770aca18ac19789270f9b1bf400581a68df70e1c5c883eb16a22e443998995217e059c33b832f12220f2e5538b8e865f0e1c0bb83cb14a62cac37d915d065e4bc40f382fd101e463a37dc2d707ea1f7c3e6880f01360b1447186fb040225e2595cb2b0f9a35925a8c6770c621d245a88895038d2d460b3861d0cee18c4637914516a131be3d889111662483c5274b5182ce1ec44888995217e2a9c4f2887f17a52cc619385bf15fe18ca459cb3118f10a566378b0082cf0a5443c81668fcb32e42db8cba82cf324433b8167052a21e4081416782ce21ec14a41678c3a0a5443c88b307be2d446138c29258a25044b7863f1816059c3f24b51878217fc2e281271876059c8dd8c1291670a5443f8bed052a19dc31888b3023621fc0e348b3852a21e491e85c503822baa14ac677052a2dbc14a88b316772e642e28ba11ac216dc5cd48b396760a544598ad3173e07045c88a5d172d2cee14a8ba294132d445c448a38716489440486410eb21d5c407827325a6213a14ac677052a040c5bf838b0b6e170c6508b80863328045704295852a22041c58abb110a228c18c8bf718560f7c2db85c316761b7460343198716228c55d831918e5228e4518c270dba16dc61742958c3a22cc3c48dad01522b1c093913714b6325414a8551141132565008c94941318ac50288131412097c6df4c95987617146134c73871631cc2db85c3192a1b746a98a011abd325669f8a011a8931ce6ac8a011aa122ce4598c911166325455d8c7311122b1c992923c98e7046c4598b5f0fee34a464a8abb158e31cc5008c6507c62f82459c38b11662e642db85c317361b745c948b3992a187408d8881195e22041c5861d157634a436e90ef11664ca44514caf8fee16dc651cc2714fe30aa64ac11b192a0e2c33b8b7f0b6e170c3fb8ca196f21b7691288090c821b744074c958cee040a093c12716be30c2648cb990b8a2e82647c61b16f922ce61088b317c926964d28be299131eb45358b89260a27cc8318b7c990716fc5d04c7f8c062e8a639cabb18e6171463f8da698e72aec6398d9498ff31941f18be298e731941f18bda8b9f173c5f64c418b7e307a59bcb371eb63102637ccaf116632da273c52f09cd319629280f51be920060c1880098970be48fb80cb0d7f0684632467783760fcc33b838b0f8e0864085810d01960cc46b286bf045e213c4368215044e0b1235fc6770716312a33bcc73037a18c4871810b0156028433b86bf018a16fc2de8c6e98e70e1c6254a4f8b7e293a637c5b71ae5312e10c810b021a032c0cb4c478c5e3d7a33bc1610ced1afe8c2802f012e4ada1d6c603187d0a461fa90f707a20b4c06f8291075a0242148c3d1049e0b4c06f80d7150a0a4464586bf005d0d363aa860f0c56003c409881904be31c450587df08820d325adcbe3083a30c2516c53914592c365868b8881af095408284bf01ae02ea35fc1070d7d2d4e6198aa717c92d465c28b0d94022df2529c7591032294a51dc7030e89201e30792ad0bd613c42b3825e890f3824403848714751f562f490aa8f8f1f543e3883b16192cae1da8c91121d1b5e36b86e1013528ce2b2819d0c1e291425e8a32961b203c6f44a8585a6093c1e88a84959339141614a4984aa436a0bcc56502f11ba637482428f4f285c6104483867e2f820f5c0df0f4d0086241802103d60e2418f81fd170227366178b9b254630624a3c6e7096507f618f81fd0c02) (q (ReplayFast.packedGroup 6 0x4ab42ca893d064615d212dc14d03762ad48be88390f2a033433784410f221c4412c81130f1e15d207dc60f1bd21dfc3be87710eee086467b8ab522fa03ec27a8dfd00f219bc11e420782fa00340dd8bdd0c62226c0dd8631019a053410383d707ee0674405821919ee2ad48be896b04b60eec36980c682fb0334006862f029a18c40be82e111020864085810d0ca619dc8bd834d873e382a170c17d0c5e0864085810d0ca6446433b417d8c1e18bc6f48c470fa6280c0d785930b2211042b3880e801b00340a6887903762f7406682e1149e10dc10c8cf7156a45f41a6871721fa44d40be84bd0f210d3643c83f7033a1014432850685c3003451083f70c5e053410c810b021a194c33b87d90f92203c12b81cd08120b8421b928309620c162b480a285c321e40dd8a4f17b900360a6887b03760034289834d0865003631880cd029a06ec6f4887b17ba0fdc0ce878905de2c6410c841319ee2ad42f2843722fa0b841d4830512c600343629135032212fc331835c801b21840068a0f03220d72170c2e10776141e956886721f90b8643288610b4501561fb81bb029a0674066805507ae0b8428985070e7e1d2410c8cf7156a2204202917d10711d26066814d0376015417085070e7e144c307862f11020864085810d0ca619dc8bc933b1c62372239fc5130c6210cc21b8f97100a24f45098e428a0f01540dd8bdd029a37a439f88810ee2010c283473f837637a439c8a1e8d8b43f44934405a57a25ac91742e180aa06ec5ee82e1080919de30785910b2615a422181b8880b06ec39f861908090b864409310840f37a41eb83f7033a226c17082ef1632168c10c841319ee2ad4182917d07060d740638207097a1f122d1c3bb04b6278c06344058c66275c4cb40558376053443d80550a2610cc21b834d1442109a1a6c437069a086455a917d139e13d443085ea869b37a43178405054b05d40d7c16f037101560a6887b10f206ec39f8bdd0c3219dc10c80ef0c6626544cc899f122632f488388bb00aa0e2417785a3167a2c445a18743054a1dac0d7834d03e61af459c837f1bbd015610c862f021a042c32986c50f02015440d81b918e207347c346c5843204340858653144221e41fb862f257a141c9418a0f0ad207340dc80a30812484a23aca3108e919de43c81bb0e7e1864319899f11761e241c485a30b7e2d122d1c6c50ced0d36319899512261d245808b11069a2c9a209c4130aba409c81d85a31f011e266f48219029a0434085865308091d260668c97102222a22cac60f0bf612fc45344058eb21d5c2ca81cd0752164c8658441101d0fce1f987490aca18b42d6843100f6044c2028833097e02c44bd80c6880b0fcc2b2862d0b5a183c218807b022610dc2a18e3e87e7159431685ad07e603b4218807b021610123a4c5650c5a16b48de86b7033a451c25e81cd10664ab421881a701da0e9c53d46e58b7e304a24ac1750886125488d45f9983a30445cf8f7918790f8655483e08a0f16fc2de8b4e89cb3e042ce9026880b194c94143979f5a1674844429581520e5a120c7cf0152090421b85451a3a1c94557414d852a13940a68295037610145718b99071230a45d883e91276431c93f8afd185510160a6829503762e645718bb1182e0fa44a0896f1f2a1014613888d1575053614a84e503760a5437280cd1eae17e43a480ef178e2e64614814d182e186c292840313ba24e449d8941017a032465e90c712de302c93f85070c6630ac40985d70f122a8c7a687250872114c87e93448e93033439f8b1f16c62d641b58cf516c221ec20e8b651eea22d459746e583762f7430c8127052a06ec57188811732309c53f8879185519de58a83dd07d24b2458445f9837a21e41eb8748852b06f40668295177e06ec56d85ff17d610144cb90c711622fdc43c923c8703207423d4295837617e47ab80ef019a0a541c4867707021b942ff83a5080a2ebc60f8a8918411b9614a8389037617e47ab80ef0cee03341c085ff074a10145d78afd183d0e961df899f1176100c51a836b17710e060de83f710f220244408a3d23ca0f5c65385e5074a0e046c5467795a62b541ee83e91272244c8c18739147a241214ac1bb0bfe17e40de8f570cee0a5406686e507ae1d240a6840312762504863896f11621014610474987ee2a3c32088090bca362c65346e590f20534201894112de1014563414d86c605342344295819a2e345e282950782186c20288a9133e0f6c45d8bbd08060d8c0a64677819a2b4c56b8ae10cee2bb46d68a011ac22ba233bc87b10f22ba457590b506d64b422fcc1bb037a16dc062450795c60fcc0768c1701de149420285d7203a3d32272c1bd17d911ee1bf928888d30d941b58be287d734645d643e189ca2c721a6c3e123050a5656b8525178909a649987d0819b0c1c0668389052a11ec134887914d509a623d8307019a00841c485b716fe0c1c06680210b7a0fac2348093069a091c23d82950c320e240bb87d723664bc444081d50a0e0f741e083e911521b94134893b0a261bf405e84cd218e455445989fd18f5141e6368c611392283c63144e78b6e2dfa1a6c47b060e0d3223dc3eb060e033414a802109ce2aec88581770fae11ea273c3eb060e033404983e5052a008427384690b6e141c16b8bed185627f44408c268a0f0c1c06684691a2d) (ReplayFast.packedGroup 6 0x288c3158c1304c22f5a15cc5bf10f2304a12bc14d024e033412b82b918fe2e3410390b5172d0ae654d893b218e4cf46108a9b127242fc49d90c7267a25044b780d7216a0ae4633891f060a103215cc0d70b3216fc2de8b53187e301c1c1880b00aa151424a4257824e095c43c839319062e6a12bc127029a2a6c49c894112de24fc8838cbd0c3a0ae443c8393183230c485a85230b92175c5ff80a9086e151468e84af096a114c35e85090eda1ce437e825708a90c1605484370a8a4a4425784610ca50ae654d8939217e42cc2df818310f205b45f1414d824e053415c43039702288c5ba42b9801a03345b98b6f16e20fa449d90c711ca21e45c385bf1702288c0c28b750bb2176c562414d829a0034086c26302190536093800d019a2dcc15c83db16ea288c0c28b8114d616fc0a642b9801a03345b983bf080224ec86388e5055321e41c991c284c718045bd410d830a0432103c3bf0c69049e093820717d9097e1f280ff0a3a37d2103c5c3024e081c066923d04be2f9a112c00d16ed081e0938b9117e648f45f58a012359049e1128207024d096e1b28800840f0f7c0668207171a2e6412d893913d24b244588ba1111a2e8a12dd0bf1676096c5c5420784c6081c43d888118562d34614420784c617141ef83c1080224ec86388b1040d098e1ef80cd178e3fc485f8bc5019a26e418f85b70b8a2f246b08bce824f0894154812719222e7c5cc85ff172e42d44cb90c710f222c45d14127844a0aa43a382b9184e2a6c49d90c7267a30ac49c893f220e43c489f8cbd07be18740cd8c170cce42d450b85d70bb2338c43c891b024e18ac1308bdb103e207439c8af684c30dac1df82f31262091418187390ed21dac131826110621812181c3f5001e0b34170c7ed03e605fa15cc2a90e8e17142ff8a9b1276431c45882b9216a30ec43c8c3c8573494c56342a9819a2f345e38b8d0bfe0f0499585231789097e05486e3055222ba112c2b9001a2dec066825f044a0dca15cc25f001a03345bf81030b862de4054870d055319bc90b425f801a04342278185801a2e145be81852169096e4dc8b96844b265c863887b1481081e440887b187d06be1f88360830b00344cb899f218e22ec683840306d6053643c8b86821b03345b940fb82f6067c8bf40558706349c1f68185005d00360de805507ee18bc0dd814d033a03340068f57144615942d6914b156a1e8c03d88b912d6044c52280b70c221fea006c055001a06ec5ee80fb021a0c9c154888125c216fc2058b14821b00340dd8bdd01f601541c4810d110218648858633132e431c37283a507cd043607d800d03760154318855b0e660bbc81a84190bf20434436903b0b3e3e02086c80522bd03ee02a800d037603ec43d832681f721ec07486310ab621e41778ed50b7e03c68a48aea80ab00340dd814d00aa0864085810d0ca603ec07881af144615942188deb0552144c1b18dbf0dfa4b845a5895507b62b620d7c00d037603c407d888117ba4b8498840f1843205340d78565086202ac0d78219029a1594218862f0b5a114c07d8a0510320434085865301de01540068573019a065c1b182db040e1eb42c9866f14be10fc002802f02a603c47a14207a216033406182070c66186c5f584031276431c42d8c20840f442c06680c3132a265c65e90c710b630841a18c14835f03ec10c814d035e02ac086888f0216251c440862f140a1e543c79213005e401c3c08303076a1ae441041af81f622043178a05043204340a6810b0ca6003402a80cd035e0d348bd91650b2506be31881bb001a155c5ee80fb110218bc5028219021a0534085865300aa03341eb80e907ee06740cb81af0f02206c40a834f0ff238bc22385931a22016a0d7c619221618cc4cf88bb06c6033406180e9257a382c39a917b05b6164c3378005142a2e4496b85bf17c503ee0a680550c6203ec48f889a81f700340dd83270c62156c10c814d019a01541eb8bdd01f602ac086810b0ca60fdc0ce8197253a0c2c21f843d057200bc8ef880e82fb20ec3e98de881f71864006910b0c6218cc4cb899f113622ec54785bd019a2f045f38a870df632c202ac00d037618bc0a6819d0c2221ec43c805502fa10fc0d7821901de042c07d87f91bd2401c3c08569060617ec25b84c30caa4af44378cff032e0d8c1938207044a18cc30d8beb15c2302454f89dc844b18046048be909761dd42014207932a267c65e88bb0976100c5f5417d829a08640be8565086105f60a6800d0c22015443d8879043203ec6f4810d0216194c0be804d0ff2113493c8e0a82fb06ec5ee8619001a065c1b18b31133e22ec2018c2281f718bc0ce8d5b0bf615a42b387f9088e203a02ac1bb001a18c443d855b029a184402a82190216043432984210b1e0c1494e4055829a06ec006863110f6156c19388790c2203a410c810b021a194c21085930b1e2f7444787d90f9215a440787f9014237a451880cd029a164c99d819700b611d4112915f0b7e35e2006c1bd029a06ec0668631001a247c1f98f56801b06ec5ee83f70c5e05340668055001a03ec28985350a4a081c440817d086e010c38d91c51f2e45ec2048806840f03ec877805482fb16fc6b740fb819a00341eb81bb07ee18bc0a6819d02fa081c44080fb043233dc55a917d080a206c40a883904be1e5412d86c521fa))) (q (ReplayFast.packedGroup 6 0xfd406d90f703da316437e87270d82002c872425784ae229a0c2c997133e431c45d8a8703090c161bb8c4a85d7186c62d42b98c1e1692151c3dd05450ace31189d885530e1c589429d8c9e227206dc0db150907f62cc81fc80430c1c010429582be3292128c0d904a1024e1838092840f0b3c52541d587862982023c607164101060208312801b003402380cd171a0acc5d18295174249fc4f9896f03822b4c5408b96801b0ae40ea820710aa0a5400682a9019a0a745748bcd187616fc93f87f713d2288c85f8be12596307214ec1d5001a081c5508318840f011c15981d515da081c39980e9182a242420b420785520acc0ea80cd17a20a54103800d18422bb41e28c3f05d6288c948883317ca058c3d6829c85d7327461f429d86ce0bcc14e92ca840f081c15cc889008d081e0ea800d0c3a0bac15c82eb0c06215402381d5001a18740668df9040e2ba429a8633132e431c4c8888518750bae02382eb10fe301a175c047052a172443f8c3e8573300c53f8adc801b0c8c0ea8305008e003406682b9071a0bac37380ab048619bc25a854317122b445be8f7916f50ae615c83048647003419183278b922de2191c00d052a2e1a182c00d170a0acc0068b0c85530a546488047111200341828b7f055218741598ca2860b0a541548305064622c44f9896f150225c2191c2b3052a4a1a182c0cd24d90c0e90f85b085530a5415442b9912a011a159c87f008d0aa60ea8dac852b2214023420f917a121a103cc9b15ad07560e08046835b139c5c04181934e252a0a6c0a90dc622ba086c41b1b95041669088b11b25011e023800d22b1011e006810d16ee18745c8810517d2011c43d8bf714b62faa093d09520e213447744047808e04340068b77020a2fa45f9852d0c0218740cd80ef17d612e431f8df5035a26541d083e3197a24d45e983430746168439c881f17dd041608680cd029a21ec5fb880d001a2ddc30e8bbf040e04345f580cd008e2e440a6887b17ee20342a58bbf078a00345bb8105175226e447490c7030104160828107110248f43299291024d06064588b54829b04340238b91001a2ddc5f9861d01de033430a8beb26524a8c5fb8ba90c26029c16c814d06fe07fc95c812d027208e40ea866f0d06404427989ff0e2e17c4007414d90f22f4c8ed83e307261a446fa410d83020534006810d16fa186c43d8294821b0034086814d830205320c2cbe511622f6a0c0c61d008e03bc1ef81b1217e24e40668347189105fe5f081e9187505360a6800d019a220443d81038482040a0a6c00d16de2e1402380ef029a2dc41ee83e91272244c8688b7c829b00340668b73030a113c1548a6a824f02a40c04047801a18c40e3817f0c3a011c0a68127019a2efc5c88beb078a083c5f48a5b10f62fda107cbeb0c3a152c43d8bf7101a083c5d4825f13722f9c59288e8841f152c43d880d17ee1d54714820f040f2da4440863319f22fd20d9c2f306ce06ca0bfc00d16ee011e0bf8047040e053415c86010c3a0c0c1598b9710f6145a181c3eb1716411467642b9972a2eb41f4899d127105fe0238207001a2dbc5bd8b71066a0dca075c6010565011e103814d024e1d5416e83f5254205fc054855102a203ac373804682ff220443d800d019a05fc120429596de2dec5be8a5b1711089645e8e28840f053409380cd0a9621ec06182b90606081c0548437052a098410784b51a3a201c36c87ad127a1f8c8dc85672506058c0d78225065e11a41cd4225819a0c7c5e28a2b17a1081e181887b0c3a03341828881040e0c2c30183ad17760894610430ba4ce172412f8c1e840f0c7c5e2820717a10c165d58bfb1456301a181c87b001a0334181829504810c0e0068a6b16e22df45bc83dd0c3627e215cc0cd029a049c2a5887b001a0b743aa82c7057205fc107c0a9086e09843fa84ae82ff0b744408755058e07cc06688bd149e10349228b4d18622d6c315820f0fda05fa15cc88110f609065358b7317122e1c3db85bf116a0c0a112c0ff0f19081e301825e829b05345f9814d17220894103814d17524a8c5f54225840e18740a68127019a2efc5c88bf3078a08945f486010e0e14b45b5863f17ee26544cb86111242257c43c8bf50bc616fc0548bef0aca18ac51182d917d62f4c00584d307c60bcc1b38a45085231f437b89b10bd508965f9861526522fdc43c839323b5081e112814d829a081c1208bb7173e10441f44241840e0534120812684c302a42a2839884af06842ca424184822e2c50b8b968483187454d894112de18fc1208bad25463022120ca9b1276431c99e824104ae0ae42b2862b04c20c2c0548305004a06842ca8a2322a2299a185cbab25462fea130c46f0b92098493342b9939a2eca12bc91f10f230ca120ca9b1276431c99e8939217e244c2df85bd154e090412b8bb904c34a8c60f4257870621e44058bbb10e63082120c3cb17aa09045f1420784ae081c0a68b9f18221d1c54e8c1c80ab202c02a4257840e05341ef8127019a2e7c5e68257185e15941c988fb187a2d3461d4257878216fc2de8c3b180621e42a28c3d0c06378c87092c4840f053409382570c3a03341308b95171a081c31f42618c3a2a6c4a0896f0c7e2f0c30e8a9b128225bc31f893b218e4cf460a893f220e43c489f893907820f7c0cd82692656176415c8c0d10f2) (q (ReplayFast.packedGroup 6 0x31e3a181d305d61da405e84b70dfa43f42fd40bf837a003405f80c7063e0f1c301800300e61fdc30c88890c6216dc07b8b71176e2ec417e85390c6604ec2de8baf132e266437e8bab01ea431c46a8437024a216c05e87ad020503de0018ad4818f02fc3018003001a01cc3fb8619111218c409b90ef0c6622944ca899713322e145be8cbd218e235488380f70e862c0c0e988d90ed2143c3b58b7b017a020437e84b70d7a031c5208387153104de001888915a22b8455c8ae8817f2eec0018889026e28b45c48c21017e0f4a09bc889187903ce62780f701e6321a081c5eb018d03f61528a0e81d713bc86d40db85aa4442049c7250e2a282a02ac62f0556226a010c86d0b5d000e0068003037607040108b7717d601544408bf480ab01542e28a9d17da2fa40f5841e80ab0b9c4ca8997217e431c4dc8ba9049e0de432f8bbf025a49fc3908bf6804307040dd800d00060b9c02a855110f603f4049824f06f222043aa865f01de040c30e83df036223a486386e71b7e255c37e830d0041024e001888101260034001805510f6036c57a80ea81fb2aec0f5910a81d703f460f8c3f179e03ac4dc8c1311d207ac86388b1185103f61ef80fd169a075487d8bc481fb0f7c30e8c2117a203fc13c40db97720c7c5a68bba8127000c02a81bb110200345c3887b0b8a2dfc57a824080ab06ec001800d01260de444082e7049e197c02a83df0c3a03bc0d890bf14364912049c003012621ec4408cfa8127000c440809301b603f460f825f180903f604980db000603f40d68bc504be2f0207ecb4d061621ec60340db86162eaa049c1bb00ab0c9c5c34021a2162fdc60a8b89224e3082001c1c100062fcc0dd8b770042024c4068bf70ea6036c30e8f7317d2035c5f590b5132a265c85f90c7132222c442d8bf517da1eb448f8a0317de2a9c02a8bd281270084183800303762ddc006809301b72ea45f98beb0c2a198405fc7430bae0aca049c3d50c3a0b4c127887907ea04dc2f091db1b162fac30a8bd317d212e454e83e30c0226546fa8cbd0c91008600181bb16ee18745f9800d177e0f440498be90c0214b431f8995132e42fc4af90c7017e2fdc5b5870307223c346fa87ad01de036c0108aa717a61944856923c81b70f44169824f237e002c5f58f6d0e8a02f464540bf81262fa45df800d01b60c7c18d8bea81272efc0068291063e33a47668cdc8007000c04981bb170a02fc61e8b4d01fa30440ac81fd176d056660e8a9d133e22ec543817e81fb0efc07e8bb7183a180c4dc825f11d2300c863854502b103f65a68c3b0c3a0efc07e8c27123e30bc12d817e81fb003430185b70f7e170c61788b5180619044048be1234a0e0c07e41599bc622c461340bf812606ec5c28003001a0f540ac86011822037c3958f31017d056600681d1017f2edc1ef8879183a30ec86089b88127000c04980bf0c0605640b287a7177505960018093017e05648858abb02ca319c48f826119f50596301800d0c3a0efc12d816917c905660018093017e18040ac816503de16120b2c0bf001a21e40ac85ff0336285c60b8c1f0b7e059460c419b99c62ee42df8bb304c2499a0acc00d0c0217642fe83df0c3a066c1df82d3049e17849158879026e2bfc2348bd725920bcc12d893b1bc2056431591bd0e4e38da05fc61d077e02fc0f6826305fa09a446b42fd97763dcc5d6426383da02fc55f85230a260f7c1df83ab05fa30844968e1f12761efc8638de3182d07b605f83bf03da003416983df0c3a037c55f85130a460bf461080a91c1a384a05fc00d077e02fc0f6c269265502fe0e8861d077e1cac43c80bf142e235c56385130fb60bf205fc3df0c3a0eac05f8bb883a30f7c30e83bf05a6093c43c81370bc211a41348458812707b404981bb14d5024e0f6860103a207b40018093037621e45b8844f16fa2e1c90885bf127e2e048838261147e2de20f6c00301260efc0dd8b71160e2df20e8c1bb16f5024e00682d3049e06ec04982630bc229aa049c00d03760efc183809317122df430d90b516d6265c4cf8b7b218e22ec06b89911482478c5438b870f5a2dd450180548127093c16985e116f604dc5be87c316e9000e049800303a23044189800d000604c45e641d18006024c0e88c3d179a0034148831f145630720e8cbcd001a074460881ed06270c7c0fec0eb183907461e880df0e5635f47988c3b035b16fc01040038126187400181ad0a5a18fc4cb90c7152a2f440e8831f063613ea0e8c131001906b60018093035a2f4452e8bc4835b000c04981ad063e07f450b83df09f63024610851305fa180c2cb8e1f0dfa1eb472183ee835b0f7c30e800d0522442c35a82691151000e04981ad00060c7c18d8bc5012618740d6863f133e22ec001831f0636265485f800d00422a9c201836303a22f62001c0930c3a06b431f8995217e32f4300852d1c3603bc00683d5049e000c0f68bbd154e2f241fa91bf1b162f1439c85b509723b0a0d6c00d035a2f0c0f6831f03df285c60441ad87aa037c3958f31063e285c9a48bc4812706ec5c28b730626008404981fd0c320f740f78a6b17120f0c5b58e1f11ae2dec3d68533035a29c45bc41ef8626008430c800d19662dec31f899f10f222ec5c3840306d20aa40f78b74862700340f68b8907860a445bd8c8f16d507b600680db85a6) (ReplayFast.packedGroup 6 0xb6e0018bf085ab000c52642cb8006303a15cc00318490ace0018c368557000c57342a58006367a14dc003183509fe0018d3284f3000c5b3426980062ed2131c0031a15097e0018d8484b7000c61a4255800636d210dc003190107860018da0825b38ec92f412b8c7a12d2028c0511e8a4b3c167821b07520dfc27f40e58a56146c5fd4073816204ac0cc405180a20ea44c480730536405a039c12d131101464c480b1059e4b3c12783ed03c201cc1468a7d00a21b3c072930b18b101ce37e871d001601ca0f0c2cf259e26240ff824f03c2041c51380d505fe02420f0c0b1253e45b48928199116e07844a4867d0479086e127821b220509362d684670b5d090640e85ae841b206480942058cfa25220fec3a7234107a60018bde8307000c5f881678006070c01f8c390153000c0e18bcb0152070c0dd8003078630b45c1824d17bd02a605481e9000606ec0e18b83183628ac5da40f78006070c61a88810151036e0018c008153000c1068003040a02a40e181bb000600fc0f780db0006389c1b58c3917be1edc07b40db83de059c001803f18722e0c1ef835901b630d20b3c00306d600fc0fe8167000623d461c8b8317be2ed442887f303060c220fec0031f1e000c1b58c39084630920b3c00307e23e3c47a825d007e0f5c001878106d600fc1e0825d18722ed4428835906fa091c30b8c35181e1e1c49c854b0c1e1bf449882b905e2004c0b38acd059502a6001820d0006081400181ed048207f40e181bb000600b45ce8b830152000c2e08c0107be15140eace3d150502a600186210b8230040548659216e38f449c80df217e07540a84241838630e2106c1c3186d08160e18c2c83fb000c0e18bca83df000c5e541ed8006070c01f41eb886e3f7c430858c83a721b40ad8a0a837306e462887b518a907461ef835883731edc646410587be100449c893b217e431c53681051b4d06ce80a882f208d06b60d6832120ba20bc85441ad8f5a209c190883520bd066e438881d1a49061673c900d02463b3a0bfc1211e1d05f60018579099236020b8c62b004105966298c98821b0efc0864011800600420acc60713f904ee07a81b2826f0f6c07b40fd87da07fc23d835710da0b3207bc3c707fa10942ed82ec81b71d541fa82db03fe0dfc5598fdd058a206c12a839f121d0336055929c8037000c00d40c780062d02046c46f011902fe3108fda80eb118c2d84073849e0fb48ab86cf05aa093c1f6915701b6083403a874f051900361bf92968007003406380bf019a0f440018073035a0d4c1c440bf801a031c440800301ed003607e800d019a0fd487b80bf0c6206b4317813711360e2c3e390a7037104de00680fd019a093c1e883f5035a067470b83d103be19146e6817082070f441bb86bf060a0be48e791f713ed0036001800d0276040c0638137131603f41f088ad07b605645478bbc82b302fc6b6413b818e2f4409bc003018e21e407bc0f7179d040e06380bf177d03f600180c7071205fa063c103110206b40638003001a262c08180fd026e2a3c09d8ae9183a2f846cc8a808277040c09b8a8f000600344c580fd0c0621e41df86190c5e3dcc09d8539158618cc1ed818517ae05f40cd413b95c22b646cc90b4826f000c006898b01fa180c1df8619026e2ba45db90ef11ad04de001800d131603f42db8603020621e41df86190c6204dc0b28539158604ec46b83db0dfa0bf45d38159101608641c1820506b9059652b8ad481fb040c0018879077e18643178c21187a2bb47ca8bbb151e2f941ed8ac31576442c2de817d01fa4ad209bcae3026e2ec2063c1ad017e000c006898b02ca16dc08188790ea6203430c862f17e6185456d8beb17da3dcc3198be9132e431c42d87ad018e2ea40cdc2a50ced031e30c86331332441c46a8995197a183c317819d017e031c2de81d282cb02fc8d6810282b30944058827e826f0f745614125897a282a081c003001a040c43d81d11876074408181eb026e049439589af0336307c7ca8965177104de00680bf03a22fd41df8165018a2bfc081887b02b2267c45d8a87146a04da0f5c1d1017e2fd4006810303a221ec61d81d113162bac30c83bf1236040c561853907ba0f6c319899f117604de2018363177204dc5f141d581de352a0e9c43717cd074600180f78b7e03da0d6c00302fd04de707813682ff02fc8ac416580e60032081c165020602fc001800d00e603142df86190c0604940bf819b182614bc7b986331876267c45d8a871e8a2f8a0bfc12502ca040c05f8003001a01cc06285b70b7e0f1c301863102fe30a460f8a81264a265c4cf8b87218e22ec3178c4710ba216c54386fd0f5a2f8c63887810f220a940dc844101c21c7a0bfc0bf000605fa0cdc0bf02ff00340398a7882cb049408180bf0006003403980c50b7e4c445dc83dd115a14946204125817e000c00680731219040e0068c3f017e000c0398a92817f000c0de800d017e290c43f80bf0206003444483e100e61fdc30c8b050c66265485f8b73154e0dec5de4103837a21fc0928889001a01cc4c58619110a040c3728f73065d056630c85bf14ee18ca092c00d131622141b680bf001a0f34442898b0c32222409285bf075a264c1c68137262214e431989a5132904de96781ff13fd04960068103931616fc61d40bf90fe02fa07bc98b0019))))) (q (q (q (ReplayFast.packedGroup 6 0x46c02c8671117a126423782130d1e1aec321821100fa085c0bf8463106e113c033844b04ea1142033c44f0236016433888bd04261aec3218067086e09d60cb83ab016a35aa033c0590ce222f424c82111e2a3e0403386bb0c8639fc227821302fe085c231883708de234c8f882750d9a26ac4d68a2f23460cd490485990b3e3d0c934903a84eb016445e849904221aec3218455042e118c109846704ea256c08d867101c602cc0cb8875063909d602c868f0d76190c13a444f8426016433882110d76190c45e849902fe085c231883708aa11bc03e85e70be21164469885f0b321f0419a8985135a112c81a903b0d2e472a225c44b0242113a233d15f0ec61d9482044639e2e3a040909032850b1aec03e8a6484eb234c26e84ed0236084c03e81f121be0a1413a86bb00fa065c6a080fb247e3d8431481c688b3016433886bb0c86084c03e81970ca6160c2c380b50bf6217c313801088ab06a495b8dfe889713bc2258e82889f13bc78c844b8eca1b344d58a2f24de0cd20bfd00d02fe39e2104c50304122be2223c7c91bb510ce38984b501b510c629480da828313345554135807e056204fc4d7228d025604f8095026a05043a641bd8fea47e416140c7837e06f4063429589660a52020c79b008110ae1728edd09923b7a211c42b01b510862b2916a820743dc081441f966e2b4220dc48701b50e6624580da852b0e6406d416b852a1fea06dc0db02d621f4603416b82d62f9c0e280da82d7106c0b583db07be2f548f58b7882d705ac5d580db0842220c602416b81b6108c42a90e9110e220c6018c05146e10040238bf912762ff4863816b083e2de20b5c41b01b6288c5ea8565110e300c1fa819d146624dc49387ad02c605ac799810d0e0a2f048728b928843106c2118add10aa43a406d83dd125a011c49d8bfd218e10845bc8fdb0baa478c32c87ad22c22f02212c8450b5d10860df80da88372ffc06d842308361082211c1c301b510860df8b78883f24e485f8add14da2fea20dc62107862b7486180f517f5106622693310895105e1fa91fe8827436434581cf22b612f42264411a36246a20c1c1c10305103600881c10555102e00882aa880b3c4c46043fd80f646aa1e9cbcd07a636ec3df8dae85c307bc1df82da83fb0fd45028755049e0b841624079870e34c44ad807924ad04e61278139028a1dcc0fe82c287e70e9c16443ef87ea203c4554109802204221f5d00b0b3a3dea084c10905550fa64b389bc87cf30fc3dd8c2a87c347547e143d38f6e1eec6d8425585d61c1412a43cba07a1d8481f43c787da1e721e2c7330052415a1dac3b51cd90eee350923a876b24dc02b926486031b4418043ad81920a921c1c57907050eae0cc91e8874b1c9455243a3809a45a21bac37526990e86394843923150e661cc8493092211e474f439f941627020d5c3c303550e663f48497090242021c9c3f11ded0dce2cd859d1f610d861d391c885cb413482b84cb1dc10b4e0e181bb05a609a4182829b05ca0b6c01f8a2b06a506ae0d58ff486b7070c574434fa4d60862173c51f0a520d3a16ed2bf091a120480c42a5854a2dbc0df82e6854b0d6c56982dd05490d6e0e182e6854b0a945c882e7172e21f407a8d1b17450b763118b96854b071417342798c964b320b2c1b902c904be0cf85f30bee0684097802e84bf45bc152851b04bd031e1b980c706e60b741b9801b04f10b761b4801b06c1079e16d815903de0dac159416d83ce28a20acc01b055505364229204827b0f0c86440278732009c01f835302b204f40e08e3d05960b74134814d03de19640b6414da6120b9c214814d05660d6c15c842b15ea036a1adc3df02ee0d6c0f483690c721eb42c9435b87a2388c85642dd87860f7c16e814d05660e4c5398e1d12760d6c15c90c706ee05dc4738df111c20b9a1c9c36903ca07a20a6c429029a250c06d842b05710d6e0f48939127642fc8638aa711ce0c2c1ad82e685bb059c0f786591ac20aca0acc13d07be0e6c71e825b1bb20b2a09ec1c105b5009e1cc81c102b20b6c1cd802704d203de515829a804f0e6c1ef83c3236a10a41cd83c3004e431c07b839305ce04f415c928d02db2204159413d82ee249a07bc2dd0a9617a42fa8a8b09e61bf409e885d10b2181c3d682b902ee29c42b280db11de3962013c39305ce1d740e080f703de0e7c49d90f1218e22c415c829b145609a42b2860f0b1e4ab40ba816f0f5a3164013816d03d10e7e1f490b7150e09a415985ed03d1056601f83990382226c0e082db07be10a40e0839b04b60a6c515826902b2059c148c1ef0786100449d90c7123e22c415c415992860a4415c815905cd0e6e01f8352873306ec182439381be1c8c2a584f4872312a40269220871320dc1b6437989120de21c1c48b131e44a41a3400380061452016c003005900fe001803e86fb000c351437b80062b2a1bcc0030a7d00a6001802886e7000c68a436d8006254a1b0c00316650d5e0018db886a7000c61c434f800635ea1a6c0031b0d0d1e00185ca8687000c2e6433580061742197c0030a790c9e00185d28647000c6704321800634b218fc0031a6d0c660018d388627000c6d5430b800630b2184c0031b050c160018b8285ff000c63b42fd8006324a17cc00319550bc60018cd485db000c66442eb8006334a173c0031739) (q (ReplayFast.packedGroup 6 0x6d6340839082e318ac106415b90fa04d20a8c3db0511051e10388de820f004c51c40eba1fe4c5c21940dd8d021f2a06bc60b0c4e3c142b292650d6e163c4de8013082500864418020813b121406d40218042102a016c5110bba1432010c14710120084016815b02e2041c44282e10736190439c8d6104b606ec08d81b5043641bc17f832d04a62c5c06b80dd057e02740758150836b0f7c0108291073505c644282db02e20e6c48f816d05723dac0f44171804207ba083c10704160f1a0adc03f02b60d4a0b6c6070571056e0a381bb0051051e44282da80430e2c4418159110a220c16d8883037600844518135012900864418135110a008436e815903760b6c04ac353005309a407b83048043220c0ac862b00420834320875704e648944078809005222f4157884f01b61a0418182dc80530084315820d0c821d5c1399225101e20241fa82d902c205cc4278c590d062b22010c88302b202540b981771012051c4238d29136e220c440825b01b604d431588090dbe029c1549221004221dc96d82292276147c7b3827e8043096c06d862b0b3200847b48a8b05ce0f14014909d01ce3ffc4df8eaa828f213c93a80a708650256441888101b620242ae8095109e0ca493a80a7041e08fa04ac883110215542898d2904b618ac4428809136e211c04a887707624b6c35e81350daa05b411492630dfa1db44e58f6711760c64191892d0641025669489b7110622042ae855502e605dc0b0862b10ea00846c786a91ed224042fa85f724421be404a831d21fa051c11c414990061622089c59d0b363e2a085d0931f4e16c42cf84d481d715142a082aa81bf3dfc2cf903081ab3e842cf908c818f181c4bb857e80cf12c414a85410291016630f80da804b0164347807d0d76084445e864309320094063878b00ce054406f845101d61e0406a40eb8cde1a3c02c80df08a20b5c03340df917a126410880250d76190c033815100fa037c06e866f1df615b442f40678d761a3c02c82170ce2084445e849900ce042c08c807d004a0aac8a18285018e1e2c075845102261bcc04d885f102e4a6a089c1130bf504663cb811115d103ae8a1885f0232026c25e91f5005e0964075815a82331ee440b929b1de1042e06386bb02161d6c03388870555042e085806705560a143478059228619c4063878b004a084c35d807d097a4a9442f856d0f82437c0ff410b80ce0aac142868f00b2450c33880c70d7601f4228810b254a044e2b2885e8217221c3ad40c7804a019c02c8671117a126434786bb0c860844063810b08a2044c508856702320aac8a182850ee221f48b541198d1e0164228815105ae06a2089c68f00b2084445e849900ce0094063810b0d76190c089815103521aec32192b708a1044e108802502260fd4950411380ce0aac142868f00b2450c33888bd0932084401280c70216114403e802f0ad24a542fd410b8d76190c03e84ef09b613ac0a88a490556044c01740c780b2085c10888bd0426019c06386bb0c8601f4085819702e205ec0ae811882e31aec321819700fa160c08cc1712355042e02c86710d76190c10988bd00ce085c10880c7057a0adc08c40c789321e5c088835b04b500960338059117a1264108821702160afc06387970222096c5748c5900fa019c0e180248223457c23383ca804b009415581bf0221031e35d91f9018e234c275810b056a0aec03380590ce2084c34786bb0c8606dc2f781b504ea07c41438c8484eb0bec18e927a836f13ac26d85fb0ad644543378119863a065a089c85f050a47d2085c0c711a6084c02c86710d761a3c3c5810b0226136c0db87c1023218b44d185fb23de07c208cc0590ce206dc06388d30226042c3c586bb023202dc13a8287222a0fc48ab427580b219c446984db0f821e2c10981ff8cde0fc449541c78386096a0dbc6bb23f1044e34788bd018e234c08584990d7647e43c586bb00fa18943ea8ceb09ee16bc25e91d682171e2c35d91f9103a469a063c10b0b06031c02c8067022605bc0dac67100fa00bc62c80b905560a142fd411380fa016433880c70216160c8f086bb00fa217c05c8a448217084c35d8643032d031e10988bd0b0e019c3058dd30555019e02c8671117a1264109868f0d76190c108807d0236019c75f80c708a2044c3c58781005e02e408592310369042e02c80c70d1e114435d8643117a1264108806702163afa0dac5fb036e0452089c67100fa065c0b786530ff202e46b58285081a071a085c56523f1031e34780590ce21aec32188bd093208440338ebf023601f4063866f0036450c142810b0bf6217c25e84bf12f2026c0178113036a357415a831c8217016445e84990d1e1aec321821100ce031c337801b22860a1475f85f5021647d48fc410b818e19bc02c86bb0c8622f424c821100ce3afc109807d005e07fc0da810b10be1e2c2d3892a83ff016433886bb0c8622f424c821100ce3afc03e802f016e031c33782130236065c18e82bb0229055e73f8e810ec63a12063c059117a10dc34786bb0c861264109821100ce06140ef80c7004a05ec0cb40c78d76190c24c8ebf023601f401781570222044c50682bf03fe236c50c80c682af12648fc8ebe80cf046c02c86710d7601f43478067016200bc13a8e2102ae47c419d885e82af15b42b783fd02ad09d608d912480cf) (ReplayFast.packedGroup 6 0x72e0368e6701ba3f2c1bd8fbf022e0ca20e0c06d0102399a06ec11700da399c11c81cb1e72073c0e080dc839f01b408b86e90dc201b47338f5900c2019c7df849b1f7a00e41b9808d1f92231451782bd068e15cc15f41cb80da045c92641c180da399c702828504e6036c0028fbf1f7a138426b87c108d5045e0368e671eb201840378fbf03223ce401a81550382085c14280db1f8600147de927724d63b1c78380af023a088408b81cb1f6d07067ac81911e7201b4733803500de3efc03081cf09363ef42bc81c10579073e0368e6703223ce401a806f1f7e3d640308fc306da3ef424c8005040e462404688c5234628bc4d682bd056a15ec3b283e11f92073c7e2420780da399c0c88f39006a3d6403082e103830c0c4c3414f893602060338fbe80df01b40338e6680db3d640368081093a3efc2548fc30d32053c037800510a6256451781c105c102060368081040e128c0e08fc2840f3efc036806f095a081c036806f1f7e3ef40a780051eb2214c4ac8a2f043e06d62bc82e681033ef40a7806d036a3efc10782b70102256215bc06f000a214c7ac420f80da01bc7de81b5095a3efc103c6a704463eda0dac06d09463f0c0c781951e720e247dd40279046009a0a7c06f0b3201b48868fbf094612747ac8f97231101be03684a11f7e443403684ab1f8606547dd883709423efc34c8f5905c201bc15d4081945e0b82036c0811f7e09647e18241000a1e3c0408fbf00da09040a7800480db02047df82591f8608a47de870f036a090400284d71c0a152409f806d122104fe313914680db01b47ac40819e1204fc00288971f8e1ab435b86bb1f863f2c7db839910563ef47ac87311f8a19ac3af820f010104fe04e82131f7a04fc7e1406d8b320bfa013c02700d9070641b8081832a3eea013c27f0102009c251910d1f7d020613f859903823d642ce8fbf0946399c04081911f7620d47e4887d05a205dc49e4027804e07068c48f58804f09fc0368e6700ce3efc24d8fbd0b3202040b181c103223eec41a832f004e3f2449e887f03cd01b613f8fc310563f2c7ac859d1f7e1adc7e18599040e20c441b8fc910da3eec7d483511f8e0cdc1bb8fb70d2a4cec0368fc5247219ac3af90d5134e0bea103cf590b3a3efc7e18207093a3ef41b6821f831e3ce2103cf590b3a3efc2cc87f50479070606d849f000a00e435585990eba47e442f8f0700ba0484044820711863f144ba876f064e0b72040cf5900c2019c7df849b1f7a1ab4040819706fe0dbc8ca8fc880cf09cc10f806703223eea033c0671f923d642ce883505c225fc780833a80cf07047de821f1eb2167415b835b08a60204033858b10fa0b4210fcf590b3a0adc31e8f39006a114c0408f59032e38cc10f8fb6868f1e7c41e82bd0ae621f43f0433b86b601941a342b786b607047de806501020adc7dd833b094a3f0c41b83788677114c14a868110820cec4ac8a2f05c20b9c41a8573057e3f221bcc69905c20aee8d782ba856f0d6c0e08fbd00ca210c1c88fc906f20adc08d803f06fa0e1444d886d0eba15447e380050d3e13f415d897305b90ade03281c11f7a0d6c421837907223f2415582b70af60c4e0c88f38856f0c4c173883112fe3f0c78084a505760adc002869f0a4e3f1c3bb825a86f3114c1bc43919086114c34582bf06f315cc173897f1e020aec34c86a71f863edc252821e857f1e7c15f890a86b701942298fcb0b360d541bd895912ba208c4178827145e23247dd8fc905ce15cc1ad8379023600fc0448737006a0c9479c435b9f96166c22985b1038624420e0c453010210a425781c10a9e0d6c7e5859b06f316c448843738aee20b489482bc86b700e4032808d117e3c041a3d10d06770aec34f886d1f8d070601c806503822544181c8c9011907062298081085212c44168fc90382208c41e837b1f950afe09a87e6838320b47e48453010210a425884af0072019404688bf1e020d547e586e70382131415f82d30ce615cc4a28fc48383156c0e08302839f1bc40e74335811e0d14906432f826a05640e0889a865b004c9104329917a08e2193c5011f8d037610b80db1f8603747de4303807e226a174c211055242c202dc05b005d042e181810a843f087c110829485b30a44193420d8ada0832081c3ed020500a601f835305d20b6c0dd82d900510c9e108876c86470f2415242038d02448a0f5c43703d6095c2c684bd0132080a0e7c6b1039d0136026841883572b6c0d58aec8643302460e8a3718410c7618e8241045241da18ed06d013a421a18cc60b20fd035e31380d71ea90c0e2ce859b1f690bfe2ce918906be3efa17dc46f0d8d0b9e237834685c311bc19a42dd88de0cba169c46f085d0afe2378f02857b11bc19342bb88de116a15bc46f08ad0ad623786cc81b7123406d42af8a42036a154c51f01b50a762e380da852314dc06d42898912036a143c42d01b50a1624980da84ff170406d42758b72036a139c48101b5096623f80da84a711f406d424188f2036a11fc47701b508a623980da843711c406d4217892e036a109c49101b5084636180da81ab0dcc06a41bd92ce06f2107c69b082104e61698138841b18ac120412d908e04b2054c3f90151082e3048a3a840f00e41bc416787f2059a102c611088d01a603483ba83ff1dbc10241f185a6327a0dbc65d0539))) (q (ReplayFast.packedGroup 6 0x403c37f843480db3a0c73d8b571c9213441338cc1199613e487e842480bf1ab44de801324aa22f42cc926b01b6407c7be8f11010601b433f902300323cfc0448ed103b623cc02f40898d5a26f400f8387125d01b64228fe71e22443c3bc82c7204201b414f8ed104c6151c2a9929e810700dc80f8f7d1fce409433a83450d4a023c47f8903225e26340ee8a590ffa0c1c81187990cfe212c3f3406f80821ab44de805d117a014c935808100ce159403780db01061e8c8d38f05011249dc7be8f111fce40942c68345109603c2044cf05234e15cc2cc828f0112027c175884b0322433204fc027006e099c9288fed01ce3e1408e80871eee023a044cecb1db60224762408380ce0104040805300de1ab44de8013003a009c2d480830f1e0532041c0db006e15cc2cc901f1c2a19d406e8343130244bc0ed8ef9034a3b42037c8bd24d6371c741806f108a16a404f80dd069e49ac7278dc70d5a26f400e88bd01061f04305861103c20bf41a6855706ae03fc38482630aaa04e417540839ce2393c04184c31d0a0b1c326829f0412443c2a9826281bb21142b292ad228e19fc3cf84bd0602443a04fc09f1c5501be7388e611c9e1e8c7448f05068a21340784053810201040378053050a037474140f183c20bf418f80ff078e098a06ec6810d5a213437582030eba08847428e71022e32b4727405380824c5c013808100de1a0402086ad00ce014c50a828f109a1bac44382ea80a7166470c806f0d02014c0eb913d244211347f5857309ba1f047c0903b01130d0c04788c7130d020602086ad0cfa21348fd406f80de0a1404e8e7a80df39fc06d901a8083019c044804104e608a473d868100de1e1454b84e3109a274c3758e891c02166c0f6855f1f9e30c2037c04104e602241148e7b24ee019c0138e83051e213413982291cf649dc72482670d022954742869f00de443c66b86eb1d121abc2cd8e7103b601c447890d51e0211740fd406f85d649dc0378e48808302240338e7d01b6406434092771da6010442289d3221e0a3c0c982eb00df151c2a980f08083036c80c868100ce009c818806f0f0a2a5c0c3857300ae3d0442686eb0caa04cc020902e80df036c80c9277051e064c426863d05d5019e01381c9104601bc11b82210112019c06e827301b640c40408fe9203219fc352927714aa3b4c816878f24be1954099902b032619d40ed86ed04f623c43f78fa281bb022414e88231ce239f47448101104e39ec743868124ee29543c7925f1c923a1432a80dd1d0604ce2718fd881bb1a9c03881c90cea076c37688f121aa39a43f7923880cf022441186ab01ba39f411480671cf5037641186ab04e6036c03390188113022473f8273204d022612082851cf902068178827206101be3568823004e08dc110806f1ce2020473d809d008a19ec73f926b1c9e1e3c375867d0cfe3a0c74388271d1202244368e848113072435080690dda23fc46381f50265020641192050eba020473f80dd11fa3a0c92e8e4f0112045e28086a100d20a7c4f640dd904602043568cad1c9239fc7278ebf015e2344044c2031d090206902927724d629543c28e491c9e3a1474181db21ae01a2037c22110460a1406d80811fce01bc7f5408181b60a1401381c90102406c356878f24be408c413902510461bac33e901f24d63854110829d01123c441c3886d20420b1c3508069053e1bb446381f519b50226356878f0dd6193c92f85eb071a0dfc41087c1126e2ada040c027006e1ab441181c9240a1a04101875d0f1e1e0c81b90350d421bb433a808100a61134262925d1e2a01a447f89b5225e403c38581dd0f3221543d78307109240e2040c0271daa01b46568f1480db017c46088bf225e43540ed80692081009e0368e6701ba208c0138217050a09cc06d8fc3000a3efc7de806f8d5a019e3c787ea804f009c0368e6700c23d62013c06d1cce054c7e18027029e3ef2013c429022e01bc06e80811f96209c7e4882f1f76054c7e18027104601b4733806701123efc488849f2536469c27884150f06268208bc06f01ba02047e588271f9220bc7dd81531f8601b473380671f7e126c24f8fbd000a045c23080890556048c090825f1d8e3c1c3c190b903223f143d1817d1e7102260a98fc300da399c0338fbf09363ef401c806f01ba02047e588271f9220bc7dd80271046046c01f8089118a28bc17381b50ae6279c79c411781ba009c41183091222132401f8fc50f060e1c282406f81ba02047e581531f86009c0368e6700de15cc173897f130e3c0446483551f7e126c7de803901123c1408d891080df054c7e180dd01023f2c4138fc90cfe20bc7dd806f1f7e126c7de81911eb203747e588271f92009c4118e051e7206d431d863703862604488912b253648dc77885b2810301b4733808102a63f0c06e8027104601b4733849b1f7a00e41b7808d1f92231433f8a2f05ce15cc08b82d082a7037441b8fbb0382009c0a984991f7a0e0c189415381ba20c47e4882b1f9620dc7dd879f0d7a009c411806d1cce10cc8c8868b1e7200d404688c5145e0b9c2b987e1022f21f415f40dd80da045c12181171f7601b47338f5900c203747e5918906f60d047df81cb05c2126c24f897f130e3ef400290d523ce232401c9207148e062c0448fb71e72054c091812100fa3b1c783804f1885) (q (ReplayFast.packedGroup 6 0x3f5c737823f1fa50196197837c806f41a474c8065006d04ce08d863d055619f434186e10db615540f88135043a1a0433f8133204600fc3418681026e0bc40138267028a3b4209bc6df0db604dc12d80410d0619fc38287b70f6a0bb48ae82f8826f09541ab41338c7a1a0c37086db0aaa131409a88bd00821a0433f86690265001e33e867f211e001c11f8eba826b010436d86e10dbe192c17a80290c7a1e4a01bc03724e24982099c0db024208a42bb8e6b138e3a32098cf37067e1a943cd818c81e703cc3468e1d19e62dfa094cc5f1a7a34bc7a58d348243048474d82291d49048613980db20d9046e36d86e1023625b208ec6a50669018e03180611edd045e08b8e9504e6419208bc0db04523a72077c0ef20e504267fb823f1ff5010611982370d061b8402041018f82270207bce7f047e409a077d083047e3aaa067c6db019e096c340867f0dc21b7c32580ef15d20abc6d180f7232624dc14e8d9081ef03dc36f86810db6033c37080ef15d20abc6d1867f0a260404119823500860a1441a8e8a8203090480c40f78dc20272077c6db038e033e00181c30dc20a441548ae081831f2c6b5864b004b009400e89bc815310cc27a891d0de62b3a04ac63d086500a60e180288087010c8438eaf047e41da044cfb9138221da03cc3e717a1015684a82592105014e0028917008a3a52021c04320da094c74d40438512014a01ec2e5028210aa012c64d0882130a00dc3c1054900467c182131f01000e001801b081600441528131081a0b6c01f809480071034205803f03de000c01e80211135000e0f780030816103416d816700860dac15980a7242e0c5c58b9223004a02248984043881a0b6c205804304d2006c18283df053600fc1a983c323b9010e001840b002205a41524003881a0b6c205803f0052004415281e90086226c00181ef02ce015431581fd04d1000e021840d081600fc44d82db03d20a6c00d8305014e0acc1b4802900220a9409881df15ea0e1c03c8269080e000c12180ff0f1e3c7a02ac29b0816103416d803f06a60f0c0f4801b060a010c1ef82b306d24772021c40d05b6102c01f8353005200441528021061602a41c581df014e46cc37482750571006e0dd840a802300440f4801b03de056402181e504d1010e0dd8305081a0b6c00d81ef026a03dc1a9401b8036096c00881e9081a0b6c0218269083a0154182803d01820aaa02ac1090431010e20682db07ba00440f480550556010c18280c1873a0a6a021c01103d2103416d83dd00aa091c00d825b0782097444082190566079c07783ff13b624ec39c881f10f60c2c1a985bb0182075415c86fd008609fa02ac307081a0b6c01f816706a6008451182b302da2a0a00dc40b00360acc20682db007e06ec1a981d10609006e02a801b05550156010803d860e060a00dc01b05361d7400881e9081a21e402a821906a61ce407790bc803710344674011802204041a94011881a0b6c06782b306d200f4182801b0556004412d83db07824c8c70e893912760ae485f90c7154e239c18582cb0c56098414d8623145606c413480ef0eaa08947aa403d803606ec155401b803607bc20682db06ca00f4067c0111102096a01ec40d05b60acc3db81368023103416d801106ca07bc0ac840d05b600441b281ef07b60b5c0b689fc80231c1420682db10aa21441ed83c105aa131c09e89391276176c3048e3d02da244c89f90c710b2045c08e82690d96091c43482a1007a24c41518679015e0bdc39e87411f46232c00880ce823b1eb420682db07b6131c49f9107127242fc090873902521d9c00882b305560844419811c8243103416d83db098e24e485f875d1bee102c08ec1bb060a2a9c1854117881a0b6c1e0870507b6131c49d90c710b224fc8838939197a04f40b68e3d0baa175c16a81f30692045c134811d048a0924090878706961ef43d982b3118e403c4d489bb025204cc0f983f50e960b14166802901de0aac293857d0a1504ce3b4876707ea0b1401482ab0d920a42094c7390ed21d9c28986bd0eb2008414d81290551048620682db07821c141ed84c71276431c42c87ad127e441c09e816d1c7a07bc09087390ed20a6c53882a8824307bc08e824505aa103416d811704d207cc1fa82c50052056208ec2d5081a0b6c38283db098e24fc8838349078224ec8638859227e24e409e85db0bae214491a8151126209ac01e82f70cf2047433c82d503ba23c47d1873b053504761a488dd1f46480a08bc70507b6131c49f910706920f0449d90c710b244fc09e85db0bae24e442886cb0ef6091c434803d126219e417b81dd11e23e8c39e86ee820300fc20540f1943a223a06ec63d0529027e3078f70811315342a8840a81073a24090903a81030e5c2cf859b1f3d01be72582171dd101b60368f2704823c92036c21304b23c8a033cee307323ba202fd079211208fc75840539d4a086c757404180824c5c2cc804100a602043568067004e26f4009806f24aa017c73d8e61008a01b472b857902aa40241a1406d80be1ab44de801324aa39ec33d8045117a39c47308e83003e49ac0e4806d01123a240418e87064a05ea044ce711c9e211488787791d0a0b1c14f82631a06151c2118cf080db017c35689bd0026495473d867f1d0e15dc044806c810715dc1a286a50f3629644ea8c6913a2) (ReplayFast.packedGroup 6 0x4f472e80191cc5016e0318087117e43540fd82171ff9003e21984cf15d21f844be904315c22c8c154813d042e4262005c0ef038e01240d28195037e05940058433052a136c34384ef087611848fa802f0342069c3e0856b0136284437a80bb001e0452005c19502ca009c024819100a603bc37e884d0cfa0884119822d06fe0e1c005805b158216c4049887109b2282c37a816a80b71bf40059291098a4814230805b074a337c591903920463a1c7f782b11f91016e0d281c70ad635742fd84bf09be016a013c1c1004e01240d281911fca07542b28a07236d009e1c38053071e01240d28129032206541b181bf01de1bf439b837f021e19f41108233045a002c013887109b2282c1eb84bd0dea0ce2013c67d025216c43569205142244540b383ef015225f423082ad07b2009c0328eef1dea006478d4129838e43aa087c43309de1a1c26d82950e6e071c0d28a11040e44b407f87a50f82043c4be83d900ca04a41e982911e4e085c7284207852a10cc3438a11034a071c26d91f509de0594230843b013600bc03586f501761e9408a404980420122101ca3715d901260e0804882cb2ab496c41239db240e40918e868237059c0898924809306540e38e010092059c07f8433212201e60e2842080930e1c0ca811b08661a1c39686f512921ccc0c881bf01de14140e7845113de01e416783f3009101e60df8195023603bc2198687032214140e7845113de005c6ff88d30e5a1bd44a482950e660d8c02986fd02561e2c11e828100f22b7c5748b2315c22b5428c8743214101e60e38dc122720f6403281291a2605941018f9900f1080e2ea8b4682533b0479681231ca9046e7008733032206541b181bf00a603bc33e81ff0e5a0dfc1c3822d0466088432e86f30a0a0b7c0e781b107de045408d87c1244e3afc1018ade823704540e7897d07b2046c5758209081e04a208dc115040e2b7c60880f30236149c6044207822a080c07982070237046c4138f2c840f146c2988d551b4a38746c8420395d22b8456a8519156107f63c18e010156059a0fcc0e9016642ea0fbc1c310ed07d684582731d6907ce0e3915a832707cc120819283e7412c1149050817302e41098259210902e68458241212d000e05c80028297052c0014145828a000a04ac095000507c67a38002807f00fc00140a98152000a026c04d0005042e085800283df0c6400141eda336000a09fc13f0005035e06b800283d3247400141e7a32e000a0f2cd890005078620c800283bb224c00141db876a000a0ebc3a100050756782800283a324dc00141cfa4ca000a0e5c94d0005071e3138002838b182c00141c38c52000a0e0c87d000506fe0df80028377151c00141b58a82000a0d9c883000506c631d8002834b18340014193813a41220c6c63d0005062e20b800282af04d410b8156830f000c31388412379060e001860d0d523da4857875a82373eb47a8811b214505f63259220828301dc8d540298052050456f416d8962106a06ec0dd000505a6136800282cf001c3754159941646f20a9c21720510546460808c829f01ec4bc414d801e04943e040b9817202c41b8414b8ada09ba0a2c883028a070c5754145878645cc49c90bf14da307a095c37f01ee207400188831a52288c39b83f1041a189c0df928f1bd602ac0e1863d022a27ac1d1804f0256087475f8aeb164606ca0a0c43100522ba209eceb704263aba09bc217042639fa09ace81050a40ca099c1a1033e00ba098c2850482027474940f781ee375208dc019000903de45e881d01ed044e003910e821310cc20980ff81fe38e410b8dce81ff0a141098dd081ef0dfc1ae40ef8386000a06fc99b000e08ea068c3db1bc9033e0038f3480e32cb407f8b0e80cb03cc281405f910e000a029c1c50005011612790cf0585010e31785fa8083044c06f403f8c1a2282014c29101ca3042003c0cf0d021b840038029043a088c45e80f680531a0c0678007000a0104340867d0cfe1b84325802920ae41cc84e8fff008a498447890d5007e3c246568eab1e52481c09e886d01cd00fe06780070cfa00a434086e101de08d40994029800e010406786830d0219fc36d86e10236363c4368297005200fc0218108807f40348259051046a00fa021c04300a608d4032805f11e20cfc35281f880a7409c81d8071105204c2021d039046a010a014c6db0236363c14b886d0d06033c003800500821a0433f86e10dbe192c3348f09262e26f402982f50b32017401482cf01a204d447f8903225e26340ed81dd026e41647c8905b0d4a1e6c1a287fe81a33fcc8008f6f200620a41a080d0826b07dc0fd86a520b60cf47d6411b8d06033c003800500821a0433f86db0dc21b7c3258669026a3c2465689bd00a60bd4014811b0272050409e8f1f1e56123c77e414181b639d209ec06901b63ab209ccff720ea01a4790411b91fe44bc0ee811b11fe44bc77c825d03ba076c09b80db1d1d04de18892fd1dd504d606786810dc204cc11a81168267406c114902682374c6c82540f781ee406a084cfeb021208d473a4065800a014c02192612096414401fc23f1d1d001e08d80070c7a0aaa01bc3a71231001e0a5811b00821a0c340867d0db61b8436f8669026a22f431e82ab0aaa00fc2628133000e01942b980371d22414c11f904c806f04dc4e38036826f)))) (q (q (ReplayFast.packedGroup 6 0x41e486a882b0301013605580e5098a375c10a82270f2e0b1c55881111a02108c80d404b8156025c05081c7005e15b402d814a807b1d7c0028293051e0f3411882e317e600f40ec8be0809309641cc9064804f2af40954025804a1ab402f8166804b017c01280270b6100ae57c8b6d028a2d12013c113070e37aa012c02302e6000c0e380ef031e2b042d885e90bea17dc355886d00be046c257868103a620fc22880cb16364bf43ea402380be002e2b281c5038e002c011818f02ea46f47f286b7004e012407f81090f8210cc01281da804f008c7f281c7237a05d40bb818f0016000c2308653004e10cc21e81d2804f068435b81c524e6074449e86650399008e2b281ed004610fc0e781c5038e2b0424e846103aa2784035819722b613044d981c10055008e2b281ed039e002c0e38049009a07bc56080ff002a004c716915a801715940e3800b2522073c0f68049088646f456086b71e120422005c565038a071c0c7817702de46f40058833086e07ac49e84328017071c0c78565009203fc219813f088212f40ac4003838e017c010802700f2000c2b28833255a073c02481a7031e03fa001c1c10046000c005867d0d0e10cc0c7864b1bd63c22011c053004e000c39480790d12002c33e86870866063c19880c30042008c07784ad03260c746898b23106a0412001c027000613640258875009e16c40df80ef13de009c07080130e3201e402f86b314221d6c3d583a9028d013e01381c709b201e40278a110ad60ee4049404f804e13642d8404b804e071c0d2800309b201e40df80ef031625f408a83af0f56445494d91f5009601d486f404b8006009c070800b074607a2018c2a9055e2ba2001c00300a6009c010805f001603bc1eb872f222e1bd440f80310026012c036807100ae066c0278efe80e3002c050819680db09e40c582ef0fe201b2025c04b035219bc054406d84f2037a018c053038e009c0d2802100be12f48fa881f0dea0f5c13c800b01de03ec0878cd11b160fd443882ef006200bc2d88197234a3c22018c279003a1fc406f400380a6009c010805f00f2008c00581bf01de1bf40b081b71dda043c2b08123003a00c413c911700da01c400184290156031a038c05f0e5e1bd488b8279003a17dc2fa8053004234a41838023001606fc07780bb22ea049417787f1084e169c7b380ab00e2393c7878f0b12523c72038c20900e2020c417817e824b071c01381a5029a0fd416482cd043a12b2036c161021e17d403c80270042017c00581bf01de059c4de912d052a064c0f4831d031e20d415683310b6201b410a822710e243141044031803a00c2091c02700f23bb40db8161005e048c88a84d900e9048e005802700f23bb40b080530042043c2fa8561004603bc37e80e303d210a489680a3018f065c0b18019054a048c09285cf018e2fb2092c3df073a3e643038c1682472fdc1ce8c2080332bac56d8aed00322b8a087c027038e024e043802100be071c01785ad08c20194024912d0865021e0d281a1220101e6010868510c201e409487e080f3071c013802100be21843428565237a20648bd8161165205e412b804905820422013c02100be002c0778079004e29a203cc07900a62fa4077805300f22b6c029807917d601e402f805317e6008c077805300be008403c808717ea002c0df831b175207041fa873303fe07f446f82cf202e061441a8122810f03bc029805f00f2021c010800b20aa2fd2043c08715be30442938d48810f021c57485191679021e298851b1aa9009e43085050e66009c0bb83d1076e0b7c13e832a80f3008c1ef802100be1bf403c81c1010e0c8407a862314da23a447690bf218e450449c83150e720f3c61f840306d2207c5f2408787be1ad42008939217e37cc190407981de2b7c02f8ae900460f7c0e08202804f071c03c4023837e03bc568802300be06fc02981c116ee2e145c483c316f628dc72383db0e72207c5ba4023837e03bc5688027038e16bc02f8021021e009c043867d025e024c90281a5001603bc37e81c7032e008c09285fa8047008c77f4093834a071c25784db09de10ec04985fa825f071c90f85ac821f021c01380ab038e10cc277843b034e024e0978dc0810f071c013802100be0124560806501fe069c2194065838e016e34e85ae8093071c0b381130531009e010805f037e014c07786fd0aca012401380f703822dfc02d829d18d5016e5bf805b15f22bec031c0d115e1016e5bf805b053a326202dcb7f0c0e0c344f89107170a0b645c34049837e15945bf802100be002c07786fd14d207045688b7b170a2e1c5c486090a621ed48b38fe2804f15ac2b2802100be002c0df80270b4e117c23091151fa2012490f81ad170d0126029802100be15ac1d28565222a3f442d385f70bd2002c0df80ef038e16645c381ad0cfa284c0a6881f05de1fc47b392e718ba2bc42938c568063445486f81710229009e05584af085206fc2b28b7f0ad61584010800b0dfa065c0b28163074a2e1c5c487b5018d00661ef8046801f15940f6400b80be002c007884d0235003e0058049032a10cc14a80ff09b604fc8968013137a008400581950866014c0778027009203fc26d813f225a00c43438295038e069c2b58a11099e06943e08ae903221a4c35d8157001e1cac43082ef052e2b84154800500b6) (q (ReplayFast.packedGroup 6 0x10e403281bf011d00fe01790df016200fa047c1c301de01a41fc81b30382236c1c9805680e7093c10082cf0589019621d8439036a069443680650cba195437b808b01b200bc039800d00fb010c2d88570801b03bc0d981c100d20fe4006805680e7070c0778069038210e40da808b01b210ec1fc81b3034a023c03e80f100e60edc0d7805680cb017c0778875087606d407c86b30eb603b407f814f00f60ab403240ff80be03e421d88750d661d6c12790df08c20b3c0de40ed81e21fe407640f981f606fc07c40fb90ea10ec0da825121be028c0e1805f052a10243ad824f059e050a07cc0ef036a119407c82ad12f2019207cc0ef10da46940208ae481d303bc57680ef1646039442c89f5117603bc5688aeb216e2b5a072c0ef2415038e0e181a5036a10dc54581eb02de07b206fc0ef15c101a60778068802b03bc00a40db836a041a042c1b5010900a6256802881af07141fd4043833a010a065c05317d103260e2858c8187030c063c1b317e9030e0e181c117ee27c44b08beb041602f40618923098a0144167886b17a62efc1798367018e1ce453140c78e0627148f640c597d625a44af90c7018e030c06240c7818e0a940e08bf70416177c05e886b177d031e6ee80c583822fda052c1df070e0f4402f83af25b60d8419581770149030e5f58ed71751030607784c516ee2a544f8896116fa082c76b80bd083e21ac5b840bf80be30f205dc05f1839015602a8820816f0f0c05f40b5832a0a52059c1f504b2085c75140af81de0452056c433028212b2053c7c1111502860c68028813b070c869409381de038a047c1c708c22d22045c1a50136445498f408387862f9203ac137026900f6257803c80e7069442f809b003e12f49274011815600440ca807301de014c02f800f018a06cc120827f042640a41af846b1ece01d4041401180220654039818f011e022c25080ef00a6003c06283eb031e00440ca8073011e022c250805301de003c062928101260e24814859d1f05023e00880ef00a6129c24e800f09ca0312008c18d00a603bc00780c500e640cc12c902706be40ec2cf801080e703bc029808f0156166407c805f00e60102049d0190b3a3df2047c00f0189022e80d9033201a0e247a14083966a0a4469d407983562b4203ac19506b901ce420811280e31ab40b3406d80a601ae07780c480d3014c56d4067831e0792032c1a509ed018e0e3824c80af2b8c00c805680b72dfc02bcafb15e6018c57c40558ace1e7c0f2404d80aa02e43af90810b3a3eaa00ac1e315f10006000827300290006000818d002a0a1484140158002063475082411d550006000818d013a036c7554001802a013402d805700ce22f4802800101de0a1484a806501ce01a4488859f1f5d01a635285991f5e0d140478903231a26348cc8a591ea649d4852406780ae005400086ad262e447c0099255027e135c033802280af013483d86ad1f364c5c2cc88bd1ff200540d2800100ae06ec0b3882300ce1f04073811d0f36211c83e4067838e052425e86df0135015e033805a802b013402d8001002a41ec02b8067850a41ca02bc0ef0f1e156200acea7038e015c0f08015002626f4716864b0892456c0ed405b809a3a6475986810d5a016c045844c80b71ab43408001262e447c45e8cad002639dc7299221027e135c26e8eab030e393408f8647015e234475c404d8002085c74c80ef04263aac0268ebb24ea397c0338065117a039c73b805b0b32241c73240678d162894226801500263a9c71681f2809b084c7558001009a039c2d480650d6e270402b89bd00260782032c1a509ae0402026c0ef117a39dc02d8599009a399202dc9110b3e3992026c8250099015e060846c809f277c8c9864b065901363cd811c808b22f4022404b8d52059a024c04904e6054a024ce7d04b23a0201ec131022d00ee436929a805300a41098048805300a4120809d20cd00a602d9070801f003c0c68028801f063404b865b001e02ac07b80a1032a063c029800300763f942d88ac10296133c86c87d5005e0cc405980d9038221c40b5403b8156025c32d80a1031e26f406b817c8053000c00780ab038e2a2c03285ac801f06340074025853a2dfa007c18f015602840f0800f004a00ec0108c13053a302a012c021031e02ac05081e1032a014c0778adf007a00a40ee8adf001e03dc04e80250e6e2c8c026904e804b00a400180250ea203a4025403d831e003c05580f7032a014c077803d20960136575829d165e0da459f404b813a084c83d84cd1dc900f6053803b0156108c571403b815613146eb80a70142000c072803d046a08bc11b894f000a072480d82870846012c12e828f007645b40cc8073016602d40fc88f111ee02b4146817b145e0f540268f1f1e9206247c8404d8b320d0c411882f106a1cdc851831d03621f02025c0ab014e1314072803d046a03a41d68ed4807b02ac04b803d098a375c072804b13060122025c0ab098a375c072803d012e41c41148983210100f605580e5098a375c07b80030096013405b807300ce049c1d680c900920e6445e869d20ea41cc7fb90790ebe00f4115822720961e5c241404d815603942628dd7014e0134002804f00ae22f4024805b8452420202bc4c50732049c84b8ffd1e4e03a4034825d2665013e83a907320e2012445e869d0272) (ReplayFast.packedGroup 6 0x6cc5c3406b810216c403540018186000203ac0c5000101c6060800080df3d2c000406981de053a033c0f30001016602c800080cb04ec000406385b2000202fc05f0641016e02f81c3019d015e1d6800080ab0e74000404f84ca0002026c66d0001012e07789ee8093253c000404594da0002021c0ef0fed01060778f62807b4b2c00040379c220002018cf79000100be02f8504805745c4000400980120002014c0ef12f1008607a8000803f017c399401980be2f8200bc05f1799005602f8bf28027149c000401180be000461e80b7176d003602f8b848017014c063400780be00a2002c0110091000602980ef15b607040df805f01de2ba40008adf07f201e2000c0ef0002001421b8069036607041fc801901de001c5728001036601a41fc81c1037e00ac00284370b762dfa003c0ef000201a40d983f9037e001421b81c1000e016c1c0812a800f03bc0008069038206cc1fc8005086e0062002c05f01de01a400081b3036a07041fc8005037e002c00181e700ae207494d4005800202ac0778007000206d40e080a925fa4a72000c18d037e017c0d98001001603bc03483f9038206cc0068ae48003017c0098021002a046c04a805f01de01a4003801300420a9406f8031002e005408d83f9099e06340018075000a0004177826702e201bc97e89bc802f017c0098021002a046c06e4015801e004e077806907f22b940e081bf0366003613f802a800f004c00a800f00be004c00680070366007a00ac007001a06340754013800e0054006804f0386005400684cf005e207c01b8017002603842228063016221dc1b084e3000500de0778015001a001c03481c107f206cc910864b195a086402b402f80be0034003801510ea260c009802f2442363c1678044805f017c003800d130606cc03b801f80e20252003c1b3038603bc02f8015001a070400f802f019e059c0968007075e0e9c1d8865711f22c8c01e831d024208d41178a91006d00f60e183b3099e4aa41b081a709c6000c537402f81ba017c077800d002a00bc0df93391e7a133c00f806903822ba40c6800f031e2b941988b2301d2042c43680b90ec20132017c00d0141007e00a800d031a02d40e1805f019e06541168233074e0ec41458037255213a401e40158386017c006801f002a46f498b81b3019e0e9c1d8802f046e08b4119828b006e13a4277803c805f070c02f80ef0366070400a800d02ce007c0258de9019e0ebc0208ca9237a191408a82510d5e4c5c501804303ca15a40178097032d010e329818f00fd01060ef8177066500560d981c300d2003400f81d50382010406e80f101120f641fa8015217e24e40728400802b03bc572827f0029010602f80ef15ca2ba487f818d01020354018821116b9007e02f81b3003e00a60c6800a803f07040d9800d003e00a44e080a122f216040e1808701ba461404b88a68053017c41e8112803f063402f81c301de00340d9811310e221b446d801f088611041c984d9073e0a5401480410ad206fc322809710c5010603382948053017c0898295031e015200fc1c303a20224014400d838606d40d9800d086e007c01d804110e23e5c2048fa91042159c0644041801a10dc0da804103e2032404f87190e52159c2b480e101b2026c01780991a3901060e180ef008221dc1ec8de911b606d40068437003e01f43d6803b15ca07040558d1d0136159c884928302c603bc03480e5080224e402190bf021a2a9c577404381de2b62020c05f036a003421b801f00fa21d40568183049e203c1678567037a4a0c0c78168807710dc0d981b5038200ec43680410086019403ec64b0cfe37ea032c7e302ee0dd2021c05f0e022c62020c437036a07c48e6872911d500ee0e183f1086e06d446d887713f60e4c40d8f97222a19fc0f8401f80be00340d981b5001500360e181a5001a007c8fa929b09b210e40e1801f001a00ec0d291f52536204c46d81b5001e1b5c219401f838603bc01d88db003e075c1c981b3038201a41fc81bf00ad007e0e1800d003e067c0da80410cae15bc42f91f1084d01060e1800d003e067c0da804123e20332020c1c301de00ec46d800d0366070403483f902be010c325839300820fdc02b4041838600ec006819f10ee09c42048040808706d404d911508722a2a020c0ef036a3e5c6ff8118807703bc006801f033e0694436887500ca00ec57291ab0086057c13880408087070c006801f034a06d44368065007646ac0e081b310ea010c0cf807c8077070c01d91f480fb4a948f886d7005101960e180ef038206cc006886d10ea010c0da81d70fc2022c20486b3095a01943ea85ab15ca3bec591810a80cb070c077819f0382069426d81a723ea05740af8ae5021609dc9198b228087017c58c83b921ee1cda006c05f00d207040d981b5008601940df800d09ea075c77f86fd11d62c647b680e8801b06fc032886d01c20364006802e80cb06fc0e18065010e010c0da80a30866001c0474065808606d4545872900c9010e21c807d008601960588de9011d010e03e806509b610e40d28043011d01f60e1806500fa024416787cc812310e403e880f049e21d403287190dfa10ec03481c1036617dc3d4856b1eda024414081bd01f61fe4074407d80be03bc436806509b61c640d2875b16321acc07d807d022902c626c925a80cb))) (q (ReplayFast.packedGroup 5 0x2c00285bb000e3ac484d81911f5a3d440aa803500c2000c202808c800f014c0058003032a01ac251909a800b06fc0368005038206cc000802316fe0024013805300022ddc0058001000e03445c440098002002c0d981b90e6e428a003c00116e90016005806d104e20bc00287390382062c0fb83d90016014c0d980af00ae019c78f8f2d070e1cda002c00b0002014c002882f105634ac5bb400580020032001c00b0006015c0044003801600040df80248003002c00380110002084401d80130042000c00b83e50e861dac4e189c5122632f486382a700b200b41ca806d08a63f9402981c117da24545fb40038016000c00080070022084401d802100a60014436801503aa0a745f640158016002613f806c800b06cc00583f500b6062c7978e5b04fe02cc007806c800706cc00083f500b6001c008873900a607045fb80030e0a0a9412782cf00e60fa400240038366000402d80110076004c0c6800b0422425413f800300d9001e00580110002084401d80130042188c02288ed220e1dac39c80150382006a000c011007600843118009000201541ef806f21860a9401b83bf038202f44358bd0800306cc00483f5002200ec0d18053000e032c02f873903822fdc01887030c120a9402882cf11be01cc00c8bd3009200a41f180d70b9e215c8638000803306cc005806d0076001c065805300120fd4008805f0e7207045fb8031054a062c0288645059e2f4c70592bd009201947648bbe800f002c029800700da02ac00c801d0b762fb200cc00b0012093c003806d00a60fd405582cf037a16ec0b48bec800f06cc0058053036a07045fb80090076001c0018bed0c0e0e045e9803d11d2431c4c8928d122a2efc15283bd21e5002600a8017002200ec1f280130c460c6c951804f1c8200dc00480330496034c4668150802f014c5d44015802200ec010862300de430c1ca83bf1c822e940ad8bba8023002c01d8053002a01541528045217e24e485b801700ea00640e08d29020600440214075801600ec0298015008a42fc49c8f5d038202fa02fc03b0042188c03a8b0a8037002c5a390c306d2006c96780828077014c01d4047886e06d4941859315161eb437e8f328077002c01d807710aa02ec152832317d61c1454d83df06b2017c023893b127e2f1460b90c7220e21646618062807706cc005807710aa014c5f583df0786017c8b980471272305c85f800718322a9c5ec803b04fd01de0e08c20803b06cc0da8007086e01dc06d929d015200740494077836a10dc0718d1d040a0e9202bc1b30045002e0df800a809b12e402b804c8017002c0d98077183e01bc0e08c3e80ef) (q (ReplayFast.packedGroup 4 0x131453a89f5117600145b88b7d00e201345b9805118890016000800d03822e2462680030ac629d2001c00100162dec0e08b89000a27144e590c711760c3c5bf818d0006011c0bb840306d62dca002c00b000200141fa800d16fa004c0e08b89000e00240da806304221c143b582a50e72237a004c001000e00141fa800d16fa004c0e08b8900121dac3b687390e0a237c15240098002002c001800503822e2435e80ab010a2dfc06880fd16e9001e000800b000a00345be8013034a07045c4804b0082001c0da80090d7a02ac042829516fe01ec03480d10266029c5ba837f2135002600081b507ea00340e08b890ed61db439c86fd0e0a0a94039803e800f06cc0058001000a0fd40068b7d002607045c480630422005402d86fd0ed6003c07b817118e21ce45ba8cad03160f6c1b4816d141638742208b7e800b0004005800d16fa004c0578b71000e0ba40da802b10da0012003c00103822e2429d89ca800b002c00281bf000e20ac41787f300121ce4000800d1a56072a004c001013a2dd2003c0010016070400285bb037e2dfc0018599000e3ac40048011098a10dc0b48d1d20f200e416989511192023402e885e8023004407381ff03ee40ec00581b3003e08cc141905b014a20d401790a2802300045bd8001001a00043818b888013) (ReplayFast.packedGroup 0 0xdf805300022ddc0298001038200345c48c4d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40543 : (runProg 6 (evenMask 217) (s40543,get4 s40543 0) p40543).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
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
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h44 h64 h75 h76 h78 h80 h84 h103 h108 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s40543 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3026 127),Z7609,(R u1 Z3 1)⟩,⟨(R u84 Z968 84),Z3998,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5152 u14 14) u78 78),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2331 45),(R Z6286 u75 75),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z141,(R u128 (R u127 Z3295 127) 128),Z7770,Z141⟩,⟨Z1136,Z4406,Z1136,Z1136⟩,⟨(R u44 Z1827 44),(R Z5287 u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2551 113),(R Z6823 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z321,Z3501,Z321,Z321⟩,⟨(R u93 Z1293 93),Z4802,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1987,Z5568,Z1987,Z1987⟩,⟨Z2746,(R Z7063 u75 75),Z2746,Z2746⟩⟩,⟨⟨Z529,Z3726,Z529,Z529⟩,⟨(R u84 Z1448 84),(R (R Z5067 u14 14) u78 78),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2170,Z5797,Z2170,Z2170⟩,⟨Z2876,(R (R Z7335 u24 24) u75 75),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3049,(R Z7648 u24 24),(R u65 Z26 65)⟩,⟨(R u84 Z1024 84),(R (R Z4135 u14 14) u78 78),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2395 45),(R Z6482 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3319,Z7812,(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z1169 u24 24),Z4554,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1851,Z5424,Z1851,Z1851⟩,⟨(R u49 Z2588 49),Z6851,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z360,Z3572,Z360,Z360⟩,⟨Z1343,Z4834,Z1343,Z1343⟩,⟨Z2037,(R Z5629 u103 103),Z2037,Z2037⟩,⟨Z2775,Z7129,Z2775,Z2775⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3765,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1476 29),(R (R Z5099 u14 14) u78 78),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2204,(R Z5829 u103 103),Z2204,Z2204⟩,⟨(R u113 Z2927 113),(R Z7364 u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 Z3083 128),(R Z7678 u24 24),(R u1 Z43 1)⟩,⟨(R u84 Z1040 84),(R (R Z4162 u14 14) u78 78),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1755,Z5213,Z1755,Z1755⟩,⟨(R u49 Z2492 49),Z6678,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z251,Z3352,Z251,Z251⟩,⟨Z1194,Z4680,Z1194,Z1194⟩,⟨(R u109 Z1917 109),Z5474,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2639,Z6898,Z2639,Z2639⟩⟩,⟨⟨Z392,Z3618,Z392,Z392⟩,⟨Z1370,Z4854,Z1370,Z1370⟩,⟨Z2067,Z5710,Z2067,Z2067⟩,⟨Z2794,(R Z7229 u24 24),Z2794,Z2794⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z3825,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u29 Z1502 29),(R (R Z5117 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u44 Z2250 44),Z5954,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2967,(R Z7504 u24 24),Z2967,Z2967⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u128 Z3195 128),Z7725,(R u1 Z90 1)⟩,⟨Z1102,(R (R Z4183 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1800,Z5258,Z1800,Z1800⟩,⟨(R u113 Z2517 113),(R (R Z6767 u24 24) u75 75),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z292,Z3422,Z292,Z292⟩,⟨(R u84 Z1239 84),(R (R (R Z4760 u14 14) u78 78) u103 103),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1961,Z5527,Z1961,Z1961⟩,⟨(R u84 Z2670 84),Z6987,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z455 u75 75),Z3675,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨(R Z1412 u75 75),Z4885,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2083,Z5740,Z2083,Z2083⟩,⟨Z2843,(R Z7312 u75 75),Z2843,Z2843⟩⟩,⟨⟨(R u84 Z921 84),Z3860,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1564 29),(R (R Z5134 u14 14) u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2305 45),(R Z6106 u75 75),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2993,Z7544,Z2993,Z2993⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3031 127),(R Z7633 u24 24),(R u1 Z8 1)⟩,⟨(R u84 Z972 84),Z4010,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u80 Z1640 80),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2337 45),Z6382,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z163 u12 12),(R u128 (R u127 Z3299 127) 128),Z7774,(R Z163 u12 12)⟩,⟨Z1140,(R Z4438 u103 103),Z1140,Z1140⟩,⟨Z1831,Z5294,Z1831,Z1831⟩,⟨(R u113 Z2555 113),(R Z6827 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z334,Z3527,Z334,Z334⟩,⟨Z1309,Z4810,Z1309,Z1309⟩,⟨Z1998,Z5577,Z1998,Z1998⟩,⟨Z2754,Z7087,Z2754,Z2754⟩⟩,⟨⟨(R Z534 u12 12),Z3733,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u84 Z1454 84),(R (R Z5071 u14 14) u78 78),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2181,Z5809,Z2181,Z2181⟩,⟨(R u128 Z2880 128),(R (R Z7340 u24 24) u75 75),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3056,(R Z7654 u24 24),(R u65 Z30 65)⟩,⟨(R u84 Z1028 84),(R (R Z4143 u14 14) u78 78),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1712,(R (R Z5175 u14 14) u78 78),Z1712,Z1712⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6534,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u76 Z185 76),Z3324,Z7840,(R u76 Z185 76)⟩,⟨(R Z1173 u24 24),Z4570,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1860,(R Z5435 u103 103),Z1860,Z1860⟩,⟨(R u113 Z2602 113),Z6857,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3581,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1353,Z4839,Z1353,Z1353⟩,⟨Z2042,Z5644,Z2042,Z2042⟩,⟨Z2779,Z7147,Z2779,Z2779⟩⟩,⟨⟨Z743,Z3794,Z743,Z743⟩,⟨(R u93 Z1485 93),(R (R Z5104 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2232,Z5841,Z2232,Z2232⟩,⟨(R u113 Z2939 113),(R Z7368 u75 75),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 Z3091 128),Z7688,(R u65 Z63 65)⟩,⟨(R u29 Z1051 29),(R (R Z4167 u14 14) u78 78),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1759,Z5224,Z1759,Z1759⟩,⟨(R u49 Z2505 49),(R Z6719 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z263,Z3359,Z263,Z263⟩,⟨Z1198,Z4696,Z1198,Z1198⟩,⟨Z1936,Z5489,Z1936,Z1936⟩,⟨(R Z2652 u20 20),Z6951,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u80 Z396 80),Z3633,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1382,Z4861,Z1382,Z1382⟩,⟨Z2071,(R Z5717 u103 103),Z2071,Z2071⟩,⟨Z2810,Z7240,Z2810,Z2810⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3830,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1509 29),(R (R Z5121 u14 14) u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u44 Z2259 44),(R Z5983 u24 24),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2978,(R Z7509 u24 24),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u128 Z3200 128),Z7736,(R u1 Z100 1)⟩,⟨(R Z1116 u24 24),Z4206,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1814 u103 103),Z5263,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2522,Z6796,Z2522,Z2522⟩⟩,⟨⟨(R Z297 u78 78),Z3462,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u84 Z1244 84),(R (R Z4764 u14 14) u78 78),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1966,Z5545,Z1966,Z1966⟩,⟨(R u84 Z2674 84),Z7010,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z3682,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1420,Z4898,Z1420,Z1420⟩,⟨(R u109 Z2116 109),(R Z5753 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7321 u75 75),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u84 Z925 84),Z3873,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1581 93),(R (R Z5139 u14 14) u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2314 109),Z6150,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2997,(R Z7569 u24 24),Z2997,Z2997⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3035,(R Z7638 u24 24),(R u1 Z18 1)⟩,⟨(R u84 Z1016 84),Z4030,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u80 Z1649 80),(R (R Z5161 u14 14) u78 78),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 Z2361 109),(R Z6450 u24 24),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),(R u128 Z3303 128),Z7789,(R (R Z167 u12 12) u20 20)⟩,⟨Z1145,Z4462,Z1145,Z1145⟩,⟨(R u44 Z1835 44),Z5303,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2574,Z6834,Z2574,Z2574⟩⟩,⟨⟨(R Z348 u103 103),Z3534,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1322,Z4815,Z1322,Z1322⟩,⟨Z2002,Z5593,Z2002,Z2002⟩,⟨Z2763,(R Z7108 u24 24),Z2763,Z2763⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z3750,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1468 29),(R (R Z5091 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2185 u108 108),(R Z5819 u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u128 Z2884 128),(R Z7345 u75 75),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩⟩,⟨⟨⟨Z35,(R u44 Z3066 44),(R Z7658 u24 24),Z35⟩,⟨(R u84 Z1032 84),(R (R Z4150 u14 14) u78 78),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1735,(R (R Z5180 u14 14) u78 78),Z1735,Z1735⟩,⟨Z2435,Z6570,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z221 65),Z3328,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1182,Z4604,Z1182,Z1182⟩,⟨(R Z1868 u108 108),Z5444,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2612 113),Z6861,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z383,Z3589,Z383,Z383⟩,⟨Z1357,Z4843,Z1357,Z1357⟩,⟨Z2046,Z5669,Z2046,Z2046⟩,⟨Z2783,Z7165,Z2783,Z2783⟩⟩,⟨⟨(R Z748 u16 16),Z3803,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z5108 u14 14) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2239 u75 75) u108 108),Z5848,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z2950,(R Z7386 u75 75),Z2950,Z2950⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u45 (R u29 Z3115 29) 45),Z7697,(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),(R (R Z4171 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1763,Z5240,Z1763,Z1763⟩,⟨(R u113 Z2509 113),Z6740,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z270,Z3382,Z270,Z270⟩,⟨Z1229,(R (R Z4751 u14 14) u78 78),Z1229,Z1229⟩,⟨Z1943,Z5499,Z1943,Z1943⟩,⟨(R u84 Z2661 84),(R Z6972 u24 24),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z402,Z3641,Z402,Z402⟩,⟨Z1395,(R Z4868 u103 103),Z1395,Z1395⟩,⟨Z2075,(R Z5725 u103 103),Z2075,Z2075⟩,⟨(R u127 Z2818 127),Z7270,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3843,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1531 93),(R (R Z5125 u14 14) u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6006,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z2985,Z7523,Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u128 (R u127 Z3244 127) 128),Z7742,(R u1 Z104 1)⟩,⟨Z1124,Z4334,Z1124,Z1124⟩,⟨Z1819,Z5271,Z1819,Z1819⟩,⟨(R u49 Z2526 49),(R Z6806 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z302,Z3488,Z302,Z302⟩,⟨Z1254,Z4772,Z1254,Z1254⟩,⟨Z1971,Z5556,Z1971,Z1971⟩,⟨(R u113 Z2708 113),(R Z7054 u75 75),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z495,Z3688,Z495,Z495⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R Z5059 u14 14) u78 78),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨Z2133,(R Z5766 u103 103),Z2133,Z2133⟩,⟨(R u128 Z2868 128),(R Z7326 u75 75),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z934,Z3877,Z934,Z934⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5143 u14 14) u78 78),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2319 109),Z6190,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3008,(R Z7576 u24 24),Z3008,Z3008⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3042 127),(R Z7643 u24 24),(R u65 Z22 65)⟩,⟨(R u84 Z1020 84),(R (R Z4123 u14 14) u78 78),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5166 u14 14) u78 78) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2383 45),(R Z6462 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u76 Z176 76),(R u128 Z3308 128),Z7805,(R u76 Z176 76)⟩,⟨Z1160,Z4496,Z1160,Z1160⟩,⟨Z1845,Z5310,Z1845,Z1845⟩,⟨(R u49 Z2578 49),Z6843,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3543,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1330,Z4827,Z1330,Z1330⟩,⟨Z2033,Z5606,Z2033,Z2033⟩,⟨Z2770,(R Z7113 u24 24),Z2770,Z2770⟩⟩,⟨⟨Z618,Z3761,Z618,Z618⟩,⟨(R u29 Z1472 29),(R (R Z5095 u14 14) u78 78),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2189,(R Z5824 u103 103),Z2189,Z2189⟩,⟨Z2893,(R Z7356 u75 75),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3074 u64 64),(R Z7664 u24 24),(R u1 Z39 1)⟩,⟨(R u84 Z1036 84),(R (R Z4155 u14 14) u78 78),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1750,(R (R Z5185 u14 14) u78 78),Z1750,Z1750⟩,⟨(R u80 Z2476 80),Z6606,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R u65 Z233 65),Z3337,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1190,Z4656,Z1190,Z1190⟩,⟨(R u45 Z1873 45),Z5457,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2616 113),Z6874,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u80 Z388 80),Z3614,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1362,Z4849,Z1362,Z1362⟩,⟨Z2050,Z5700,Z2050,Z2050⟩,⟨Z2787,(R Z7203 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R Z776 u75 75),Z3818,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u93 Z1496 93),(R (R Z5112 u14 14) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u44 Z2244 44),Z5866,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2961,Z7493,Z2961,Z2961⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3180 u64 64),Z7709,(R u65 Z71 65)⟩,⟨(R u93 Z1088 93),(R (R Z4178 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1788,Z5252,Z1788,Z1788⟩,⟨(R u113 Z2513 113),Z6754,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z283,Z3399,Z283,Z283⟩,⟨(R u84 Z1233 84),(R (R Z4756 u14 14) u78 78),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1953,Z5506,Z1953,Z1953⟩,⟨Z2666,(R Z6979 u24 24),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z421 1),Z3647,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1408,(R Z4876 u103 103),Z1408,Z1408⟩,⟨(R Z2079 u103 103),Z5734,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u127 Z2831 127),(R (R Z7308 u24 24) u75 75),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z905 u20 20),Z3854,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1553,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1553,Z1553⟩,⟨(R u45 Z2300 45),Z6046,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2989,Z7540,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u128 (R u127 Z3291 127) 128),Z7746,(R u65 Z126 65)⟩,⟨Z1132,Z4352,Z1132,Z1132⟩,⟨(R u44 Z1823 44),Z5281,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2531 49),(R Z6818 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z314,Z3495,Z314,Z314⟩,⟨(R u93 Z1281 93),Z4781,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,(R Z5563 u103 103),Z1975,Z1975⟩,⟨(R u113 Z2720 113),(R Z7058 u75 75),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z505,Z3716,Z505,Z505⟩,⟨Z1443,(R (R Z5063 u14 14) u78 78),Z1443,Z1443⟩,⟨(R u44 Z2151 44),Z5783,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2872,(R Z7330 u75 75),Z2872,Z2872⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z3978 u14 14) u78 78),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1606,(R (R Z5148 u14 14) u78 78),Z1606,Z1606⟩,⟨(R u109 Z2326 109),(R Z6258 u75 75),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3020 u63 63),Z7592,(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3028,Z7610,(R u1 Z4 1)⟩,⟨(R u84 Z969 84),Z4002,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5153 u14 14) u78 78),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2332 45),Z6350,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z148,(R u128 (R u127 Z3296 127) 128),Z7771,Z148⟩,⟨Z1137,Z4410,Z1137,Z1137⟩,⟨Z1828,(R Z5288 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2552 113),(R Z6824 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z323,Z3503,Z323,Z323⟩,⟨(R u93 Z1299 93),Z4804,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1989,Z5569,Z1989,Z1989⟩,⟨Z2748,(R Z7064 u75 75),Z2748,Z2748⟩⟩,⟨⟨Z531,Z3729,Z531,Z531⟩,⟨(R u76 Z1449 76),(R (R Z5068 u14 14) u78 78),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨Z2171,Z5802,Z2171,Z2171⟩,⟨(R u128 Z2877 128),(R (R Z7337 u24 24) u75 75),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3052,(R Z7649 u24 24),(R u65 Z27 65)⟩,⟨(R u84 Z1025 84),(R (R Z4138 u14 14) u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5172 u14 14) u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2397 45),(R Z6486 u24 24),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u76 Z182 76),Z3320,Z7815,(R u76 Z182 76)⟩,⟨(R Z1170 u24 24),(R Z4558 u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1854,Z5425,Z1854,Z1854⟩,⟨(R u49 Z2589 49),Z6852,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z366,Z3574,Z366,Z366⟩,⟨Z1348,Z4835,Z1348,Z1348⟩,⟨Z2038,Z5633,Z2038,Z2038⟩,⟨Z2776,Z7137,Z2776,Z2776⟩⟩,⟨⟨Z724,Z3767,Z724,Z724⟩,⟨(R u29 Z1477 29),(R (R Z5100 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2209,(R Z5832 u103 103),Z2209,Z2209⟩,⟨(R u113 Z2928 113),(R Z7365 u75 75),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u128 Z3085 128),(R Z7680 u24 24),(R u1 Z44 1)⟩,⟨(R u84 Z1041 84),(R (R Z4163 u14 14) u78 78),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1756,Z5215,Z1756,Z1756⟩,⟨(R u49 Z2493 49),Z6681,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z257,Z3353,Z257,Z257⟩,⟨Z1195,Z4684,Z1195,Z1195⟩,⟨(R Z1920 u103 103),Z5476,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2645,Z6907,Z2645,Z2645⟩⟩,⟨⟨(R u80 Z393 80),Z3619,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1374,Z4855,Z1374,Z1374⟩,⟨Z2068,Z5711,Z2068,Z2068⟩,⟨Z2797,(R Z7230 u24 24),Z2797,Z2797⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z3826,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u29 Z1504 29),(R (R Z5118 u14 14) u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u44 Z2253 44),Z5958,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2970,(R Z7506 u24 24),Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u128 Z3196 128),Z7730,(R u1 Z91 1)⟩,⟨Z1105,Z4194,Z1105,Z1105⟩,⟨Z1811,Z5259,Z1811,Z1811⟩,⟨(R u113 Z2518 113),(R Z6771 u75 75),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3427,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u84 Z1240 84),(R (R Z4761 u14 14) u78 78),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1962,Z5529,Z1962,Z1962⟩,⟨Z2671,Z6993,Z2671,Z2671⟩⟩,⟨⟨Z459,Z3677,Z459,Z459⟩,⟨Z1413,Z4886,Z1413,Z1413⟩,⟨(R u45 Z2084 45),Z5741,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2846,(R Z7314 u75 75),Z2846,Z2846⟩⟩,⟨⟨(R u84 Z922 84),Z3861,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1565 29),(R (R Z5135 u14 14) u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2306 45),Z6118,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2994,Z7559,Z2994,Z2994⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3032 127),(R Z7634 u24 24),(R u1 Z9 1)⟩,⟨Z979,Z4012,Z979,Z979⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z5158 u14 14) u78 78),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2356 109),(R Z6402 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z164 u20 20),(R u128 (R u127 Z3300 127) 128),Z7783,(R Z164 u20 20)⟩,⟨Z1142,Z4442,Z1142,Z1142⟩,⟨(R u44 Z1832 44),Z5295,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2556 113),Z6829,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z340,Z3528,Z340,Z340⟩,⟨Z1315,Z4811,Z1315,Z1315⟩,⟨Z1999,Z5578,Z1999,Z1999⟩,⟨Z2755,(R Z7095 u24 24),Z2755,Z2755⟩⟩,⟨⟨(R Z536 u12 12),Z3735,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u76 Z1455 76),(R (R Z5088 u14 14) u78 78),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨Z2182,Z5811,Z2182,Z2182⟩,⟨(R u128 Z2881 128),(R (R Z7341 u24 24) u75 75),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u44 Z3060 44),(R Z7655 u24 24),(R u65 Z31 65)⟩,⟨(R u84 Z1029 84),(R (R Z4146 u14 14) u78 78),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1723,(R (R Z5176 u14 14) u78 78),Z1723,Z1723⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6538,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3325,Z7844,(R u84 (R u76 Z187 76) 84)⟩,⟨Z1177,Z4578,Z1177,Z1177⟩,⟨Z1863,Z5438,Z1863,Z1863⟩,⟨(R u113 Z2603 113),Z6858,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z380,Z3582,Z380,Z380⟩,⟨Z1354,Z4840,Z1354,Z1354⟩,⟨Z2043,Z5645,Z2043,Z2043⟩,⟨Z2780,Z7148,Z2780,Z2780⟩⟩,⟨⟨(R Z745 u16 16),Z3797,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z5105 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2236 u108 108),Z5844,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z2942 u125 125),(R Z7371 u75 75),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3093,Z7689,(R u65 Z64 65)⟩,⟨(R u29 Z1056 29),(R (R Z4168 u14 14) u78 78),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1760,Z5230,Z1760,Z1760⟩,⟨(R u113 Z2506 113),Z6723,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z266,Z3372,Z266,Z266⟩,⟨Z1199,Z4700,Z1199,Z1199⟩,⟨Z1937,Z5491,Z1937,Z1937⟩,⟨(R Z2653 u20 20),(R Z6959 u24 24),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u80 Z397 80),Z3635,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1383,Z4862,Z1383,Z1383⟩,⟨Z2072,Z5720,Z2072,Z2072⟩,⟨(R Z2813 u63 63),Z7248,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3832,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1527 93),(R (R Z5122 u14 14) u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5990,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z2979,(R Z7510 u24 24),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3209 u125 125),Z7737,(R u1 Z101 1)⟩,⟨(R Z1117 u24 24),(R Z4222 u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1815,Z5265,Z1815,Z1815⟩,⟨(R u49 Z2523 49),Z6797,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3463,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u84 Z1245 84),(R (R Z4765 u14 14) u78 78),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1967,Z5546,Z1967,Z1967⟩,⟨Z2675,Z7013,Z2675,Z2675⟩⟩,⟨⟨(R Z483 u12 12),Z3683,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1426,Z4899,Z1426,Z1426⟩,⟨(R u109 Z2121 109),(R Z5762 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7322 u75 75),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z926,Z3874,Z926,Z926⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2315 109),(R Z6185 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2998,(R Z7570 u24 24),Z2998,Z2998⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3037 127),(R Z7639 u24 24),(R u65 Z19 65)⟩,⟨(R u84 Z1017 84),Z4034,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u128 Z1650 128),(R (R Z5162 u14 14) u78 78),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u109 Z2363 109),(R Z6451 u24 24),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u76 Z172 76),(R u128 Z3304 128),Z7794,(R u76 Z172 76)⟩,⟨Z1146,Z4470,Z1146,Z1146⟩,⟨(R u44 Z1836 44),Z5304,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2575,Z6839,Z2575,Z2575⟩⟩,⟨⟨(R Z349 u103 103),Z3536,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1327,Z4819,Z1327,Z1327⟩,⟨Z2030,Z5601,Z2030,Z2030⟩,⟨Z2764,(R Z7109 u24 24),Z2764,Z2764⟩⟩,⟨⟨(R u76 Z605 76),Z3756,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1469 29),(R (R Z5092 u14 14) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2186 u108 108),(R Z5820 u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2885,(R Z7347 u75 75),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3067,(R Z7661 u24 24),(R u1 Z36 1)⟩,⟨(R u84 Z1033 84),(R (R Z4151 u14 14) u78 78),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1736,(R (R Z5181 u14 14) u78 78),Z1736,Z1736⟩,⟨(R (R Z2459 u16 16) u64 64),Z6578,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3331,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1184,Z4606,Z1184,Z1184⟩,⟨(R Z1869 u108 108),(R Z5446 u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2613 113),Z6869,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z385,Z3591,Z385,Z385⟩,⟨Z1358,Z4844,Z1358,Z1358⟩,⟨Z2047,(R Z5682 u103 103),Z2047,Z2047⟩,⟨Z2784,(R Z7175 u75 75),Z2784,Z2784⟩⟩,⟨⟨Z750,Z3806,Z750,Z750⟩,⟨(R u93 Z1491 93),(R (R Z5109 u14 14) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2240 u75 75) u108 108),Z5860,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z2953,(R Z7390 u75 75),Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u45 (R u29 Z3125 29) 45),Z7700,(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),(R (R Z4172 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,Z5244,Z1765,Z1765⟩,⟨(R u113 Z2510 113),Z6743,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3385,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1230,(R (R Z4753 u14 14) u78 78),Z1230,Z1230⟩,⟨Z1945,Z5500,Z1945,Z1945⟩,⟨Z2662,(R Z6973 u24 24),Z2662,Z2662⟩⟩,⟨⟨Z406,Z3642,Z406,Z406⟩,⟨Z1401,Z4872,Z1401,Z1401⟩,⟨Z2076,(R Z5726 u103 103),Z2076,Z2076⟩,⟨Z2820,Z7278,Z2820,Z2820⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3847,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1533 93),(R (R Z5127 u14 14) u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6010,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z2986,Z7526,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u128 (R u127 Z3245 127) 128),Z7743,(R u65 Z115 65)⟩,⟨Z1125,Z4336,Z1125,Z1125⟩,⟨(R u44 Z1820 44),Z5275,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2528 49),Z6809,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z308,Z3489,Z308,Z308⟩,⟨(R u29 Z1255 29),Z4773,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1972,(R Z5559 u103 103),Z1972,Z1972⟩,⟨(R u113 Z2713 113),(R Z7055 u75 75),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z499 76),Z3689,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1440,(R (R Z5060 u14 14) u78 78),Z1440,Z1440⟩,⟨Z2136,Z5771,Z2136,Z2136⟩,⟨Z2869,(R Z7327 u75 75),Z2869,Z2869⟩⟩,⟨⟨Z936,Z3878,Z936,Z936⟩,⟨(R u93 Z1593 93),(R (R Z5144 u14 14) u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2321 109),Z6214,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3009,Z7580,Z3009,Z3009⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3043 127),(R Z7644 u24 24),(R u65 Z23 65)⟩,⟨(R u84 Z1021 84),(R (R Z4130 u14 14) u78 78),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2384 45),(R Z6470 u24 24),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u84 Z177 84),(R u128 Z3316 128),Z7806,(R u84 Z177 84)⟩,⟨Z1161,Z4500,Z1161,Z1161⟩,⟨Z1847,Z5419,Z1847,Z1847⟩,⟨(R u49 Z2579 49),Z6845,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z353,Z3563,Z353,Z353⟩,⟨Z1332,Z4829,Z1332,Z1332⟩,⟨Z2034,Z5612,Z2034,Z2034⟩,⟨Z2772,(R Z7115 u24 24),Z2772,Z2772⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3762,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1473 29),(R (R Z5096 u14 14) u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 Z2197 44),(R Z5825 u103 103),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u49 Z2895 49),(R Z7357 u75 75),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 Z3079 128),(R Z7665 u24 24),(R u1 Z40 1)⟩,⟨(R u84 Z1037 84),(R (R Z4156 u14 14) u78 78),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1751,(R (R Z5187 u14 14) u78 78),Z1751,Z1751⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6610,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨Z244,Z3339,Z244,Z244⟩,⟨Z1191,Z4662,Z1191,Z1191⟩,⟨(R u45 Z1885 45),Z5458,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2617 113),Z6875,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z389,Z3615,Z389,Z389⟩,⟨Z1367,Z4850,Z1367,Z1367⟩,⟨Z2053,Z5702,Z2053,Z2053⟩,⟨Z2790,Z7207,Z2790,Z2790⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z3820,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5113 u14 14) u78 78),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u44 Z2245 44),Z5869,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2962,(R Z7501 u24 24),Z2962,Z2962⟩⟩⟩,⟨⟨⟨Z87,(R Z3181 u64 64),Z7710,Z87⟩,⟨Z1091,(R (R Z4179 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1789,Z5253,Z1789,Z1789⟩,⟨(R u113 Z2514 113),Z6755,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z285,Z3412,Z285,Z285⟩,⟨(R u84 Z1234 84),(R (R Z4757 u14 14) u78 78),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1956,Z5514,Z1956,Z1956⟩,⟨(R u84 Z2667 84),(R Z6980 u24 24),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u65 Z440 65),Z3649,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1409 u75 75),(R Z4879 u103 103),(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R Z2080 u103 103),Z5735,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R Z2836 u103 103),(R Z7309 u75 75),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z906 u20 20),Z3855,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1554 29),(R (R Z5131 u14 14) u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2301 45),(R Z6054 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2990,Z7541,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u128 (R u127 Z3292 127) 128),Z7754,(R u65 Z127 65)⟩,⟨Z1133,Z4374,Z1133,Z1133⟩,⟨Z1824,Z5283,Z1824,Z1824⟩,⟨(R u49 Z2532 49),(R Z6819 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z315,Z3496,Z315,Z315⟩,⟨(R u93 Z1286 93),Z4782,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,(R Z5564 u103 103),Z1976,Z1976⟩,⟨(R Z2731 u125 125),(R Z7059 u75 75),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z510 u78 78),Z3719,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u84 Z1444 84),(R (R Z5064 u14 14) u78 78),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u44 Z2152 44),(R Z5791 u103 103),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2873,(R (R Z7332 u24 24) u75 75),Z2873,Z2873⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z3979 u14 14) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z5149 u14 14) u78 78) u103 103),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6262 u75 75),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R Z3021 u63 63),Z7597,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3029,Z7618,(R u1 Z5 1)⟩,⟨(R u84 Z970 84),Z4006,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5154 u14 14) u78 78),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2334 45),(R Z6354 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z154,(R u128 (R u127 Z3297 127) 128),Z7772,Z154⟩,⟨Z1138,Z4422,Z1138,Z1138⟩,⟨(R u44 Z1829 44),(R Z5289 u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2553 113),(R Z6825 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z329,Z3505,Z329,Z329⟩,⟨Z1304,(R Z4805 u103 103),Z1304,Z1304⟩,⟨Z1994,Z5573,Z1994,Z1994⟩,⟨Z2749,(R Z7066 u75 75),Z2749,Z2749⟩⟩,⟨⟨Z532,Z3730,Z532,Z532⟩,⟨(R u76 Z1451 76),(R (R Z5069 u14 14) u78 78),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2179,Z5807,Z2179,Z2179⟩,⟨Z2878,(R (R Z7338 u24 24) u75 75),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3054,(R Z7650 u24 24),(R u65 Z28 65)⟩,⟨(R u84 Z1026 84),(R (R Z4139 u14 14) u78 78),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5173 u14 14) u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2407 u63 63),Z6502,(R Z2407 u63 63),(R Z2407 u63 63)⟩⟩,⟨⟨(R u84 Z183 84),Z3322,Z7834,(R u84 Z183 84)⟩,⟨(R Z1171 u24 24),Z4562,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1856,Z5426,Z1856,Z1856⟩,⟨(R u49 Z2590 49),Z6853,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3575,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1349,Z4836,Z1349,Z1349⟩,⟨Z2039,Z5638,Z2039,Z2039⟩,⟨Z2777,Z7139,Z2777,Z2777⟩⟩,⟨⟨Z741,Z3774,Z741,Z741⟩,⟨(R u29 Z1483 29),(R (R Z5102 u14 14) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2215,(R Z5833 u103 103),Z2215,Z2215⟩,⟨(R u113 Z2933 113),(R Z7366 u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3087,(R Z7683 u24 24),(R u1 Z45 1)⟩,⟨Z1042,(R (R Z4164 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1757,Z5218,Z1757,Z1757⟩,⟨(R u49 Z2494 49),Z6682,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z259,Z3355,Z259,Z259⟩,⟨Z1196,Z4688,Z1196,Z1196⟩,⟨Z1924,Z5478,Z1924,Z1924⟩,⟨(R Z2650 u20 20),(R (R Z6920 u24 24) u75 75),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u80 Z394 80),Z3620,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1380,Z4856,Z1380,Z1380⟩,⟨Z2069,Z5713,Z2069,Z2069⟩,⟨Z2803,(R Z7235 u24 24),Z2803,Z2803⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z3827,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1505 29),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u44 Z2254 44),(R Z5981 u24 24),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2975,(R Z7507 u24 24),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u128 Z3197 128),Z7733,(R u1 Z92 1)⟩,⟨Z1112,Z4198,Z1112,Z1112⟩,⟨(R Z1812 u103 103),(R Z5260 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2519 113),(R Z6774 u75 75),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3430,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1241,(R (R Z4762 u14 14) u78 78),Z1241,Z1241⟩,⟨Z1963,(R Z5534 u103 103),Z1963,Z1963⟩,⟨(R u84 Z2672 84),Z6995,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z469,Z3679,Z469,Z469⟩,⟨Z1414,Z4887,Z1414,Z1414⟩,⟨(R u109 Z2110 109),Z5744,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2852,(R Z7315 u75 75),Z2852,Z2852⟩⟩,⟨⟨(R u84 Z923 84),Z3866,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1567 29),(R (R Z5136 u14 14) u78 78),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2312 45),(R Z6122 u24 24),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2995,(R Z7567 u24 24),Z2995,Z2995⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3033,(R Z7635 u24 24),(R u1 Z10 1)⟩,⟨Z980,Z4014,Z980,Z980⟩,⟨(R u80 Z1644 80),(R (R Z5159 u14 14) u78 78),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2357 109),Z6430,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R u128 Z3301 128),Z7785,(R (R Z165 u12 12) u20 20)⟩,⟨Z1143,Z4452,Z1143,Z1143⟩,⟨(R u44 Z1833 44),Z5296,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2557 113),Z6830,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z343,Z3531,Z343,Z343⟩,⟨Z1316,Z4813,Z1316,Z1316⟩,⟨Z2000,Z5581,Z2000,Z2000⟩,⟨Z2757,Z7099,Z2757,Z2757⟩⟩,⟨⟨(R Z537 u12 12),Z3738,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u84 (R u76 Z1456 76) 84),(R (R Z5089 u14 14) u78 78),(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R Z2183 u108 108),(R Z5817 u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2882,(R Z7343 u75 75),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3061,(R Z7656 u24 24),(R u65 Z32 65)⟩,⟨(R u84 Z1030 84),(R (R Z4147 u14 14) u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1725,(R (R Z5178 u14 14) u78 78),Z1725,Z1725⟩,⟨(R u109 Z2421 109),Z6546,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z194,Z3326,Z7846,Z194⟩,⟨Z1180,Z4600,Z1180,Z1180⟩,⟨(R Z1865 u108 108),Z5441,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2604 113),Z6859,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3585,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1355,(R Z4841 u103 103),Z1355,Z1355⟩,⟨Z2044,Z5658,Z2044,Z2044⟩,⟨Z2781,Z7149,Z2781,Z2781⟩⟩,⟨⟨(R Z746 u16 16),Z3799,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1487 93),(R (R Z5106 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2237 u75 75) u108 108),Z5845,(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z2946,(R Z7375 u75 75),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u128 Z3096 128),Z7692,(R u65 Z65 65)⟩,⟨(R u29 Z1057 29),(R (R Z4169 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1761,Z5232,Z1761,Z1761⟩,⟨(R u113 Z2507 113),Z6726,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3373,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1200,Z4702,Z1200,Z1200⟩,⟨Z1940,Z5492,Z1940,Z1940⟩,⟨(R Z2654 u20 20),Z6963,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z398,Z3637,Z398,Z398⟩,⟨Z1384,Z4864,Z1384,Z1384⟩,⟨Z2073,Z5721,Z2073,Z2073⟩,⟨(R u127 Z2815 127),Z7249,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3833,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1528 93),(R (R Z5123 u14 14) u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z5994,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z2982,Z7514,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u128 (R u127 Z3242 127) 128),Z7738,(R u1 Z102 1)⟩,⟨(R Z1119 u24 24),Z4236,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1817 u103 103),Z5266,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2524 49),Z6798,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3464,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u84 Z1246 84),(R (R Z4766 u14 14) u78 78),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z1968,Z5548,Z1968,Z1968⟩,⟨(R u49 Z2682 49),Z7029,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z488 76),Z3684,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R Z1437 u12 12) u20 20),Z4901,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2122 109),(R Z5764 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7323 u75 75),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z927,Z3875,Z927,Z927⟩,⟨(R u93 Z1590 93),(R (R Z5141 u14 14) u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2317 109),(R Z6186 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2999,(R Z7573 u24 24),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3038 127),(R Z7640 u24 24),(R u65 Z20 65)⟩,⟨(R u84 Z1018 84),Z4038,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z5163 u14 14) u78 78),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R Z2381 u78 78),(R Z6454 u24 24),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u84 Z173 84),(R u128 Z3305 128),Z7803,(R u84 Z173 84)⟩,⟨Z1147,Z4488,Z1147,Z1147⟩,⟨Z1837,Z5307,Z1837,Z1837⟩,⟨(R u49 Z2576 49),Z6840,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3538,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1328,Z4823,Z1328,Z1328⟩,⟨Z2031,Z5603,Z2031,Z2031⟩,⟨Z2768,(R Z7110 u24 24),Z2768,Z2768⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z3758,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1470 29),(R (R Z5093 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2187,(R Z5821 u103 103),Z2187,Z2187⟩,⟨(R u128 Z2886 128),(R Z7351 u75 75),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u44 Z3068 44),(R Z7662 u24 24),(R u1 Z37 1)⟩,⟨(R u84 Z1034 84),(R (R Z4152 u14 14) u78 78),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1737,(R (R Z5183 u14 14) u78 78),Z1737,Z1737⟩,⟨(R u80 Z2470 80),Z6582,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R u65 Z227 65),Z3333,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1186,(R Z4632 u103 103),Z1186,Z1186⟩,⟨(R Z1870 u108 108),Z5447,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2614 113),Z6870,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z386,Z3595,Z386,Z386⟩,⟨Z1359,Z4846,Z1359,Z1359⟩,⟨Z2048,(R Z5684 u103 103),Z2048,Z2048⟩,⟨Z2785,(R (R Z7176 u24 24) u75 75),Z2785,Z2785⟩⟩,⟨⟨(R u80 Z758 80),Z3811,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1493 93),(R (R Z5110 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2241 u75 75),Z5863,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2958,(R Z7395 u75 75),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3158,Z7706,(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),(R (R Z4174 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1770,Z5245,Z1770,Z1770⟩,⟨(R u113 Z2511 113),Z6745,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z276,Z3395,Z276,Z276⟩,⟨Z1231,(R (R Z4754 u14 14) u78 78),Z1231,Z1231⟩,⟨Z1948,Z5501,Z1948,Z1948⟩,⟨(R u84 Z2663 84),(R Z6974 u24 24),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u1 Z408 1),Z3644,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1404,Z4873,Z1404,Z1404⟩,⟨(R Z2077 u103 103),(R Z5728 u103 103),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u127 Z2822 127),Z7285,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z883,Z3852,Z883,Z883⟩,⟨(R u93 Z1535 93),(R (R Z5128 u14 14) u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2297 45),Z6030,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2987,Z7531,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u128 (R u127 Z3246 127) 128),Z7744,(R u65 Z117 65)⟩,⟨Z1127,(R Z4338 u103 103),Z1127,Z1127⟩,⟨Z1821,Z5279,Z1821,Z1821⟩,⟨(R u49 Z2529 49),Z6810,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z309,Z3491,Z309,Z309⟩,⟨(R u29 Z1260 29),Z4774,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1973,(R Z5560 u103 103),Z1973,Z1973⟩,⟨(R u113 Z2714 113),(R (R Z7056 u24 24) u75 75),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z500 76),Z3691,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u84 Z1441 84),(R (R Z5061 u14 14) u78 78),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u44 Z2138 44),Z5776,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2870,(R Z7328 u75 75),Z2870,Z2870⟩⟩,⟨⟨Z953,Z3879,Z953,Z953⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5145 u14 14) u78 78),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2322 109),(R Z6242 u75 75),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3015,Z7588,Z3015,Z3015⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3044 127),(R Z7646 u24 24),(R u65 Z24 65)⟩,⟨(R u84 Z1022 84),(R (R Z4131 u14 14) u78 78),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5168 u14 14) u78 78) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2386 45),(R Z6474 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u76 Z178 76),Z3317,Z7809,(R u76 Z178 76)⟩,⟨Z1165,Z4506,Z1165,Z1165⟩,⟨Z1848,Z5421,Z1848,Z1848⟩,⟨(R u49 Z2586 49),Z6848,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z354,Z3564,Z354,Z354⟩,⟨Z1341,(R Z4830 u103 103),Z1341,Z1341⟩,⟨Z2035,(R Z5627 u103 103),Z2035,Z2035⟩,⟨Z2773,(R Z7116 u24 24),Z2773,Z2773⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3763,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1474 29),(R (R Z5097 u14 14) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2198 44),(R Z5826 u103 103),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2916,(R Z7359 u75 75),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3080,(R Z7673 u24 24),(R u1 Z41 1)⟩,⟨(R u84 Z1038 84),(R (R (R Z4158 u14 14) u78 78) u103 103),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1752,(R (R Z5188 u14 14) u78 78),Z1752,Z1752⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6654,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨Z247,Z3341,Z247,Z247⟩,⟨Z1192,Z4664,Z1192,Z1192⟩,⟨(R u109 Z1905 109),Z5459,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2628,Z6876,Z2628,Z2628⟩⟩,⟨⟨(R u80 Z390 80),Z3616,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1368,(R Z4851 u103 103),Z1368,Z1368⟩,⟨Z2055,Z5705,Z2055,Z2055⟩,⟨Z2791,(R Z7215 u24 24),Z2791,Z2791⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z3821,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1500,(R (R Z5115 u14 14) u78 78),Z1500,Z1500⟩,⟨(R u44 Z2247 44),(R Z5907 u24 24),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2964,(R Z7502 u24 24),Z2964,Z2964⟩⟩⟩,⟨⟨⟨Z88,(R Z3182 u64 64),Z7720,Z88⟩,⟨Z1095,(R (R Z4180 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1791,Z5254,Z1791,Z1791⟩,⟨(R u113 Z2515 113),Z6756,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z286,Z3413,Z286,Z286⟩,⟨Z1237,(R (R Z4758 u14 14) u78 78),Z1237,Z1237⟩,⟨Z1957,Z5522,Z1957,Z1957⟩,⟨Z2668,Z6982,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z441 65),Z3651,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1410 u75 75),(R Z4880 u103 103),(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨(R Z2081 u103 103),Z5736,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2840,(R Z7310 u75 75),Z2840,Z2840⟩⟩,⟨⟨(R Z907 u20 20),Z3857,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1555 29),(R (R Z5132 u14 14) u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2303 45),Z6070,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2991,Z7542,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u128 (R u127 Z3293 127) 128),Z7760,(R u65 Z130 65)⟩,⟨Z1134,Z4378,Z1134,Z1134⟩,⟨Z1825,(R Z5285 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2549 113),(R Z6820 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z318,Z3498,Z318,Z318⟩,⟨(R u93 Z1287 93),Z4799,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1983,Z5566,Z1983,Z1983⟩,⟨Z2734,(R Z7060 u75 75),Z2734,Z2734⟩⟩,⟨⟨Z524,Z3722,Z524,Z524⟩,⟨(R u76 Z1445 76),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2156,(R Z5792 u103 103),Z2156,Z2156⟩,⟨(R u128 Z2874 128),(R (R Z7333 u24 24) u75 75),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z3980 u14 14) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5150 u14 14) u78 78),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2329,(R Z6274 u75 75),Z2329,Z2329⟩,⟨Z3023,Z7606,Z3023,Z3023⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3030 127),Z7625,(R u1 Z7 1)⟩,⟨(R u84 Z971 84),Z4009,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u80 Z1638 80),(R (R Z5155 u14 14) u78 78),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2335 45),Z6370,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R u128 (R u127 Z3298 127) 128),Z7773,(R (R Z162 u12 12) u20 20)⟩,⟨Z1139,Z4426,Z1139,Z1139⟩,⟨Z1830,(R Z5290 u103 103),Z1830,Z1830⟩,⟨(R u113 Z2554 113),(R Z6826 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z332,Z3506,Z332,Z332⟩,⟨Z1307,Z4809,Z1307,Z1307⟩,⟨Z1996,Z5575,Z1996,Z1996⟩,⟨Z2750,(R Z7083 u24 24),Z2750,Z2750⟩⟩,⟨⟨(R Z533 u12 12),Z3732,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R (R Z5070 u14 14) u78 78),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨Z2180,Z5808,Z2180,Z2180⟩,⟨Z2879,(R (R Z7339 u24 24) u75 75),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u44 Z3055 44),(R Z7652 u24 24),(R u65 Z29 65)⟩,⟨(R u84 Z1027 84),(R (R Z4142 u14 14) u78 78),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5174 u14 14) u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2409 109),Z6514,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3323,Z7835,(R u84 (R u76 Z184 76) 84)⟩,⟨(R Z1172 u24 24),Z4568,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1857,Z5432,Z1857,Z1857⟩,⟨(R u49 Z2591 49),Z6854,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3578,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1350,Z4838,Z1350,Z1350⟩,⟨Z2040,Z5643,Z2040,Z2040⟩,⟨Z2778,Z7146,Z2778,Z2778⟩⟩,⟨⟨Z742,Z3793,Z742,Z742⟩,⟨(R u93 Z1484 93),(R (R Z5103 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2229,(R Z5835 u103 103),Z2229,Z2229⟩,⟨(R u113 Z2934 113),(R Z7367 u75 75),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 Z3089 128),(R Z7685 u24 24),(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),(R (R Z4166 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1758,Z5219,Z1758,Z1758⟩,⟨(R u49 Z2497 49),Z6683,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z260,Z3357,Z260,Z260⟩,⟨Z1197,Z4694,Z1197,Z1197⟩,⟨Z1931,Z5479,Z1931,Z1931⟩,⟨(R Z2651 u20 20),(R Z6947 u24 24),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z395,Z3632,Z395,Z395⟩,⟨Z1381,(R Z4860 u103 103),Z1381,Z1381⟩,⟨Z2070,Z5714,Z2070,Z2070⟩,⟨(R Z2809 u63 63),(R Z7236 u24 24),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z3829,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u29 Z1507 29),(R (R Z5120 u14 14) u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u44 Z2256 44),(R Z5982 u24 24),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z2976,(R Z7508 u24 24),Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u128 Z3199 128),Z7735,(R u1 Z99 1)⟩,⟨Z1114,Z4202,Z1114,Z1114⟩,⟨(R Z1813 u103 103),Z5262,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2521 113),(R Z6794 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z296,Z3460,Z296,Z296⟩,⟨Z1243,(R (R Z4763 u14 14) u78 78),Z1243,Z1243⟩,⟨Z1964,Z5542,Z1964,Z1964⟩,⟨(R u84 Z2673 84),Z7001,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z479,Z3680,Z479,Z479⟩,⟨Z1417,Z4895,Z1417,Z1417⟩,⟨(R u109 Z2115 109),Z5750,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7320 u24 24) u75 75),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u84 Z924 84),Z3868,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1580 93),(R (R Z5138 u14 14) u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2313 109),Z6138,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2996,(R Z7568 u24 24),Z2996,Z2996⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3034,(R Z7637 u24 24),(R u1 Z11 1)⟩,⟨Z988,(R Z4018 u103 103),Z988,Z988⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z5160 u14 14) u78 78),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u109 Z2360 109),(R Z6449 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R u128 Z3302 128),Z7788,(R (R Z166 u12 12) u20 20)⟩,⟨Z1144,Z4456,Z1144,Z1144⟩,⟨Z1834,Z5301,Z1834,Z1834⟩,⟨(R u113 Z2558 113),Z6831,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z347,Z3533,Z347,Z347⟩,⟨Z1321,Z4814,Z1321,Z1321⟩,⟨Z2001,Z5584,Z2001,Z2001⟩,⟨Z2759,(R Z7107 u24 24),Z2759,Z2759⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z3739,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u84 (R u76 Z1459 76) 84),(R (R Z5090 u14 14) u78 78),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R Z2184 u108 108),(R Z5818 u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u128 Z2883 128),(R Z7344 u75 75),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u44 Z3062 44),(R Z7657 u24 24),(R u65 Z34 65)⟩,⟨(R u84 Z1031 84),(R (R Z4148 u14 14) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1734,(R (R Z5179 u14 14) u78 78),Z1734,Z1734⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6550,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R u1 Z195 1),Z3327,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1181,Z4602,Z1181,Z1181⟩,⟨(R Z1866 u108 108),Z5443,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2605 113),Z6860,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z382,Z3586,Z382,Z382⟩,⟨Z1356,Z4842,Z1356,Z1356⟩,⟨Z2045,Z5660,Z2045,Z2045⟩,⟨Z2782,Z7159,Z2782,Z2782⟩⟩,⟨⟨(R Z747 u16 16),Z3800,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1489 93),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2238 u75 75) u108 108),Z5847,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z2947,(R Z7383 u75 75),Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3102 u108 108),Z7694,(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),(R (R Z4170 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1762,Z5233,Z1762,Z1762⟩,⟨(R u113 Z2508 113),(R Z6736 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3375,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z1228 84),Z4704,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1942,Z5497,Z1942,Z1942⟩,⟨Z2660,(R Z6971 u24 24),Z2660,Z2660⟩⟩,⟨⟨(R u80 Z399 80),Z3639,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1390,Z4865,Z1390,Z1390⟩,⟨Z2074,Z5723,Z2074,Z2074⟩,⟨Z2817,Z7257,Z2817,Z2817⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3835,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1530 93),(R (R Z5124 u14 14) u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5998,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z2984,Z7522,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u128 (R u127 Z3243 127) 128),Z7739,(R u1 Z103 1)⟩,⟨Z1122,Z4318,Z1122,Z1122⟩,⟨Z1818,(R Z5269 u103 103),Z1818,Z1818⟩,⟨(R u49 Z2525 49),Z6801,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z300,Z3465,Z300,Z300⟩,⟨Z1251,Z4771,Z1251,Z1251⟩,⟨Z1969,Z5553,Z1969,Z1969⟩,⟨Z2705,(R Z7041 u24 24),Z2705,Z2705⟩⟩,⟨⟨(R u76 Z489 76),Z3686,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R Z5058 u14 14) u78 78),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u109 Z2128 109),(R Z5765 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2867,(R Z7324 u75 75),Z2867,Z2867⟩⟩,⟨⟨Z928,Z3876,Z928,Z928⟩,⟨(R u93 Z1591 93),(R (R Z5142 u14 14) u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2318 109),(R Z6187 u24 24),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3003,(R Z7575 u24 24),Z3003,Z3003⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3041,(R Z7641 u24 24),(R u65 Z21 65)⟩,⟨(R u84 Z1019 84),(R (R Z4122 u14 14) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u128 (R u80 Z1652 80) 128),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨Z2382,(R Z6458 u24 24),Z2382,Z2382⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),(R u128 Z3307 128),Z7804,(R u84 (R u76 Z175 76) 84)⟩,⟨Z1148,Z4494,Z1148,Z1148⟩,⟨(R u44 Z1838 44),Z5308,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2577 49),Z6842,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3542,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1329,Z4826,Z1329,Z1329⟩,⟨Z2032,Z5605,Z2032,Z2032⟩,⟨Z2769,(R Z7112 u24 24),Z2769,Z2769⟩⟩,⟨⟨(R (R u76 (R Z615 u75 75) 76) u108 108),Z3759,(R (R u76 (R Z615 u75 75) 76) u108 108),(R (R u76 (R Z615 u75 75) 76) u108 108)⟩,⟨(R u29 Z1471 29),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2188 u108 108),(R Z5823 u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2889,(R Z7353 u75 75),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u44 Z3072 44),(R Z7663 u24 24),(R u1 Z38 1)⟩,⟨(R u84 Z1035 84),(R (R Z4154 u14 14) u78 78),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1749,(R (R Z5184 u14 14) u78 78),Z1749,Z1749⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6586,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨(R u65 Z232 65),Z3335,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1187,Z4652,Z1187,Z1187⟩,⟨Z1871,(R Z5456 u103 103),Z1871,Z1871⟩,⟨(R u113 Z2615 113),Z6871,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u80 Z387 80),Z3613,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1360,Z4847,Z1360,Z1360⟩,⟨Z2049,Z5699,Z2049,Z2049⟩,⟨Z2786,(R Z7182 u75 75),Z2786,Z2786⟩⟩,⟨⟨(R u80 Z759 80),Z3813,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1494 93),(R (R Z5111 u14 14) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u44 Z2243 44),Z5864,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2959,(R Z7489 u24 24),Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3179 u64 64),Z7707,(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),(R (R Z4175 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1787,(R Z5250 u103 103),Z1787,Z1787⟩,⟨(R u113 Z2512 113),(R Z6752 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z277,Z3397,Z277,Z277⟩,⟨(R u84 Z1232 84),(R (R Z4755 u14 14) u78 78),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1951,Z5503,Z1951,Z1951⟩,⟨(R u84 Z2664 84),(R Z6977 u24 24),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u1 Z420 1),Z3645,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1407 u75 75),Z4874,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R Z2078 u103 103),(R Z5729 u103 103),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u127 Z2828 127),(R Z7307 u75 75),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R Z904 u20 20),Z3853,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1552 u78 78),(R (R Z5129 u14 14) u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2299 45),(R Z6038 u75 75),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2988,Z7534,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 (R Z3263 u125 125) 127),Z7745,(R u65 Z118 65)⟩,⟨Z1128,Z4350,Z1128,Z1128⟩,⟨Z1822,Z5280,Z1822,Z1822⟩,⟨(R u49 Z2530 49),Z6813,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z310,Z3493,Z310,Z310⟩,⟨(R u29 Z1267 29),(R Z4776 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1974,(R Z5561 u103 103),Z1974,Z1974⟩,⟨(R u113 Z2719 113),(R Z7057 u75 75),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u76 Z501 76),Z3710,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u76 Z1442 76),(R (R Z5062 u14 14) u78 78),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u44 Z2150 44),Z5777,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u128 Z2871 128),(R Z7329 u75 75),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z957 u20 20),Z3881,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5146 u14 14) u78 78),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2324 109),(R (R Z6246 u24 24) u75 75),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3019,Z7589,Z3019,Z3019⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3045,(R Z7647 u24 24),(R u65 Z25 65)⟩,⟨(R u84 Z1023 84),(R (R Z4134 u14 14) u78 78),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5169 u14 14) u78 78) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2393 45),(R Z6478 u24 24),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u84 Z179 84),Z3318,Z7810,(R u84 Z179 84)⟩,⟨Z1167,Z4528,Z1167,Z1167⟩,⟨Z1850,Z5422,Z1850,Z1850⟩,⟨(R u49 Z2587 49),Z6850,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z357,Z3566,Z357,Z357⟩,⟨Z1342,Z4831,Z1342,Z1342⟩,⟨Z2036,(R Z5628 u103 103),Z2036,Z2036⟩,⟨Z2774,Z7120,Z2774,Z2774⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3764,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1475 29),(R (R Z5098 u14 14) u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u44 Z2199 44),(R Z5828 u103 103),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u113 Z2921 113),(R Z7362 u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3082,(R Z7674 u24 24),(R u1 Z42 1)⟩,⟨(R u84 Z1039 84),(R (R (R Z4159 u14 14) u78 78) u103 103),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1753,(R (R Z5190 u14 14) u78 78),Z1753,Z1753⟩,⟨(R u49 Z2490 49),Z6674,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z250,Z3351,Z250,Z250⟩,⟨Z1193,Z4676,Z1193,Z1193⟩,⟨(R u109 Z1906 109),Z5471,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2633,(R Z6889 u24 24),Z2633,Z2633⟩⟩,⟨⟨Z391,Z3617,Z391,Z391⟩,⟨Z1369,Z4852,Z1369,Z1369⟩,⟨Z2056,(R Z5709 u103 103),Z2056,Z2056⟩,⟨Z2793,(R Z7228 u24 24),Z2793,Z2793⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z3823,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1501 29),(R (R Z5116 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u44 Z2248 44),Z5935,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2965,(R Z7503 u24 24),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3183,Z7721,(R u1 Z89 1)⟩,⟨Z1101,(R (R Z4182 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1799,Z5255,Z1799,Z1799⟩,⟨(R u113 Z2516 113),Z6759,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z289,Z3417,Z289,Z289⟩,⟨(R u84 Z1238 84),(R (R Z4759 u14 14) u78 78),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1960,Z5526,Z1960,Z1960⟩,⟨(R u84 Z2669 84),Z6984,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u65 Z452 65),Z3672,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1411 u75 75),(R Z4881 u103 103),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2082,Z5739,Z2082,Z2082⟩,⟨Z2841,(R Z7311 u75 75),Z2841,Z2841⟩⟩,⟨⟨(R u84 Z920 84),Z3858,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1556 29),(R (R Z5133 u14 14) u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2304 45),Z6082,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2992,Z7543,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),(R u128 (R u127 Z3294 127) 128),Z7761,(R Z139 u75 75)⟩,⟨Z1135,Z4386,Z1135,Z1135⟩,⟨(R u44 Z1826 44),(R Z5286 u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2550 113),(R Z6821 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z320,Z3500,Z320,Z320⟩,⟨(R u93 Z1292 93),Z4800,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1984,Z5567,Z1984,Z1984⟩,⟨Z2742,(R Z7062 u75 75),Z2742,Z2742⟩⟩,⟨⟨Z528,Z3725,Z528,Z528⟩,⟨(R u84 (R u76 Z1447 76) 84),(R (R Z5066 u14 14) u78 78),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨Z2161,(R Z5793 u103 103),Z2161,Z2161⟩,⟨(R u128 Z2875 128),(R (R Z7334 u24 24) u75 75),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u84 Z967 84),Z3982,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5151 u14 14) u78 78),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2330 45),(R Z6278 u75 75),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3025 u63 63),Z7607,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40543 ok40543)
