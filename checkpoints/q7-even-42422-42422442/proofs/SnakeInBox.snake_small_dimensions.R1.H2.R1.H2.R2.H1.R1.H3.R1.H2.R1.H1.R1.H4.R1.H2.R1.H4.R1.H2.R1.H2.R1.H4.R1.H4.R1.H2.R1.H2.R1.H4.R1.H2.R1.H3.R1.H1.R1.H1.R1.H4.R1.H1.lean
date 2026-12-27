import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s36985 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 15838576696) (lf 57349)) (node (lf 8412526037914533249156) (lf 13087801408) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874249) (lf 7084333445201925619756) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429788191944845393964) (lf 747682760227078164) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1188959098322862084) (lf 3506559) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7449468967) (lf 86871082516496) (lf 7449468967) (lf 7449468967)) (node (lf 14027432081) (lf 9371765740242601426990) (lf 14027432081) (lf 14027432081)) (node (lf 9150688575524852891828) (lf 138001863180344) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 96216999387275) (lf 1134996726899245086) (lf 96216999387275) (lf 96216999387275)) (node (lf 93694038668630720082395158) (lf 123154966773776) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761933) (lf 116560447045686) (lf 761933) (lf 761933)) (node (lf 69826975227999) (lf 1108013062084804712) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10671546515) (lf 954858789453594670) (lf 10671546515) (lf 10671546515)) (node (lf 4362592287) (lf 123155906297886) (lf 4362592287) (lf 4362592287)) (node (lf 7315693637) (lf 139654889193596) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 107761669537806) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597575) (lf 3318163) (lf 15570108486) (lf 1597575)) (node (lf 6715398561535624495238) (lf 1008918477656555596) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1679563) (lf 8264961094718503436332) (lf 1679563) (lf 1679563)) (node (lf 1648378493627318318) (lf 16845553686) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 11342585993) (lf 878300893047848976) (lf 11342585993) (lf 11342585993)) (node (lf 3154485265) (lf 7084324422609508073488) (lf 3154485265) (lf 3154485265)) (node (lf 12544308438262509879364) (lf 9150593962542034059310) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 136905775440055) (lf 1044942876092203076) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 9346855575561) (lf 1376419) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524816023605) (lf 1134999475678314526) (lf 66524816023605) (lf 66524816023605)) (node (lf 17114603743) (lf 112163071557696) (lf 17114603743) (lf 17114603743)) (node (lf 141304358969537) (lf 9127264264) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 156134677839884) (lf 864790088998453300) (lf 156134677839884) (lf 156134677839884)) (node (lf 17114325167) (lf 11544100908) (lf 17114325167) (lf 17114325167)) (node (lf 7449944167) (lf 1044920334828765192) (lf 7449944167) (lf 7449944167)) (node (lf 3260711) (lf 107762072190996) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 130857453863016) (lf 4630683653)) (node (lf 3154485291) (lf 1144030866671910996) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114897932) (lf 7822338316140471222316) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224480056519836713138) (lf 11006861348) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140957195) (lf 1008895936393117712) (lf 1140957195) (lf 1140957195)) (node (lf 8929043885775664726162) (lf 7084360451406527102992) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1540282755110715414) (lf 8265006135112823734324) (lf 1540282755110715414) (lf 1540282755110715414)) (node (lf 141303956300021) (lf 129752774836294) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 9731940489) (lf 878307491996762156) (lf 9731940489) (lf 9731940489)) (node (lf 1564851) (lf 95668115193886) (lf 1564851) (lf 1564851)) (node (lf 1153045214564942032) (lf 9372081002112122585152) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227907) (lf 7674521151578461880332) (lf 3227907) (lf 3227907))) (node (node (lf 1581215) (lf 864791188308672547) (lf 1581215) (lf 1581215)) (node (lf 46734412161093) (lf 1135006073419169844) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196222757368004680) (lf 85221546852364) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424565) (lf 11006312484) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 17046683683) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040730767) (lf 9298276000423524368428) (lf 16040730767) (lf 16040730767)) (node (lf 136905641320629) (lf 1130511269750145062) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 774698310208405636) (lf 774708756708950046) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702322458773) (lf 105562780467216) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826971) (lf 138550545711156) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 16846225512) (lf 2072701) (lf 2072701))) (node (node (lf 5704687637) (lf 1116999921515298860) (lf 5704687637) (lf 5704687637)) (node (lf 4094074925) (lf 7527136360068471586846) (lf 4094074925) (lf 4094074925)) (node (lf 1925351) (lf 139651667968076) (lf 1925351) (lf 1925351)) (node (lf 3195149) (lf 9395814412) (lf 3195149) (lf 3195149))) (node (node (lf 10773132750418740527108) (lf 1135007172595253302) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412634141899923931268) (lf 1135017068535447624) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9150634525732254580904) (lf 85221681070094) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3506497) (lf 107763280150566) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548871) (lf 3424597) (lf 13153910852) (lf 548871)) (node (lf 10847144912193109418018) (lf 1144019869408149568) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 128106595131529) (lf 9371729710346070769708) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127590605) (lf 85222083837972) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1188989885118226438) (lf 1597475) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 61026049810447) (lf 774711504548495376) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912724066449) (lf 8265006131814288850990) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523817079) (lf 2056248) (lf 8523817079) (lf 8523817079))) (node (node (lf 96217938927759) (lf 94569275613228) (lf 96217938927759) (lf 96217938927759)) (node (lf 135801968418967) (lf 139647641436176) (lf 135801968418967) (lf 135801968418967)) (node (lf 16980386013) (lf 9150593966940080570422) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544365527102) (lf 1099009161364930670) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12282159239) (lf 11677319203) (lf 12282159239) (lf 12282159239)) (node (lf 8523341879) (lf 136350046027806) (lf 8523341879) (lf 8523341879)) (node (lf 6778560549) (lf 738675560167014408) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 127552879132686) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1335443) (lf 3490145) (lf 16509747270) (lf 1335443)) (node (lf 8486322024707295297670) (lf 13690830915) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663115) (lf 9371765739143089799212) (lf 1663115) (lf 1663115)) (node (lf 17114718439) (lf 1130537656955863062) (lf 17114718439) (lf 17114718439))) (node (node (lf 7379454313395251101828) (lf 878301992559493136) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 167130062766124) (lf 94567664025616) (lf 167130062766124) (lf 167130062766124)) (node (lf 134705007206597) (lf 138550143057966) (lf 134705007206597) (lf 134705007206597)) (node (lf 9372063017957968363702) (lf 1071964473856475204) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 44531361898505) (lf 136352529449080) (lf 44531361898505) (lf 44531361898505)) (node (lf 1405189058732695604) (lf 6715389548831227346974) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1843297) (lf 8265096213702441074752) (lf 1843297) (lf 1843297)) (node (lf 141304224555201) (lf 114358336749576) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1279072875734794252) (lf 954862082686738484) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 17248559295) (lf 819750800967778350) (lf 17248559295) (lf 17248559295)) (node (lf 7449927751) (lf 1130534357481406472) (lf 7449927751) (lf 7449927751)) (node (lf 3309867) (lf 1153055654958497812) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074084997) (lf 3244397) (lf 17181802604) (lf 11074084997)) (node (lf 15772000427) (lf 15033983072) (lf 15772000427) (lf 15772000427)) (node (lf 130306960662733) (lf 9298077842039919706156) (lf 130306960662733) (lf 130306960662733)) (node (lf 68727597867093) (lf 1062939682415673380) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5167521805) (lf 9664225296) (lf 5167521805) (lf 5167521805)) (node (lf 64324987412517) (lf 9371756716550672252944) (lf 64324987412517) (lf 64324987412517)) (node (lf 761931) (lf 9371810779537410097204) (lf 761931) (lf 761931)) (node (lf 1153058410315284712) (lf 135250333057094) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 936828446616682632) (lf 918841537910636588) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1466539) (lf 7084360459103108497438) (lf 1466539) (lf 1466539)) (node (lf 827459) (lf 138551887888456) (lf 827459) (lf 827459)) (node (lf 3416479) (lf 738667309400621068) (lf 3416479) (lf 3416479))) (node (node (lf 1843345) (lf 918834390481076278) (lf 1843345) (lf 1843345)) (node (lf 97926681079912863791333380) (lf 12215189558) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1621361843598311496) (lf 936833944040112140) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3178809) (lf 11006427172) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4764852231) (lf 3187075) (lf 4764852231) (lf 4764852231)) (node (lf 130303739076749) (lf 1135043453861691459) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978771065159822) (lf 7527082325669036064814) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 139104933028069) (lf 1130517866820010022) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 918828891447050372) (lf 810737553727979550) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1098977826827436180) (lf 7527172381168909221904) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056395) (lf 7822284278442500816950) (lf 2056395) (lf 2056395)) (node (lf 14020088513050138345532) (lf 16846274670) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 117110136283283) (lf 1144008874291871788) (lf 117110136283283) (lf 117110136283283)) (node (lf 8389107757) (lf 9150449838557864919070) (lf 8389107757) (lf 8389107757)) (node (lf 1990891) (lf 136353669906516) (lf 1990891) (lf 1990891)) (node (lf 3211535) (lf 127552744914956) (lf 3211535) (lf 3211535))) (node (node (lf 99517413531813) (lf 1144014369366499382) (lf 99517413531813) (lf 99517413531813)) (node (lf 4899528711) (lf 14228455508) (lf 4899528711) (lf 4899528711)) (node (lf 7315742763) (lf 936833944174329870) (lf 7315742763) (lf 7315742763)) (node (lf 3227973) (lf 127554489745446) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 127556503011396) (lf 1106053)) (node (lf 96218610196615) (lf 954873085252239432) (lf 96218610196615) (lf 96218610196615)) (node (lf 1044949476249731208) (lf 7822230229749414133804) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1135037413930598604) (lf 1071941933398343700) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11342520455) (lf 107213659176976) (lf 11342520455) (lf 11342520455)) (node (lf 131403384938639) (lf 900812294115098640) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309199059) (lf 109962840309806) (lf 16309199059) (lf 16309199059)) (node (lf 8523800679) (lf 135250333057080) (lf 8523800679) (lf 8523800679))) (node (node (lf 10671480971) (lf 98967321337908) (lf 10671480971) (lf 10671480971)) (node (lf 1107989974220161190) (lf 774711505488019486) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826911) (lf 138550679928886) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106302) (lf 7674476113383164837896) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1237141) (lf 1116988376039227438) (lf 1237141) (lf 1237141)) (node (lf 12953575607) (lf 9372080983420424912926) (lf 12953575607) (lf 12953575607)) (node (lf 15638241445) (lf 882790748243132424) (lf 15638241445) (lf 15638241445)) (node (lf 3195173) (lf 1153051256509267982) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3195235) (lf 140753998102598) (lf 872488965)) (node (lf 128104447385737) (lf 1144026466477916236) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551710789) (lf 8265006130714777223212) (lf 59928551710789) (lf 59928551710789)) (node (lf 1144045712696983726) (lf 1130494776941264932) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5033271307) (lf 900809545336029200) (lf 5033271307) (lf 5033271307)) (node (lf 3691421747) (lf 6641611572038928285712) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364884) (lf 7084369478396991160372) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1144050111280365750) (lf 140750642962500) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 5435957261) (lf 783720904101576748) (lf 5435957261) (lf 5435957261)) (node (lf 516147) (lf 8264916051025648255006) (lf 516147) (lf 516147)) (node (lf 1585320401457348688) (lf 123158187999296) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9482770506747171569856) (lf 135249057988616) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 1288081174635470870) (lf 12080021539) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 565315) (lf 11678318638) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 140754333794312) (lf 6912794663) (lf 6912794663)) (node (lf 3244337) (lf 10066903062) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221601413) (lf 3244399) (lf 17181884534) (lf 13221601413)) (node (lf 3020251173) (lf 1144037461594194016) (lf 3020251173) (lf 3020251173)) (node (lf 8707854109071898132676) (lf 9150539918246993887276) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727329169461) (lf 1098968479434702884) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 81000834017446539126980612) (lf 1134986279256350736) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64325255864341) (lf 7822239221555506102288) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827037) (lf 8265060178308352278580) (lf 1827037) (lf 1827037)) (node (lf 140754200461544) (lf 13959913552) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 12013723795) (lf 1008900885470511148) (lf 12013723795) (lf 12013723795)) (node (lf 2056363) (lf 9371756724247253647390) (lf 2056363) (lf 2056363)) (node (lf 942187) (lf 116561923440716) (lf 942187) (lf 942187)) (node (lf 3383707) (lf 1153011673955860492) (lf 3383707) (lf 3383707))) (node (node (lf 319523) (lf 954870335600754742) (lf 319523) (lf 319523)) (node (lf 112713432342661) (lf 918839888374759488) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108608430249) (lf 1062934733606715404) (lf 128108608430249) (lf 128108608430249)) (node (lf 3359035) (lf 127554355527716) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763674252) (lf 756691608480759824) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750395977) (lf 9150395804158429397038) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905641205941) (lf 1130531060959739942) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 17043571204103) (lf 918841536971112478) (lf 17043571204103) (lf 17043571204103)) (node (lf 31339772796967) (lf 7822338300747308433424) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321749) (lf 9298023804341949300790) (lf 6510321749) (lf 6510321749)) (node (lf 141304224653501) (lf 16846340214) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 117110136283269) (lf 878300895061114926) (lf 117110136283269) (lf 117110136283269)) (node (lf 16980123837) (lf 7822338308443889827870) (lf 16980123837) (lf 16980123837)) (node (lf 1990819) (lf 136354475212896) (lf 1990819) (lf 1990819)) (node (lf 3195157) (lf 1153051256375050252) (lf 3195157) (lf 3195157))) (node (node (lf 125906229469349) (lf 954868679756480547) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259987013) (lf 1135030262674980960) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 1062934733740933134) (lf 15906726059) (lf 15906726059)) (node (lf 3211591) (lf 1153051258119880742) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 135253084520516) (lf 1597573)) (node (lf 127004935774343) (lf 1135017070347386952) (lf 127004935774343) (lf 127004935774343)) (node (lf 1663051) (lf 9371756731943835041836) (lf 1663051) (lf 1663051)) (node (lf 1135037413527748780) (lf 1130494776001740822) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 110510650499205) (lf 783715955024183312) (lf 110510650499205) (lf 110510650499205)) (node (lf 1071961176664260750) (lf 1116985076229275664) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 9371864819434403758126) (lf 1744981) (lf 1744981)) (node (lf 140204444672243) (lf 936856485035114564) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 11745222791) (lf 109964250382408) (lf 11745222791) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 918826693564137502) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1040479) (lf 9298059838636526469184) (lf 1040479) (lf 1040479)) (node (lf 141304359002361) (lf 82472499068936) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10067542152) (lf 1144009973803499566) (lf 10067542152) (lf 10067542152)) (node (lf 12819292335) (lf 864785697729937452) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 137997836664840) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 738671707447132180) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409392645) (lf 3342691) (lf 135253889826896) (lf 1409392645)) (node (lf 1044928033423917192) (lf 14228676692) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928820162573) (lf 9371810775139363586092) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443662547) (lf 1130511269615927332) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624254603) (lf 918823943845543952) (lf 13624254603) (lf 13624254603)) (node (lf 16308936883) (lf 7822203192758487072784) (lf 16308936883) (lf 16308936883)) (node (lf 7986634823) (lf 9371765743541136310324) (lf 7986634823) (lf 7986634823)) (node (lf 66528440295481) (lf 1007686) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 114908697059469) (lf 819749693805658147) (lf 114908697059469) (lf 114908697059469)) (node (lf 1548467) (lf 9371720695450234617886) (lf 1548467) (lf 1548467)) (node (lf 17248821471) (lf 136352327729216) (lf 17248821471) (lf 17248821471)) (node (lf 3162371) (lf 6051198665889813790732) (lf 3162371) (lf 3162371))) (node (node (lf 14966579351) (lf 1135006073083625524) (lf 14966579351) (lf 14966579351)) (node (lf 1614019) (lf 864790095776448564) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 698140415009931276) (lf 16577847527) (lf 16577847527)) (node (lf 3277107) (lf 17181098006) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3020201997) (lf 16644595832) (lf 3020201997) (lf 3020201997)) (node (lf 8707854107422429315212) (lf 9298167914032467279916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 112434528969722038816768052) (lf 1130538757407031332) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 95117487743109) (lf 1144003925214478352) (lf 95117487743109) (lf 95117487743109)) (node (lf 99517816152213) (lf 9371765723749927010320) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810587) (lf 123157382692916) (lf 1810587) (lf 1810587)) (node (lf 2072827) (lf 1130533262801600592) (lf 2072827) (lf 2072827))) (node (node (lf 3556941843) (lf 11543273516) (lf 3556941843) (lf 3556941843)) (node (lf 4362575925) (lf 8264961087021922041886) (lf 4362575925) (lf 4362575925)) (node (lf 1925349) (lf 9150593979034708475980) (lf 1925349) (lf 1925349)) (node (lf 3260681) (lf 936825693676175372) (lf 3260681) (lf 3260681))) (node (node (lf 1368227) (lf 12215148598) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 1135012670488936512) (lf 117111747289221) (lf 117111747289221)) (node (lf 136904835670185) (lf 1107970729880502284) (lf 136904835670185) (lf 136904835670185)) (node (lf 3350935) (lf 135250937036836) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 3154468903) (lf 7084261372214724771856) (lf 3154468903) (lf 3154468903)) (node (lf 1513254010118275088) (lf 7527091332868290822190) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 139104664330421) (lf 1130537658029604902) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9961376916589078724614) (lf 10603487262) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 65424767508519) (lf 9371864802941729341456) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241820749) (lf 9371846809433940754486) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345000124) (lf 1062977065811017832) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2080563219) (lf 900815587817930787) (lf 2080563219) (lf 2080563219)) (node (lf 1135012671898681516) (lf 9371864810638310735902) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7852597349) (lf 9372063005305799114848) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 90169483231246) (lf 3375389) (lf 3375389))) (node (node (lf 125905692565637) (lf 1008913531800387648) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259986953) (lf 17047027838) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792429645) (lf 140747891392526) (lf 68726792429645) (lf 68726792429645)) (node (lf 3457353) (lf 13153894456) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 90117) (lf 3244369) (lf 15972810808) (lf 90117)) (node (lf 8412526040113556504708) (lf 1135012667535654947) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101424440460528091144) (lf 7527055302971760164908) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 139104127639757) (lf 137998641856532) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9740205138888510980100) (lf 3539327) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449600047) (lf 9150296708473952649232) (lf 7449600047) (lf 7449600047)) (node (lf 15101206729) (lf 7379562416274619760686) (lf 15101206729) (lf 15101206729)) (node (lf 9298262528114529304756) (lf 10402447416) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 9731956875) (lf 1135014319085289502) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855654) (lf 9298167898639304491024) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1024093) (lf 9298113876334496874550) (lf 1024093) (lf 1024093)) (node (lf 14093884496544902529118) (lf 1130538761970434152) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12282159251) (lf 954870335063883822) (lf 12282159251) (lf 12282159251)) (node (lf 8523358271) (lf 9150593953745941037086) (lf 8523358271) (lf 8523358271)) (node (lf 7315693605) (lf 698134917183275016) (lf 7315693605) (lf 7315693605)) (node (lf 3522845) (lf 1153029266276384782) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1204363) (lf 3375457) (lf 15838576710) (lf 1204363)) (node (lf 8486322024707362447522) (lf 1008918479804039244) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15772262603) (lf 100067101294636) (lf 15772262603) (lf 15772262603)) (node (lf 17114718443) (lf 1044920335768289302) (lf 17114718443) (lf 17114718443))) (node (node (lf 13490069641) (lf 819734300642795536) (lf 13490069641) (lf 13490069641)) (node (lf 4362461201) (lf 7379472327789397770256) (lf 4362461201) (lf 4362461201)) (node (lf 12544200348022960848916) (lf 9298167915131978907694) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140204310421687) (lf 1130531062973005892) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1140973581) (lf 1597608) (lf 1140973581) (lf 1140973581)) (node (lf 1405158271937331252) (lf 1144006674933071902) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 2089183) (lf 9150503900445091135552) (lf 2089183) (lf 2089183)) (node (lf 141304358772929) (lf 1071931485487300616) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 156136825323532) (lf 878307492533633076) (lf 156136825323532) (lf 156136825323532)) (node (lf 17114325151) (lf 1116987276863143980) (lf 17114325151) (lf 17114325151)) (node (lf 7047274567) (lf 1130531058946473992) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 9932685332) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630814725) (lf 3342697) (lf 17181769832) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 15033172003) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323595) (lf 8265060173910305767468) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007157) (lf 16845668388) (lf 2007157) (lf 2007157))) (node (node (lf 3020005387) (lf 1008913528579162128) (lf 3020005387) (lf 3020005387)) (node (lf 1482805) (lf 7379508356586416799760) (lf 1482805) (lf 1482805)) (node (lf 1540295950055653398) (lf 105565196386356) (lf 1540295950055653398) (lf 1540295950055653398)) (node (lf 136905775554793) (lf 130852286480454) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 114908697043081) (lf 900814494413422636) (lf 114908697043081) (lf 114908697043081)) (node (lf 1564843) (lf 9297942726354516951070) (lf 1564843) (lf 1564843)) (node (lf 843877) (lf 112163608428616) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 82472767504396) (lf 3260675) (lf 3260675))) (node (node (lf 1843359) (lf 864791194952532022) (lf 1843359) (lf 1843359)) (node (lf 46734143692805) (lf 1144013272673927220) (lf 46734143692805) (lf 46734143692805)) (node (lf 1621361843598311524) (lf 882790748511567884) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3506485) (lf 1107975676205924388) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4764803079) (lf 3342711) (lf 4764803079) (lf 4764803079)) (node (lf 130303739125925) (lf 17046986878) (lf 130303739125925) (lf 130303739125925)) (node (lf 130856783577290) (lf 9372062976718496792620) (lf 130856783577290) (lf 130856783577290)) (node (lf 139104664576213) (lf 91269867552806) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 918813498284261508) (lf 878296495940796446) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 846776247694688404) (lf 9150449830861283524624) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728715) (lf 139650057355316) (lf 1728715) (lf 1728715)) (node (lf 68727329366077) (lf 15838961772) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10182981059645083369476) (lf 1135001672419213347) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 499765) (lf 7822284265248361283614) (lf 499765) (lf 499765)) (node (lf 1990887) (lf 9372062994310682837068) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 140746884169740) (lf 3244301) (lf 3244301))) (node (node (lf 10773348927599370608674) (lf 1135007169977540662) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8412670170696942895236) (lf 1144024267790205000) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1117020816129196200) (lf 137998239203342) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3522881) (lf 11140644902) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155659) (lf 3539285) (lf 114362363281476) (lf 155659)) (node (lf 10847144907794593103878) (lf 1144019866924638272) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128107132035209) (lf 7084360466799689891884) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127590573) (lf 10403086356) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1188989885118226436) (lf 734173610343907344) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 96218744414351) (lf 783718703803252752) (lf 96218744414351) (lf 96218744414351)) (node (lf 1008921229187940496) (lf 105564793733166) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 69827109511223) (lf 138004279394360) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10671497359) (lf 107213927809068) (lf 10671497359) (lf 10671497359)) (node (lf 135802505322663) (lf 9298275985030361579536) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832804045) (lf 9298167919530025418806) (lf 14832804045) (lf 14832804045)) (node (lf 115457101795695841518534718) (lf 1108016360619688046) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 100615985488019) (lf 11678277678) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228243487) (lf 138549069316126) (lf 4228243487) (lf 4228243487)) (node (lf 15906709733) (lf 1130493675550572552) (lf 15906709733) (lf 15906709733)) (node (lf 3490079) (lf 130851414065166) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597587) (lf 3514795) (lf 2097222) (lf 1597587)) (node (lf 92919941079177) (lf 13691805772) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 7379562415175108132908) (lf 1679437) (lf 1679437)) (node (lf 140203773452463) (lf 1107970730551590934) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1138699) (lf 864770297587589136) (lf 1138699) (lf 1138699)) (node (lf 167128854790160) (lf 9150359758868735950864) (lf 167128854790160) (lf 167128854790160)) (node (lf 134704470204565) (lf 139649654702126) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144050661371822262) (lf 1098986071620747332) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 5435957263) (lf 138549740724348) (lf 5435957263) (lf 5435957263)) (node (lf 516157) (lf 7084324430306089467934) (lf 516157) (lf 516157)) (node (lf 1585320401457348688) (lf 116561118134336) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141303956119745) (lf 127552476479496) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1302559) (lf 1008905279020367907) (lf 1302559) (lf 1302559)) (node (lf 17248559293) (lf 900815594260594734) (lf 17248559293) (lf 17248559293)) (node (lf 7449927719) (lf 1098953084124430344) (lf 7449927719) (lf 7449927719)) (node (lf 3326251) (lf 738672806958759958) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221568645) (lf 3309933) (lf 135255903092846) (lf 13221568645)) (node (lf 11745452171) (lf 1117015865977405536) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301325) (lf 9371864818334892130348) (lf 121510062301325) (lf 121510062301325)) (node (lf 68727597867061) (lf 1130533259848810532) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3020005381) (lf 13087408144) (lf 3020005381) (lf 3020005381)) (node (lf 64324987412501) (lf 7084369458605781860368) (lf 64324987412501) (lf 64324987412501)) (node (lf 778323) (lf 7527172400960118521908) (lf 778323) (lf 778323)) (node (lf 140754200477940) (lf 138005219033158) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1543675923) (lf 954857689941966892) (lf 1543675923) (lf 1543675923)) (node (lf 1466523) (lf 8264952079822667284510) (lf 1466523) (lf 1466523)) (node (lf 827427) (lf 139651399532616) (lf 827427) (lf 827427)) (node (lf 3449251) (lf 90169349013516) (lf 3449251) (lf 3449251))) (node (node (lf 1843393) (lf 918834384642531382) (lf 1843393) (lf 1843393)) (node (lf 97926681115941660810297348) (lf 1116992774421282870) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1621361843598295112) (lf 10403020812) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3211577) (lf 1062939679261245476) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2617434119) (lf 3219847) (lf 2617434119) (lf 2617434119)) (node (lf 846771849111306380) (lf 1144052854756982908) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130856783577230) (lf 7822230230848925761582) (lf 130856783577230) (lf 130856783577230)) (node (lf 139104933028053) (lf 11141341222) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 918828891648401540) (lf 819744752982736926) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002857884217955877012) (lf 8265042144118633463824) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1663131) (lf 8265006136212335362102) (lf 1663131) (lf 1663131)) (node (lf 114852565098911132447113276) (lf 16375570548) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12147925125) (lf 1144008871808360492) (lf 12147925125) (lf 12147925125)) (node (lf 1024061) (lf 9298023791147809767454) (lf 1024061) (lf 1024061)) (node (lf 1925315) (lf 138552693194836) (lf 1925315) (lf 1925315)) (node (lf 3244303) (lf 130851279847436) (lf 3244303) (lf 3244303))) (node (node (lf 95119098552453) (lf 1144021519950659638) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027736542807803314182) (lf 1135023665605214292) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449960523) (lf 10403037198) (lf 7449960523) (lf 7449960523)) (node (lf 3293509) (lf 129753513033766) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 129755526299716) (lf 1138821)) (node (lf 127005338443943) (lf 13423108168) (lf 127005338443943) (lf 127005338443943)) (node (lf 127556839309448) (lf 98967589650476) (lf 127556839309448) (lf 127556839309448)) (node (lf 1135037413930598572) (lf 1098963531162615828) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13490004103) (lf 774698303698001936) (lf 13490004103) (lf 13490004103)) (node (lf 855780147877691534) (lf 918826692624613392) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14295916691) (lf 7822338317239982850094) (lf 14295916691) (lf 14295916691)) (node (lf 69826975162423) (lf 138005219033144) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 11745222795) (lf 100066833752118) (lf 11745222795) (lf 11745222795)) (node (lf 1107989974220161174) (lf 819747501761806366) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 794719) (lf 139650191573046) (lf 794719) (lf 794719)) (node (lf 9445881521099733975230) (lf 1152998479547695112) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10134659209) (lf 1116988373153112110) (lf 10134659209) (lf 10134659209)) (node (lf 12953575599) (lf 783720904437121068) (lf 12953575599) (lf 12953575599)) (node (lf 16443613413) (lf 1130511267736879112) (lf 16443613413) (lf 16443613413)) (node (lf 3227941) (lf 9076870019049658892302) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3228003) (lf 127557308317776) (lf 1409359877)) (node (lf 92919873962120) (lf 1008922877850550356) (lf 92919873962120) (lf 92919873962120)) (node (lf 59928551710733) (lf 105564659515436) (lf 59928551710733) (lf 59928551710733)) (node (lf 1990771) (lf 90170355810340) (lf 1990771) (lf 1990771))) (node (node (lf 2885804043) (lf 900799095143686160) (lf 2885804043) (lf 2885804043)) (node (lf 92487031301390908245950482) (lf 6715398548333900709904) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1098995421161226388) (lf 8264961099116549947444) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2039929) (lf 140754334285892) (lf 2039929) (lf 2039929))) (node (node (lf 5435957257) (lf 878297596391964716) (lf 5435957257) (lf 5435957257)) (node (lf 1007679) (lf 94568603549726) (lf 1007679) (lf 1007679)) (node (lf 193520556818512) (lf 9150593972437638709312) (lf 193520556818512) (lf 193520556818512)) (node (lf 1157564759124213952) (lf 17180983304) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1288081174635470862) (lf 12080930868) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 581699) (lf 1135002774884286510) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 698136016963354636) (lf 16040927463) (lf 16040927463)) (node (lf 3309873) (lf 140747555258390) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 1153052362329145452) (lf 11074183301)) (node (lf 3020251149) (lf 16643981347) (lf 3020251149) (lf 3020251149)) (node (lf 8117504253868195217548) (lf 9371900847131911159852) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 112434676557187077582389332) (lf 1098968477287219236) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 95117487743115) (lf 1134996725959720976) (lf 95117487743115) (lf 95117487743115)) (node (lf 64324987297813) (lf 100065222246416) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810643) (lf 112162266251316) (lf 1810643) (lf 1810643)) (node (lf 2056315) (lf 16846028880) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 1008900880973979692) (lf 14161207443) (lf 14161207443)) (node (lf 2056347) (lf 7084369466302363254814) (lf 2056347) (lf 2056347)) (node (lf 942147) (lf 9298113888429124780108) (lf 942147) (lf 942147)) (node (lf 3178761) (lf 7674593209172499939340) (lf 3178761) (lf 3178761))) (node (node (lf 352291) (lf 1008906383028650038) (lf 352291) (lf 352291)) (node (lf 117111478853765) (lf 954868685393788992) (lf 117111478853765) (lf 117111478853765)) (node (lf 136904835899593) (lf 1130533258238197772) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391803) (lf 129753378816036) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134560903) (lf 3441021) (lf 10134560903) (lf 10134560903)) (node (lf 8707709974640019669132) (lf 6346391609265000529936) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388905489) (lf 9297969756748374245422) (lf 44535388905489) (lf 44535388905489)) (node (lf 136905641074869) (lf 1062940781927301158) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 25840603766799) (lf 954852741804097566) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339772796951) (lf 112159850332176) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510321741) (lf 9371810780636921724982) (lf 6510321741) (lf 6510321741)) (node (lf 139104664527069) (lf 2097307) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 954862087049461892) (lf 819750800632234030) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685058221) (lf 8265060166213724373022) (lf 12685058221) (lf 12685058221)) (node (lf 8929278100447367282850) (lf 138553498501216) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 1153052355886694412) (lf 3277077) (lf 3277077))) (node (node (lf 125905424130181) (lf 954868685058244672) (lf 125905424130181) (lf 125905424130181)) (node (lf 40136939708425) (lf 1144037461929738336) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 1071941932995690510) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227975) (lf 1153052357631524902) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 17181474884) (lf 1138823)) (node (lf 100617059360903) (lf 1144024269602144328) (lf 100617059360903) (lf 100617059360903)) (node (lf 7181279307) (lf 7084369473998944649260) (lf 7181279307) (lf 7181279307)) (node (lf 1957999) (lf 85222218055702) (lf 1957999) (lf 1957999))) (node (node (lf 11342520453) (lf 878297594512916496) (lf 11342520453) (lf 11342520453)) (node (lf 1071961176664227982) (lf 1144006673993547792) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158293) (lf 116559910174766) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775538359) (lf 1130517868833275972) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 11745353871) (lf 112161461657676) (lf 11745353871) (lf 11745353871)) (node (lf 35737953558581) (lf 1008898686111711262) (lf 35737953558581) (lf 35737953558581)) (node (lf 778271) (lf 9371846814931498893376) (lf 778271) (lf 778271)) (node (lf 141304359002337) (lf 90169080578056) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1302683) (lf 1144009971319988270) (lf 1302683) (lf 1302683)) (node (lf 12819292319) (lf 900814494748966956) (lf 12819292319) (lf 12819292319)) (node (lf 16443547813) (lf 936833943771676680) (lf 16443547813) (lf 16443547813)) (node (lf 3162407) (lf 90169885884436) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 3178857) (lf 17181573200) (lf 2483134469)) (node (lf 127554691580040) (lf 1117009263874179139) (lf 127554691580040) (lf 127554691580040)) (node (lf 59928551661581) (lf 7527172396562072010796) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662515) (lf 90170355925028) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476787339) (lf 918841536031588368) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 95667175669776) (lf 12282388627) (lf 12282388627)) (node (lf 7986634775) (lf 7379562419573154644020) (lf 7986634775) (lf 7986634775)) (node (lf 66528306077753) (lf 2056262) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731956873) (lf 819749701120606252) (lf 9731956873) (lf 9731956873)) (node (lf 1548459) (lf 7084333437505344225310) (lf 1548459) (lf 1548459)) (node (lf 15101305041) (lf 138551351017536) (lf 15101305041) (lf 15101305041)) (node (lf 3187075) (lf 666609714423037964) (lf 3187075) (lf 3187075))) (node (node (lf 12819095695) (lf 1144013272338382900) (lf 12819095695) (lf 12819095695)) (node (lf 1663171) (lf 900818892795478068) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 738675560435449868) (lf 16040911015) (lf 16040911015)) (node (lf 3309875) (lf 747687701855387684) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1105927) (lf 3195253) (lf 1105927) (lf 1105927)) (node (lf 7315234853) (lf 16912769148) (lf 7315234853) (lf 7315234853)) (node (lf 8707854109071898083468) (lf 136350985551916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 112434676557187076642734132) (lf 140748495478820) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 112709673787525) (lf 1143993478645571600) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702322573477) (lf 7379562399781945344016) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827027) (lf 9150593965840568942644) (lf 1827027) (lf 1827027)) (node (lf 2089211) (lf 1071971070926241872) (lf 2089211) (lf 2089211))) (node (node (lf 5704425491) (lf 13087637548) (lf 5704425491) (lf 5704425491)) (node (lf 4362575917) (lf 100066161770526) (lf 4362575917) (lf 4362575917)) (node (lf 1990885) (lf 9298167931624653324364) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 1062926485121597452) (lf 3293449) (lf 3293449))) (node (node (lf 1400995) (lf 13087719478) (lf 1400995) (lf 1400995)) (node (lf 125908377182341) (lf 918844286421270600) (lf 125908377182341) (lf 125908377182341)) (node (lf 1117020816129425608) (lf 698139315632504846) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375425) (lf 17181212708) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (node (lf 3154468879) (lf 7379409277394614468624) (lf 3154468879) (lf 3154468879)) (node (lf 1513262256791060496) (lf 100067235512366) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 9298276040563618513108) (lf 1130538757541249062) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9961448974183116652550) (lf 10940039198) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 65424767508503) (lf 116557896908816) (lf 65424767508503) (lf 65424767508503)) (node (lf 8389369941) (lf 8265060179407863906358) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513899808129212) (lf 1071984265065775208) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 2080563207) (lf 900827139535339566) (lf 2080563207) (lf 2080563207)) (node (lf 1564735) (lf 116558836432926) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 9372081019704308629600) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 1153011674090078222) (lf 3391773) (lf 3391773))) (node (node (lf 6641602578041397330052) (lf 12885426211) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729796874309) (lf 1144050656069271672) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792429613) (lf 698140415546802196) (lf 68726792429613) (lf 68726792429613)) (node (lf 3244363) (lf 140750642249784) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 548869) (lf 3375445) (lf 2097208) (lf 548869)) (node (lf 1368103) (lf 1135012667535679552) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 95669054717996) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127639725) (lf 882790749048438804) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9740205138888510980100) (lf 107212047671312) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468943) (lf 9297870661063897497616) (lf 7449468943) (lf 7449468943)) (node (lf 14027399313) (lf 7527136368864564609070) (lf 14027399313) (lf 14027399313)) (node (lf 9298276040562678857908) (lf 16844898360) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 96216999387271) (lf 1144003926154002462) (lf 96216999387271) (lf 96216999387271)) (node (lf 93696104730989123407855638) (lf 136349106503696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305045) (lf 9371900852629469298742) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544902529086) (lf 1071986464089030764) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10671546503) (lf 1008901980485435427) (lf 10671546503) (lf 10671546503)) (node (lf 4228309039) (lf 9298167906335885885470) (lf 4228309039) (lf 4228309039)) (node (lf 7852564549) (lf 698136016694919176) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 9530032142) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335435) (lf 3408225) (lf 15972810822) (lf 1335435)) (node (lf 8486285992611741450374) (lf 13690830883) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980235) (lf 9150404810258172526636) (lf 13758980235) (lf 13758980235)) (node (lf 140203773485231) (lf 1130531059885998102) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 110512261177481) (lf 819744752043212816) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362444817) (lf 7527046280379342618640) (lf 4362444817) (lf 4362444817)) (node (lf 12544308438262509879316) (lf 9371954891426951331886) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204310323383) (lf 1062957274601717828) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 44531361898509) (lf 136350717468792) (lf 44531361898509) (lf 44531361898509)) (node (lf 1405189058262908980) (lf 6420241643651337650206) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1826975) (lf 9298077853035035983936) (lf 1826975) (lf 1826975)) (node (lf 141304224751841) (lf 107761266884616) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 156136825651220) (lf 900827139937992756) (lf 156136825651220) (lf 156136825651220)) (node (lf 1581121) (lf 1135001675372658732) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 1062934733338279944) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 127553281785876) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9463472261) (lf 3178861) (lf 134156257230956) (lf 9463472261)) (node (lf 11745468587) (lf 15033720928) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323589) (lf 112161729380396) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727329415253) (lf 1044925283906158628) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5167489035) (lf 9663963152) (lf 5167489035) (lf 5167489035)) (node (lf 31339638579221) (lf 7527082309176361648144) (lf 31339638579221) (lf 31339638579221)) (node (lf 778333) (lf 9150449850652492824628) (lf 778333) (lf 778333)) (node (lf 141303956300009) (lf 138004682096710) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14026940557) (lf 900827139401121836) (lf 14026940557) (lf 14026940557)) (node (lf 1564827) (lf 9371729702649489375262) (lf 1564827) (lf 1564827)) (node (lf 876645) (lf 116561655005256) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 8707538819708075819020) (lf 3293443) (lf 3293443))) (node (node (lf 15101075615) (lf 864791188510081078) (lf 15101075615) (lf 15101075615)) (node (lf 46734412128261) (lf 900819992307105846) (lf 46734412128261) (lf 46734412128261)) (node (lf 1621353597059760200) (lf 1130511268005314572) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3359031) (lf 882795691616272420) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1543626759) (lf 3424633) (lf 1543626759) (lf 1543626759)) (node (lf 103915460010125) (lf 17046683715) (lf 103915460010125) (lf 103915460010125)) (node (lf 122059750981774) (lf 9372080991117006307372) (lf 122059750981774) (lf 122059750981774)) (node (lf 139104664576181) (lf 137999849930790) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7527046280383705464964) (lf 783715955963707422) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1098981675319574692) (lf 9298023783451228373008) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056403) (lf 9372080995515052818484) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675347516) (lf 16846258284) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12147925139) (lf 1135001675037114412) (lf 12147925139) (lf 12147925139)) (node (lf 8389107765) (lf 8265006123018195828766) (lf 8389107765) (lf 8389107765)) (node (lf 1892547) (lf 9372081008709192351820) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 114358605185036) (lf 3293453) (lf 3293453))) (node (node (lf 10773348923200854310916) (lf 1135014320695902262) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172895966150788) (lf 1008918477992099916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1117020815994978472) (lf 882790748645785614) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3547567) (lf 140748629000230) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3359063) (lf 9076734940747651481668) (lf 548883)) (node (lf 10847144912192639614982) (lf 918844280247222307) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127557309112516) (lf 7379508371979579588652) (lf 127557309112516) (lf 127557309112516)) (node (lf 130307497500845) (lf 16845537300) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9731907719) (lf 878288798419763216) (lf 9731907719) (lf 9731907719)) (node (lf 131403384971431) (lf 819747500822282256) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 9298023799943902789678) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 130852286480440) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745239183) (lf 95668787241006) (lf 11745239183) (lf 11745239183)) (node (lf 135801968320663) (lf 9372062961325334003728) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353237) (lf 9371954895824997842998) (lf 16980353237) (lf 16980353237)) (node (lf 141304358953199) (lf 1130538762373087342) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 100615985488007) (lf 11677491246) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523341871) (lf 139648580960286) (lf 8523341871) (lf 8523341871)) (node (lf 16443580645) (lf 1130494775062216712) (lf 16443580645) (lf 16443580645)) (node (lf 3522847) (lf 135249460641806) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 140753326932038) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 1117004865827602499) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162635) (lf 7527136367765052981292) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911023) (lf 1130538756467507222) (lf 16040911023) (lf 16040911023))) (node (node (lf 1006739467) (lf 864780748316999696) (lf 1006739467) (lf 1006739467)) (node (lf 167130062749712) (lf 9297933711458680799248) (lf 167130062749712) (lf 167130062749712)) (node (lf 1098999269653364932) (lf 9372062977818008420398) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1117028513516142774) (lf 1130537660042870852) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1140957193) (lf 138549740404803) (lf 1140957193) (lf 1140957193)) (node (lf 499763) (lf 7527046288075924013086) (lf 499763) (lf 499763)) (node (lf 1585320401457348688) (lf 9298113881832055013440) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1157564759124410592) (lf 129751499767816) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 1288063580368977934) (lf 1008905283517022260) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 140750441922748) (lf 918829992770109486) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986798663) (lf 1107970729612066824) (lf 7986798663) (lf 7986798663)) (node (lf 3178801) (lf 90170020102166) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000375941) (lf 3162479) (lf 17181818990) (lf 10000375941)) (node (lf 15772016811) (lf 1135030262339436640) (lf 15772016811) (lf 15772016811)) (node (lf 130306155323533) (lf 8265096202707324796972) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528305913909) (lf 1071946881670430756) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5167489029) (lf 1116982327450206224) (lf 5167489029) (lf 5167489029)) (node (lf 31339638464533) (lf 7379517363785671557136) (lf 31339638464533) (lf 31339638464533)) (node (lf 778315) (lf 8265042163909842763828) (lf 778315) (lf 778315)) (node (lf 136905708437736) (lf 17181139014) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 3422724115) (lf 954870334929666092) (lf 3422724115) (lf 3422724115)) (node (lf 2056371) (lf 98966650126366) (lf 2056371) (lf 2056371)) (node (lf 942183) (lf 9372062992111659581512) (lf 942183) (lf 942183)) (node (lf 3514795) (lf 8707601870102859120652) (lf 3514795) (lf 3514795))) (node (node (lf 123158188507280) (lf 954863187500105782) (lf 123158188507280) (lf 123158188507280)) (node (lf 97926681115943859833552900) (lf 1135007172930797622) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136904835915977) (lf 16845471756) (lf 136904835915977) (lf 136904835915977)) (node (lf 3277113) (lf 140748494782500) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4764917767) (lf 3375485) (lf 4764917767) (lf 4764917767)) (node (lf 1062952877763674276) (lf 1144052852273938499) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130856783528078) (lf 8264952088618760306734) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104933028021) (lf 16845684774) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1171471) (lf 864780749256523806) (lf 1171471) (lf 1171471)) (node (lf 1098981675319459988) (lf 109960827043856) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9224371956932425629850) (lf 105565330604086) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224719085) (lf 16846323828) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14295408773) (lf 1144021519279570988) (lf 14295408773) (lf 14295408773)) (node (lf 12953559221) (lf 9371810767442782191646) (lf 12953559221) (lf 12953559221)) (node (lf 1925283) (lf 139652204838996) (lf 1925283) (lf 1925283)) (node (lf 3326223) (lf 135249326424076) (lf 3326223) (lf 3326223))) (node (node (lf 125905692598437) (lf 900827140743299136) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 15033761888) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 16845488142) (lf 16040960235) (lf 16040960235)) (node (lf 3342661) (lf 134151559610406) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 130855037943876) (lf 1204357)) (node (lf 100616656707719) (lf 13422362691) (lf 100616656707719) (lf 100616656707719)) (node (lf 127557309112456) (lf 9150395803058917769260) (lf 127557309112456) (lf 127557309112456)) (node (lf 1067481769849749676) (lf 1130537656821645332) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9731907717) (lf 774708755769425936) (lf 9731907717) (lf 9731907717)) (node (lf 1071961176664260774) (lf 954855489643642896) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309182611) (lf 112161863598126) (lf 16309182611) (lf 16309182611)) (node (lf 8523800631) (lf 107762541969476) (lf 8523800631) (lf 8523800631))) (node (node (lf 96217938911367) (lf 100066832965686) (lf 96217938911367) (lf 96217938911367)) (node (lf 1107986125593821334) (lf 864783498035593246) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8523620447) (lf 9372080996614564446262) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099197104318) (lf 1152999579059339272) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1237129) (lf 1135002774548742190) (lf 1237129) (lf 1237129)) (node (lf 12953575583) (lf 810742502201393196) (lf 12953575583) (lf 12953575583)) (node (lf 15906676933) (lf 85221278531592) (lf 15906676933) (lf 15906676933)) (node (lf 3260709) (lf 1153052356020912142) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483101701) (lf 3260771) (lf 129756331606096) (lf 2483101701)) (node (lf 127554691580068) (lf 14228414548) (lf 127554691580068) (lf 127554691580068)) (node (lf 59928820162629) (lf 9150449846254446313516) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986913395) (lf 137999715598372) (lf 7986913395) (lf 7986913395))) (node (node (lf 5033287691) (lf 900827137522073616) (lf 5033287691) (lf 5033287691)) (node (lf 12282405043) (lf 7084333429808762830864) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 100067638165556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528440393833) (lf 114359611818054) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 79724190736521) (lf 810742501865848876) (lf 79724190736521) (lf 79724190736521)) (node (lf 11585104751533025017898) (lf 9150359766565317345310) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 193520556802128) (lf 9298167925027583557696) (lf 193520556802128) (lf 193520556802128)) (node (lf 1157564758855778496) (lf 1153051256106614792) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 10551960982613777367054) (lf 13087703092) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 614467) (lf 1144009974139043886) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 698139315498287116) (lf 16577798375) (lf 16577798375)) (node (lf 3326257) (lf 114359276273686) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221666949) (lf 3309935) (lf 1153055660864077932) (lf 13221666949)) (node (lf 7315234859) (lf 16644333688) (lf 7315234859) (lf 7315234859)) (node (lf 8707800064226900869260) (lf 123156845821996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 112434676557187077582389300) (lf 1130537657895387172) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 112709673787531) (lf 1134986279256612880) (lf 112709673787531) (lf 112709673787531)) (node (lf 93091568025198314593337380) (lf 9150404794865009737744) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810635) (lf 8265096207105371308084) (lf 1810635) (lf 1810635)) (node (lf 1024123) (lf 1044949473161969744) (lf 1024123) (lf 1024123))) (node (node (lf 7748434236364146507923) (lf 1008913530458210348) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150015983770) (lf 7527091324072197799966) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 106994141370981130044981282) (lf 9371900864724097204300) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 8707610877302113878028) (lf 3211529) (lf 3211529))) (node (node (lf 417827) (lf 1008913531129298998) (lf 417827) (lf 417827)) (node (lf 125907571875973) (lf 1008911880922333248) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835899561) (lf 1071941932861472780) (lf 136904835899561) (lf 136904835899561)) (node (lf 3506491) (lf 130852890460196) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208302727) (lf 3506557) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763625100) (lf 6641539514444890226704) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750395921) (lf 9371756733043346669614) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104664461525) (lf 1130533259983028262) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 25840603750411) (lf 1008895937332641822) (lf 25840603750411) (lf 25840603750411)) (node (lf 34638441930791) (lf 9150503874056812068880) (lf 34638441930791) (lf 34638441930791)) (node (lf 8389402717) (lf 109963377180726) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345131228) (lf 2097275) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1237015) (lf 878301994572759086) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 112160789856286) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 139653010145376) (lf 1876069) (lf 1876069)) (node (lf 3162391) (lf 1153055654421626892) (lf 3162391) (lf 3162391))) (node (node (lf 99517413499013) (lf 954868679756505152) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874311) (lf 16644374648) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941613) (lf 1130534357884059662) (lf 1941613) (lf 1941613)) (node (lf 3293511) (lf 9076897053841562697766) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1153051260133146692) (lf 1204359)) (node (lf 127005875364007) (lf 954875282128011340) (lf 127005875364007) (lf 127005875364007)) (node (lf 5167996939) (lf 7527091331768779194412) (lf 5167996939) (lf 5167996939)) (node (lf 69826438324271) (lf 137998776188950) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 13490004101) (lf 810737552788455440) (lf 13490004101) (lf 13490004101)) (node (lf 8781505959233624260750) (lf 6420241635954756255760) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995510293) (lf 9298113871936450363438) (lf 51132995510293) (lf 51132995510293)) (node (lf 140204444672231) (lf 13154607172) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 6420178585566483398790) (lf 116561320149076) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 66524279136309) (lf 11275583518) (lf 66524279136309) (lf 66524279136309)) (node (lf 8523603999) (lf 7822338327135587500096) (lf 8523603999) (lf 8523603999)) (node (lf 141304359002305) (lf 1153011673687425032) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1269907) (lf 819754099167117364) (lf 1269907) (lf 1269907)) (node (lf 17114325175) (lf 918828893258481708) (lf 17114325175) (lf 17114325175)) (node (lf 15369543845) (lf 10402988040) (lf 15369543845) (lf 15369543845)) (node (lf 3211559) (lf 91269397528596) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630618117) (lf 3211625) (lf 1153051260938453072) (lf 4630618117)) (node (lf 127554691563656) (lf 1144030864524427348) (lf 127554691563656) (lf 127554691563656)) (node (lf 100344237589254090412032012) (lf 7822320301741961707564) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577880243) (lf 137999715713060) (lf 16577880243) (lf 16577880243))) (node (node (lf 7453250302387237781643) (lf 954852740864573456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308953267) (lf 9150368766067990708240) (lf 16308953267) (lf 16308953267)) (node (lf 7986536471) (lf 7527136372163099492404) (lf 7986536471) (lf 7986536471)) (node (lf 1693419988264583272) (lf 127553751547974) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 114908697059465) (lf 864785690750451747) (lf 114908697059465) (lf 114908697059465)) (node (lf 1548443) (lf 7822203200455068467230) (lf 1548443) (lf 1548443)) (node (lf 17248821469) (lf 139650862661696) (lf 17248821469) (lf 17248821469)) (node (lf 3195139) (lf 7674512144379207122956) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140077751713934) (lf 1144013269854871604) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1728707) (lf 1008905283852566580) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 1130493675819008012) (lf 16577781927) (lf 16577781927)) (node (lf 3375413) (lf 91270471270436) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1006706695) (lf 3277173) (lf 1006706695) (lf 1006706695)) (node (lf 7315365933) (lf 16912449603) (lf 7315365933) (lf 7315365933)) (node (lf 16040845521) (lf 138550008840236) (lf 16040845521) (lf 16040845521)) (node (lf 139104933028083) (lf 137999849816102) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 112711552868493) (lf 1144021517400522768) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322573461) (lf 7527136352371890192400) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827019) (lf 9298167918430513791028) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 1098992668690514000) (lf 2056435) (lf 2056435))) (node (node (lf 3556941829) (lf 1116987273641295907) (lf 3556941829) (lf 3556941829)) (node (lf 532541) (lf 9297978755151535980574) (lf 532541) (lf 532541)) (node (lf 1876163) (lf 136353133035596) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 107761535320076) (lf 3326217) (lf 3326217))) (node (node (lf 1466531) (lf 1116992771199623222) (lf 1466531) (lf 1466531)) (node (lf 8412670172896167502018) (lf 954873083440300104) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1117020816129425576) (lf 738675560569667598) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3408193) (lf 1153051257985663012) (lf 3408193) (lf 3408193)))) (node (node (node (lf 747680011046158471) (lf 3408255) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 7449468971) (lf 7526983229984559317008) (lf 7449468971) (lf 7449468971)) (node (lf 14027432137) (lf 9150404811357684154414) (lf 14027432137) (lf 14027432137)) (node (lf 9298276040563618513076) (lf 140748629696550) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9961448981879765196810) (lf 10603749406) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 65424633258007) (lf 9298113855443775946768) (lf 65424633258007) (lf 65424633258007)) (node (lf 761941) (lf 112162400469046) (lf 761941) (lf 761941)) (node (lf 9335178535360133824700) (lf 1130534363923857512) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3691241495) (lf 918829992434565166) (lf 3691241495) (lf 3691241495)) (node (lf 4362592311) (lf 9298113863140357341214) (lf 4362592311) (lf 4362592311)) (node (lf 7047258149) (lf 138555109113976) (lf 7047258149) (lf 7047258149)) (node (lf 3440925) (lf 1153012773601722382) (lf 3440925) (lf 3440925))) (node (node (lf 8412526040113757855906) (lf 12886237248) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120437257) (lf 1144052855092527228) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792233005) (lf 738675560972320788) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293515) (lf 573496) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 90119) (lf 3391829) (lf 140753863868472) (lf 90119)) (node (lf 10846928735012479320070) (lf 1144019866924613667) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912455598217) (lf 9297942734051098345516) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307900154029) (lf 1130511268542185492) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1188989884648439812) (lf 107214463729699) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 61026049810471) (lf 9371657637358869921808) (lf 61026049810471) (lf 61026049810471)) (node (lf 123709085556937) (lf 7822284274044454305838) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023543) (lf 138002668585016) (lf 2023543) (lf 2023543))) (node (node (lf 9731956871) (lf 1144021518340046878) (lf 9731956871) (lf 9731956871)) (node (lf 135801968418983) (lf 138548129792016) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101305037) (lf 123157516910646) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902398014) (lf 1130534364192292972) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12282224791) (lf 1008901984982138926) (lf 12282224791) (lf 12282224791)) (node (lf 4228309023) (lf 9371954882630858309662) (lf 4228309023) (lf 4228309023)) (node (lf 7852564517) (lf 698139315229851656) (lf 7852564517) (lf 7852564517)) (node (lf 3408159) (lf 140747018387470) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597579) (lf 3440993) (lf 16375513158) (lf 1597579)) (node (lf 8486322021408760414342) (lf 13691543628) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1925323) (lf 9297978762848117375020) (lf 1925323) (lf 1925323)) (node (lf 16040943791) (lf 1130534358420930582) (lf 16040943791) (lf 16040943791))) (node (node (lf 13490266249) (lf 819734301515366416) (lf 13490266249) (lf 13490266249)) (node (lf 1369129474180087824) (lf 7822194185559232315408) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 134704470319301) (lf 136351119769646) (lf 134704470319301) (lf 134704470319301)) (node (lf 1144050661371822310) (lf 1130533261996294212) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 1140973577) (lf 136350717116483) (lf 1140973577) (lf 1140973577)) (node (lf 1405189058732695606) (lf 6641602572536254922782) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 17114587295) (lf 9371864829330008408128) (lf 17114587295) (lf 17114587295)) (node (lf 141304224751809) (lf 9127378952) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 156136825651212) (lf 918833285130903604) (lf 156136825651212) (lf 156136825651212)) (node (lf 1441187619047702584) (lf 1144008874627416108) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986864231) (lf 1071941932593037320) (lf 7986864231) (lf 7986864231)) (node (lf 3195179) (lf 17181081620) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000343173) (lf 3195245) (lf 135255768875116) (lf 10000343173)) (node (lf 11611234443) (lf 15033172035) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 9150503889449974857772) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727329415221) (lf 1130531060825522212) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3020038157) (lf 10939924496) (lf 3020038157) (lf 3020038157)) (node (lf 64325255864371) (lf 98965710602256) (lf 64325255864371) (lf 64325255864371)) (node (lf 761939) (lf 9298023803242437673012) (lf 761939) (lf 761939)) (node (lf 141303956283625) (lf 134150821412934) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14026940553) (lf 918828892922937388) (lf 14026940553) (lf 14026940553)) (node (lf 2056383) (lf 6715425577628246376478) (lf 2056383) (lf 2056383)) (node (lf 942181) (lf 136352864600136) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 1153003977374351372) (lf 3350935) (lf 3350935))) (node (node (lf 1581201) (lf 900827140072210486) (lf 1581201) (lf 1581201)) (node (lf 97926090784102505085681668) (lf 1008906383364194358) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282196222757368004680) (lf 85221546967052) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424567) (lf 107763145932836) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 2617368583) (lf 2617368583)) (node (lf 130304812884133) (lf 17047249022) (lf 130304812884133) (lf 130304812884133)) (node (lf 130855844003982) (lf 7084360467899201519662) (lf 130855844003982) (lf 130855844003982)) (node (lf 134706483601589) (lf 936839992360697894) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 918828891648401546) (lf 878297595452440606) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1098981675319574676) (lf 9371810759746200797200) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1728667) (lf 7527136373262611120182) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675216444) (lf 15973179502) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14295408787) (lf 1135014320024813612) (lf 14295408787) (lf 14295408787)) (node (lf 499757) (lf 105563719991326) (lf 499757) (lf 499757)) (node (lf 1892515) (lf 123159530176596) (lf 1892515) (lf 1892515)) (node (lf 3162383) (lf 1153035863212032012) (lf 3162383) (lf 3162383))) (node (node (lf 10773348927598900822020) (lf 1144014371850010678) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6912811079) (lf 13691584588) (lf 6912811079) (lf 6912811079)) (node (lf 7449976939) (lf 85221681184782) (lf 7449976939) (lf 7449976939)) (node (lf 3195205) (lf 114360350015526) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 1153035866970128452) (lf 77978150488493595035746308)) (node (lf 100617059377319) (lf 918844288233209928) (lf 100617059377319) (lf 100617059377319)) (node (lf 114362699776136) (lf 7527082324569524437036) (lf 114362699776136) (lf 114362699776136)) (node (lf 139104127393965) (lf 1044920335634071572) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 92918464454791) (lf 92369916657680) (lf 92918464454791) (lf 92918464454791)) (node (lf 105015105872015) (lf 864783497096069136) (lf 105015105872015) (lf 105015105872015)) (node (lf 696403) (lf 9371810776238875213870) (lf 696403) (lf 696403)) (node (lf 8523800691) (lf 138005084799032) (lf 8523800691) (lf 8523800691))) (node (node (lf 96217938911371) (lf 98967322124340) (lf 96217938911371) (lf 96217938911371)) (node (lf 855784546461073558) (lf 9372080975723843518480) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16980353229) (lf 136351656640566) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099734106334) (lf 140754334695542) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 819742003734659206) (lf 13087653934) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8523341855) (lf 9372062969021915398174) (lf 8523341855) (lf 8523341855)) (node (lf 15638241477) (lf 74775045537800) (lf 15638241477) (lf 15638241477)) (node (lf 3178789) (lf 17181032462) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3162467) (lf 140753863868486) (lf 1089541)) (node (lf 128104447402121) (lf 1135019269370642508) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388921869) (lf 7822284272944942678060) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718383) (lf 747687708499165220) (lf 17114718383) (lf 17114718383))) (node (node (lf 2885787659) (lf 900799095143424016) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 9371720687753653223440) (lf 1466419) (lf 1466419)) (node (lf 990909030104334484) (lf 9372080992216517935150) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1144050661371723958) (lf 1107993270875504708) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 44531361882121) (lf 139649252352126) (lf 44531361882121) (lf 44531361882121)) (node (lf 1007677) (lf 7822194193255813709854) (lf 1007677) (lf 1007677)) (node (lf 193520556818524) (lf 9371900858127027437632) (lf 193520556818524) (lf 193520556818524)) (node (lf 1157564759124410560) (lf 134149546344456) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 1288081172555022350) (lf 1008913530995081268) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1597507) (lf 1008901985317683246) (lf 1597507) (lf 1597507)) (node (lf 7986798631) (lf 1130538755527983112) (lf 7986798631) (lf 7986798631)) (node (lf 3211569) (lf 107762206408726) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074117765) (lf 3211631) (lf 17181868148) (lf 11074117765)) (node (lf 1417261) (lf 1135030264486920288) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 116559775957036) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727329300533) (lf 1130534359360454692) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5167751181) (lf 1116971880478695440) (lf 5167751181) (lf 5167751181)) (node (lf 64325255864357) (lf 7527091316375616405520) (lf 64325255864357) (lf 64325255864357)) (node (lf 12765696389844770111562) (lf 109963242962996) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 140754200477928) (lf 17181925446) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 12013707411) (lf 1008900880973791267) (lf 12013707411) (lf 12013707411)) (node (lf 1400987) (lf 9297969747952281223198) (lf 1400987) (lf 1400987)) (node (lf 843843) (lf 8265096220299510841420) (lf 843843) (lf 843843)) (node (lf 3547567) (lf 9076536751577721241612) (lf 3547567) (lf 3547567))) (node (node (lf 303139) (lf 954863182198366262) (lf 303139) (lf 303139)) (node (lf 117111747322053) (lf 1144014372185554998) (lf 117111747322053) (lf 117111747322053)) (node (lf 136904835915945) (lf 1044920335097200652) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309881) (lf 114360215797796) (lf 3309881) (lf 3309881)))) (node (node (node (lf 4765048839) (lf 3391869) (lf 4765048839) (lf 4765048839)) (node (lf 1062944631225090188) (lf 1144052856904466556) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 98967723868206) (lf 1712209) (lf 1712209)) (node (lf 136905641205973) (lf 1044926383417786406) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 17043571204107) (lf 900827138461597726) (lf 17043571204107) (lf 17043571204107)) (node (lf 1499191) (lf 9371846788543219826704) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 9150449851752004452406) (lf 1810525) (lf 1810525)) (node (lf 141304224653533) (lf 16510050422) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14295670933) (lf 810743601377476654) (lf 14295670933) (lf 14295670933)) (node (lf 12953559213) (lf 109961766567966) (lf 12953559213) (lf 12953559213)) (node (lf 1990851) (lf 9372081013107238862932) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 17181016076) (lf 3178773) (lf 3178773))) (node (node (lf 99517145063557) (lf 918839882200670272) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535120453701) (lf 1117015864165466208) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726091) (lf 1044920335231418382) (lf 15906726091) (lf 15906726091)) (node (lf 3162439) (lf 17181229094) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 134153572876356) (lf 1335429)) (node (lf 127005875314855) (lf 13423370312) (lf 127005875314855) (lf 127005875314855)) (node (lf 1044949476249731208) (lf 9297969755648862617644) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1135037413930401964) (lf 1130538756333289492) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 92918464454789) (lf 878296495001272336) (lf 92918464454789) (lf 92918464454789)) (node (lf 1071952929991475342) (lf 11275468816) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1089987672217763986) (lf 9150503890549486485550) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 113039213253971786519593014) (lf 138001863196740) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 10671480967) (lf 105564391891008) (lf 10671480967) (lf 10671480967)) (node (lf 1107989974220062870) (lf 900812295054622750) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510338079) (lf 109964048269376) (lf 6510338079) (lf 6510338079)) (node (lf 9408965512754617893054) (lf 81372987424776) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1220745) (lf 1135002771931029550) (lf 1220745) (lf 1220745)) (node (lf 17114341567) (lf 819749701456150572) (lf 17114341567) (lf 17114341567)) (node (lf 15906676901) (lf 74775045652488) (lf 15906676901) (lf 15906676901)) (node (lf 3309861) (lf 1153056754067488782) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 134154378182736) (lf 4630585349)) (node (lf 1044928033423917192) (lf 14227767363) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535388872717) (lf 9298023798844391161900) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577896691) (lf 882795697320525860) (lf 16577896691) (lf 16577896691))) (node (node (lf 9597722763) (lf 918813493921341456) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 7527055287578597376016) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653250196) (lf 9297978767246163886132) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528440393785) (lf 1269830) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 9731956877) (lf 878300894926897196) (lf 9731956877) (lf 9731956877)) (node (lf 1564861) (lf 9297933719155262193694) (lf 1564861) (lf 1564861)) (node (lf 15101321425) (lf 9371954901322555981888) (lf 15101321425) (lf 15101321425)) (node (lf 1157563659344150720) (lf 1153056753664835592) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 10671546511) (lf 1116991671687995444) (lf 10671546511) (lf 10671546511)) (node (lf 680003) (lf 819754099502661684) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 666609718919331852) (lf 15638257831) (lf 15638257831)) (node (lf 3195187) (lf 127553416003606) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13221798021) (lf 3342703) (lf 9076897093423981297774) (lf 13221798021)) (node (lf 59926403964941) (lf 16643981379) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898132620) (lf 9150593961442522431532) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 112434676557187077582258228) (lf 1107975678689460260) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 112711552835723) (lf 1135014318145765392) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337364) (lf 9297978747454954586128) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056413) (lf 116560312827956) (lf 2056413) (lf 2056413)) (node (lf 1040507) (lf 1062963871671484496) (lf 1040507) (lf 1040507))) (node (node (lf 1220629) (lf 11544059948) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 7822239229252087496734) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 123158993305676) (lf 1892581) (lf 1892581)) (node (lf 3227913) (lf 1153012773467504652) (lf 3227913) (lf 3227913))) (node (node (lf 1351843) (lf 12214255651) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 12886278208) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108474212521) (lf 1098963530625744908) (lf 128108474212521) (lf 128108474212521)) (node (lf 3522875) (lf 134151425392676) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10134610055) (lf 3539325) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 6715326490739862650896) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 7084369475098456277038) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664461493) (lf 1071947981182058534) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 25840603750407) (lf 1008913529518686238) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339772698647) (lf 9298077826646756917264) (lf 31339772698647) (lf 31339772698647)) (node (lf 794717) (lf 9150485880549023481910) (lf 794717) (lf 794717)) (node (lf 9445872513900345131196) (lf 2097403) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 30238650327059) (lf 864786796906020910) (lf 30238650327059) (lf 30238650327059)) (node (lf 16980091053) (lf 9298077834343338311710) (lf 16980091053) (lf 16980091053)) (node (lf 7315726437) (lf 9298276029010826690656) (lf 7315726437) (lf 7315726437)) (node (lf 3277079) (lf 6125057700878335901710) (lf 3277079) (lf 3277079))) (node (node (lf 125906229502117) (lf 1008911876090232867) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453641) (lf 16912810108) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792478797) (lf 1098963530759962638) (lf 68726792478797) (lf 68726792478797)) (node (lf 3342663) (lf 1153055656166457382) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 13959299142) (lf 1335431)) (node (lf 127005338427527) (lf 954875284275494988) (lf 127005338427527) (lf 127005338427527)) (node (lf 12175328511995280900106) (lf 7822239236948668891180) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 69826438291503) (lf 10403102742) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 110512261111941) (lf 810727102260609040) (lf 110512261111941) (lf 110512261111941)) (node (lf 4362461229) (lf 6715389541134645952528) (lf 4362461229) (lf 4362461229)) (node (lf 64327135043605) (lf 123156980039726) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204444672183) (lf 16845930564) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1187857) (lf 1376291) (lf 1187857) (lf 1187857)) (node (lf 66524816023607) (lf 1116985077168799774) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843423) (lf 8265060184905422045248) (lf 1843423) (lf 1843423)) (node (lf 141304358969569) (lf 91268592222216) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1269899) (lf 819754092724666420) (lf 1269899) (lf 1269899)) (node (lf 12819226783) (lf 954857690277511212) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 16845438984) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 882786895388934164) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483200005) (lf 3228009) (lf 129757942218856) (lf 2483200005)) (node (lf 1400875) (lf 1144030862041055299) (lf 1400875) (lf 1400875)) (node (lf 100344827885064449117683724) (lf 109962706092076) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16309182643) (lf 11007123492) (lf 16309182643) (lf 16309182643))) (node (node (lf 1155085) (lf 954870333050617872) (lf 1155085) (lf 1155085)) (node (lf 16308920467) (lf 9371729694952907980816) (lf 16308920467) (lf 16308920467)) (node (lf 1540295950055653446) (lf 7822284277342989189172) (lf 1540295950055653446) (lf 1540295950055653446)) (node (lf 1693419988264583224) (lf 138004279394374) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 14026940559) (lf 864785697394393132) (lf 14026940559) (lf 14026940559)) (node (lf 2056381) (lf 8264925058224903012382) (lf 2056381) (lf 2056381)) (node (lf 17248821457) (lf 9298276011418640646208) (lf 17248821457) (lf 17248821457)) (node (lf 3219847) (lf 8707529812508821061644) (lf 3219847) (lf 3219847))) (node (node (lf 1302673) (lf 1144021519816441908) (lf 1302673) (lf 1302673)) (node (lf 1613893) (lf 12080971828) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 747682759690207244) (lf 1908841) (lf 1908841)) (node (lf 3391797) (lf 1153012775078117412) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1543577607) (lf 3211639) (lf 1543577607) (lf 1543577607)) (node (lf 7315234829) (lf 16913031292) (lf 7315234829) (lf 7315234829)) (node (lf 14966988943) (lf 139649520484396) (lf 14966988943) (lf 14966988943)) (node (lf 136905641320661) (lf 882796796832153638) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 112711552835717) (lf 92369916772382) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702859460773) (lf 7822284257551779889168) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056415) (lf 136351522422836) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 15570526312) (lf 2056427) (lf 2056427))) (node (node (lf 5704425477) (lf 1116987276527599660) (lf 5704425477) (lf 5704425477)) (node (lf 8389140541) (lf 9371765731446508404766) (lf 8389140541) (lf 8389140541)) (node (lf 1876131) (lf 138552156323916) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 1153029266142167052) (lf 3178765) (lf 3178765))) (node (node (lf 1351717) (lf 1116999922186387510) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 13423149128) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1049465172316979368) (lf 747682759824424974) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3440961) (lf 11140530214) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 3154436111) (lf 7822131135164449013776) (lf 3154436111) (lf 3154436111)) (node (lf 15101206733) (lf 9297978763947629002798) (lf 15101206733) (lf 15101206733)) (node (lf 9298276040563618382004) (lf 107762541953080) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 9961448981879765196806) (lf 13087522846) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 65424633159703) (lf 9371900831738748370960) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369933) (lf 9371864823832450269238) (lf 8389369933) (lf 8389369933)) (node (lf 2089087) (lf 1099005862830047336) (lf 2089087) (lf 2089087))) (node (node (lf 10256632915856606773254) (lf 918841538044854318) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362592303) (lf 9371900839435329765406) (lf 4362592303) (lf 4362592303)) (node (lf 7852630117) (lf 139654620758136) (lf 7852630117) (lf 7852630117)) (node (lf 3473693) (lf 9529917454) (lf 3473693) (lf 3473693))) (node (node (lf 8412490009117514285188) (lf 12885450816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259970569) (lf 6641611587432091074604) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429720636300764741676) (lf 1130493676355878932) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3457357) (lf 13959299128) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p36985 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46748aa43e387720f8a8eac0fb0ed61fca8d9c5b50bb91f9e1a482928f5b1f9c435806f23651e6e3d6879a8eeb21a43ba51d385ee08328e5c3b900a2472a8e8c42108d145560e89154a39f179c2ff51cd8aca159c016519ba3361fd28e5c44f07c146768ce87a4a39316a431051c78b520faa8e2c04d01c5470e2db85dca3831e6c4348753011146fe03183eaa37b1a642b951bb8a461c5a185c6ed0e5d0c1e183830b06a946e62a1913a906321ac4188554844f076411351b78eaa020a8dad141010546ce3f89150a33f018c8cf8082a363008c07451af83a201848aac5af22a9022e2f6861481130224000808aa35b18dc376867aa3571dec3c351a9849a0d528a0d1410fcd469e0e885b104194696412852ca293074417b91490111468e13f820aa3430bbc356519f8eba46763ec87f722a1210e42187a48eef0bdc35d82d1223e1dda8c7d18f010d466e41087a2a33315a431851978b8e46561f59193a25620ea8c8c2810415463e3ae87d90fee0faa8c6c12d0101462e31b85990ae541b61dc906ca31301348af518785fe1dda421c7d91086170a8c2c8412307021c18bc8210eb50c5618a8341062d44860e79120a30319ec15c86188eef07443bb517f83a20be4106913d0b9145f63cf876b90c21daa3bbc5a500d60832176c8530eed05c60f7817105d30bb419c82e8a2f71b5c28a838f0e0e45e683181b0a18f0e848634685880a163c2ed467f8842119230cc6850ab619fa30bc6190ab2185a8bbc5a30b8d45d62ce8202a2e702dc070517187320c3a8b7c571005945b62ca844f0c3145ae3ec8842a2d3165485347ef90d21fbc1f541e5839e00ec13081e4a2c318dc8b046af816e0472355c6ab0ac61aba114c5bd0451459e1c990cca2cb220c3ebc3350fca1f5a8b1c30510fe1f1e43387c6a2c316e438686a8a2bf02dc071515d833e038a8adc4910c81216e435885aa2b3076c123802ca2af1c34318513787d644dc044513b80c644ea8aac2f90419454e00f8572a2a316c41f5c3b307d52176429885ca29f0ad41aa514d867a0d3c135514b83b216ec2b95149841a451e3f18752a28b147c2325143810a1e463c8914190d61d5241fc83f0f6321843d8513f8b8a082c89ec7e310751eb643487aca2770ecc1f59139810a44de3f7887990d21d4a402c87910f6201289ac2450525385674782cd1c2944ce25088731013219c40451318c5e44be08e846490df16cc2ee474990de1d24896c8250a5d219643986bf0e971d2c43243c987620f22895c8690fdd44a626c84eb08a5449e0e781e48dcb1b541b286e4a2471b748915125876215ec1fd83c8a24718e42765121859a15f401f81e6a23f0c943cd88690f91447633c86f881d7149c1d1871481cf039c00980eaa237142c1e78452a2330e5c36d86990e421c4a88bc6750cc615ca264c3690bfa1ba2220c82910561f8221fc43f0992110288ac4f10a55444e36c850d0cd61bf2888c3970e29443e261910d90221e2237dc50f0df5442e21386df0a46188c38a83430be5442636c86f90df618dc2c985728e7f01541ef473d801e1cfc39e51078db61a6438984db0c814416298870922074184411510187421c5a87fc58f07b943f62c8822d0bbd43ee2be81e4a1f30e7438844a9894e12a4276428b8a52073205dc0bb0516047287bc2bd06a943d62858456a1e719cc36650f1856a0c42877c7990f951c5e36d87168f9b214c3e650eb877243aa876c3b903ae015c01650eb87ca11f41f150e98a1613b23b8c86b0ee12136434884ca1cf0db40e64df59bea37cc27650e58f3220f285bc59d00ae0f823f5c8210fd51e6643587908e8f1d1c3cc40bd833e02f23c2d0b70f09438e283842108fe114a870c2db0b3618ec34150df83d600b2869d0d30f09437630d82988ea31e143a890db904614c286cc6db045216ec2de8716a1af16f411350d583b208a2869c87b104543460b3816d0059433e08d90cd848a0a62865c50b095d432685c8530a18f1b6c291862f0e294316283848708a51fa63f4876390c21d8a3b9c8530ee521264308848a18718dc33d50c18db21bea85fc86b0fcd42f6411880d90f6203285dc77b104942e68348824a16f21ec43648139056204a408c74b102142d63f588210f2d42ce0e08b78a163143c22c50af86de423a856c5d9082d1df63e088670ef91c4636d8710a1571f9c435883ca153192c1b286e6a14f17b430950a58f82219c43950a3848a0a52850c5b50bb51796122860d03da09b22f1c5e30aae179284fc26b06aa077c15782d4a13b1d3443a509b817e17d4847509982e20f6425b5097a0c221b284ad06921130d8c844509386920a72848c1db03ba0d52847c24504e1423657682a5187d422e36c83770c1e1bf2837c6d520dd422636a85030c961b9a843d071074d42163ee877b90e21dea841c1e906e609aa3dfc8710f7d42061dd83bd09d941fe45a88b1005941f624784a4a0f7123c261507982ae190c2585077856a41d6122837306a941ce28181a4a0e341a43ee506f8a061b9a836c59907c520be3c787e390d21e6a3a7c74f0fc51cee39d882f0aa941ae0f78238a0d321c443750678fb6419643d8784a0c722043c5c82b0f15418643d8878a0bf02fc138505d86e609b282dc87910f61f6a3a6c74d0f01416627b835d034914d628b8381036114ce29a84c50a65) (ReplayFast.packedGroup 6 0x494e2d992518b161772927c42108a149361ce8354a497142437a524990f6476a923c5770b81474e03591d2a48b1f543bc5243a2564542414c5ed105149060b48154a43b15e435d85c6a13300f490e48618b0a0f2a2a2c8610f3e151484c47418e8203ea91fc04b22fb163c1f04fab84fe45f2235cf791f5611ac0a0923ea3270fac8c985c8a47f3f3c0958aeca46712f47ec52318172038a906c17d15993eae7e790d908d601147e7819722fe163c1f18fab07c1479e117807501513f162da86c323b13eae2858fcf22fe06547d68467235a12c49198fd9097a3f227ccc17d15a53d2e0ec85bb044e00b415d81549e93150c1e447418ed61d02235c46b1ef122ce25784e308a511ae0cb8fcf08d643640ca887b115e3f247e38f4b1f5a3e6c1d98069007a049405684370296283491f48af8842114a235cf79009622bc2c783e107c60ee40cb84670b6611ac91845cb87c20f7c2cc84b08b93172c2a185c8915f065c8f3804b032a3f3c459924100d20ecc09588af1f5a3f447a58f9b0b4602b40a58039241a0faa459c1971f563d247cc8065024a02b47e2814b007222cc920c0a117bd22ce45788b3247f1d044018478a47b20ec2e0523b8b2a484291cc4ab20d9219e35c8866a46f16cc2ef522b832e12c28f3d22b246e16dc8f35237a456012c2c783e107c60ee40cb9230a46b149c0de52338b66163c36185daa463142c23391ad084219fc2d984b108ae148c2f685db0c62197c33585730c26076c1358337052548be21280bca45b38ec71e84eca45745fc7e75229886e0f22913d0ab243d48963ed83a6a3f3019c8fc52238b4a082a90fc57b0b89466e8a8919b234d487621b9124a3d71b4431b86cea23b487c7bc91231f793f2e88e91509f8b10ac21b84391f8a3f2c8f2c59507c146b626d84e308c9462e1cc8310a2fb03ec8be820aa2ff3f241fa8fd0a27f01a4891d1510b6209fc88ec7f70f4a082a87dc5bb044943667e483ef1f8d21ee268887aa1af147c33f50a98ee6003a84cc8510c4121ee26a846490e313dc297486ba102448a434c5bd0d4d219e2d2917e90c3169489f48598b4a435a429c06123c920e60ec90d8906f0ee490e483580ba47e2419c06123d520ae03091a290530ee48c544b780de12da410c1cf21f5132636a84c8903f1b6488e481d8a164262375c6d50dd5078e0e781e283c3073c0f041e7839e079a1e3c3b1078d0f361d883cc840f0744103420b83a2082a104c1d104111c1636b87048e171b5c38547078dae1c1a381c6d70e05206e36a90a88dcf1b5437346e98daa1ba2384c6d70e111f9636091ac8f1b1f943c647838fca1e0a3e9c82b0fa51f6641588288e871f643a147b58fb21ed23b6c7d90ed91d763ec875c8f7320843dc474590421d123fac8210fe91d9641087648fff21643ff47f990b21fe23e0c8670f811eee43887ba8f6f21c43db47d590f61f523e2c87b0f891ea642987a8883f218420f480390c2200a3d5c86b0f551e9e43587a68ec321ac3b0473990d21ce22aac8390aa9206641b8554902f20d42aa47fd90661552267c81f099d1fee40d84ce8fab205c26747d3903a133a3ddc819099d107e3fd841e8f731ff420f43358faa0cd23dbc7d306690ace3dd82b28f571edc15947a98f720aca121c7a904851e9e3d382428e871eac121400f8e86003a3a0c741001d1ce639c800e8e8b1d1400752218ad2184a8e3c069238d469e03791a6a2eb075c8ba515b8dba456a0f2c58303c9454603791508df71b6437d473f87721cfa888c6db222143fe1dc90fea1fb16dc87e40bb80f202ea0aac19d02a9190636e86408e1f1b6c38747138db61c4a38ac6db0e2908960ec822484470764111420383ae080a100c1d7040107f60eb81fc83ff075c0ff422183b208821efc3b907bd0f961dc83e48be71b7c2f946f98db21be237bc6d90ded1bd636c86f4858307741604497877a125a0fdc1d703f506f60cd81bc8dfb1b6437e506f86d641ba1f0c3b907c10f761dc83dc861b01ec18651018a464402075c6db01d542de1dc90b6a117143c845521f80d201bc7bb521d888e0f8290dc34906860c4290cc181005909d639a866b0e6509be137833b04e9485e05680faa42b17b430851cb8b2a472a83bc39920ed1e063c0833510561f523d2c7d90f49484e2128456a423108422b52018b72480289fc1d1050244fa89ec5b90bda15ca86bc6b922aa44f42e3430d83b20c3486b520fa32a1712906c73d0fe1482e3ba883aa4131084231520789424816412880790e2201a901c4270c21448e89184ed02a6125a1e5c3b1079508360e8820ca3a707442d291d2a4031c3435351ff82420212114c07b03b20c3411451ad8b2646b28fec5a307d547ee089802ca32307448c851f98b4a468a8fbc57b0b42171243cc5a323291d9e43c8766a2d71d748b585c4a3eb45ac3ae51018c5e44028f9c5770b891d6e040825f0eb60aac41087b2a3e31e942aa87d9107147be0938080a3db142c25851058a2a44128f5c2d10d6e4792423c86b108d47a621084eca3cf163c235c22f0bbd119e23384dd08d5479617c911f22a9478e434876690a3218442851e184be160421d91cea3bf18843d287d910ad1f4643d87d1066947762ea8572a34707448d151db8a3e15028ecc6370d4d475e2c5808a896f0bdc8d344b38966134c25b519d80de)) (q (ReplayFast.packedGroup 6 0x9644a480c927663be41dc8ea50b12096401e8ec1121608bc6d283f3275d4ece44b8ec107723a941f88821128a242c3cb80a5062e36940318084a75b4eb49d553b1a4da20829d7c06325a14eb612d895aa75715741dc93ab04be256a9d5cdc31b8e36ec2c081ff045608b46c18dcf006e0ffc03185a3230a17129d4c19d033e24cc498802ca74f096c6dd53a5833e06748768dc3005e01246c183ff0b8a210418b93a3810e018c6e3481f8a1a0dd440f53a1819e069a9cfc20f04754e760b781988fbf1f1c3ef539b83b6076414953998a2a1b5c27b87baa6ef0b849bb539784960a629cac3b9077611429c9c6650cee15ca9c8c51525e2440c297538f89ee4dfa978c38925e14e3627b937f271742ec297538989ee4dfc9c3d0bb0a614e160d99383a1a614ba9c0d06120ca0e3c98881b30c3603b4236537f86ce031c0d3537d8a2a145c5b6537b884211629bcc215062946068c082e2a63b0cec19b821126394dde2cd8202a6eb08441195373842a08ca14dc62f052f0a6c1a18296a6e3083c18a536f841e4db690d8294a6d716fc35e53698d1241ea9b3d06926014d9627a881aa6c70dc486041b58a3a0e3c34a81b4844301e41105311871e14743844429885202f297ec157262146662b19198a2cb1b5c34582b122ca1c1a35fc6bf25fa1c1a0dac17d0e16418c0da50dd81da43729b0c69f0e254d7e19d83370672083c14a870d06214bc628a92f0899313fc26450a58ca242929aec21100594d6e39293598cda1be29abc5f50df94d56214810301794d4e10d9170a637146498d53518c8641ba9a7c3830e0d4d3643b9300a6970d9432886e6a69307a415b82e2900b123c34484a5100a1c1a991c50906ee148438d839d21821c4c38a860526454cf606c933ca68b0914086862f26894d1e122934587420a629a1c80106294d0615a933f83d20b8a99ec0d300594cee082818ea67307a41195337856a0b9a99ac66b26594cce2ca83e2a6631474979532f8962138c22b532d86ee1c9428486f8a65705bc2585329840a0c0a852c365214a1b9a993c7c70f114c962cc83e0a64716e48845321a0c21c2298fc49302a94c76082829290171e0c405531b8d121c1a98cc36b0a0617d4374531783d24c4c98ac6ed04d94c4e0f482e4a623190c173530f80f200b2986c0dd04e14c2e1c7870720c606ca984c5b90d4d4c1e05f85f504e1429685282d6a60b0d24136530389f6192437353018c9241ba97fd0970dcd4bf63a5887ea5f71f4c44052f987824062975c0cf25d54bde1c98298a5eb1a5438352f387124bc6345870685930b243e852eb87824bb4975843ea5df4bac21e52ed86c213e4067816103514bae3ff877ea5d3206c609481390262202973c26b04921842972c05523c94b8e0ba868706254b861078292a5bf16440fe52dd8b1249ea96dc591009207fa877d28f059e43ba96cc58d259947be02e91eea5af49e43c88088a5ab1d4c3f184b6a5a716c410552d1a4f604b48a14f4b80f23d2a967c035025a450c95952cd8b661b1c2ee52cb8a421c4a430c49f10c1200603c8800a5931d4c3f18834a58f0b340f052a38b3a4a8a962c58705a602043c881e6a58708b410052c18c760b0295fc04d02e54af61129077044d4aee18b8080a573014c2cd82e104014ade02883dea56b049c89d52b38afa49ea958c59d00ae0f92957c7dd074d4ab62d183f9006a4aae2be92a0a553064418952a78afa1684936927aa3ff00c402e91fea54b04b404452a380ae0f8a950d16b010942ae85583c888b7116c0f3529f90820c5c044529d8b42483a8c7c063231d4a6e3f7878e906f163c2028836a473015491c483780a220da913c22d244d46462d59190a53304dc8b95297810a11e44018756a51f0b3c94752958b1a1b1c2ed529388564a462c483c8a51f161c0f3528d87e60faa914c589245104be2d48031025e44ea945c16f05cd108e21185f2a5130ad418950efa1de0c9222dc45b02c54a1e3fa83eaa50b01ec91352838062048402e9139238d4a061fa85c4a4ff1d7c068527d80ce49da93dc03b04b2449a93cc041059a079a106c06b05ee083293bc0ad02463eaa8cbc3f100da465a93ac59b040149ce02183f103ce43948bb5271856a0e64189526f86e6423a936c799107a1712935c06f0b624642934d0ef0651499e15d8312a46716cc2ed52278b6e16441138225040241dc0ff511d8b3a080287dc59d03fd07ee02481fa88b71dcc3ca445588aa135422d4fad8b6201bc1408fca9f3722bc21084d108c53d2e14885bb21a9200614890fa8ed748cc7d64769a44e4262235c14b02fd027604e8f78878b19742b940ab904614ba04ecfcf025606540cb846b013a028c88e876b045e01d42db822504ee10241f68fcf1f920ecc0348fc708ce21ec8d684af1196231457d8f4b015603ec3b491e3100211e41e28f9b1f5a052c39e526588561842931c52f0f7620923b5cfcf02561daa8eac069238e0a148ea476b9fa211ac20684671f9244742dd806908d60fb42d183eb0fe61dac02583b900ea029c0cb8195044a09dc07d80ab235a3d2a930c2b505c5497e2de8224a4bb0af48ad525b849a15ca07fc4db09c611a207ec0ff000e03f292cc83d0b81495e27084eb08c9465e2d1857b232d495629281bc8fd31604056803d04be03443f483c8a23b11ac1f6911d1f91) (q (ReplayFast.packedGroup 6 0x377415580ad0fd21d543b080d1087638dc342875b0c4e43523f4c02f23dd1d6e359812d04be00bc17791df0eaa1d643b087cd01a210ec71b80551bfa0c941688e5b0d8e3942300c601045a38ca300c097025a06740cf88011c6643b487e83ed1bc239fc23dc43b0fd10aae19e834f04e213ac26c845702923f3c21c8aa4812f025c052802f055611ec156825b0b06449c3c7884d0c02369c0258ea88c0309dc2f386210b5236540258e9488f70cf41a7827104ee13ac26c83bf08b211ec3ad85e70c02360c8f08845109a47246ca460189b213ac1df8459009239243008dba8eb7369c0248e4c88f71604017825b224e1e3c3c9884d109211ec6ea8da70c0310ec04d8b9c88f7179c31091e117250ab6156805700963622156cd91009238da155c09704ee0294017847b1c920ab42c191270f1e1e4c42687b1055609dc0968dd50bce2e4c310447b812e09dc052819d033e43b423d812d1baa212c2f38dc70b52018c31083eb0fea215223dc19f033a43b413b802f08f618043ad884b9b860fcc6e346018c02021223dc19f033a43b423d46018eae1ec4155825f1b9511ee0318dc71d86097c15587af108e478474a42ad805e13ac27084d909ce39246dd812d05561ecc18b9122812f212c04b8f051b963624096833d069e09c40528e010bce392427584d9033e066c8ef87550eae211c3d8880318060ab41558ddd06fe047409f84571f9e10e423d8b2d0c0213d49d2c5172709477e096802f09d6138426c84e722470204031922c9e0b160c6e58097067a0d3c13880a5109638042f38e49033e066c0f2879310921ec42ff8c0308723c146cd8ec11b093c166e5884b025a392427584e108c60cf41a78271155204fc77cc4eb09c211b2760c13f02392e4e2d48dc6812f0cf41a78271014a212c7008e49012e36ec2c1804b0bce00bc8938793109217fc6f88ea51b660a1404d8b929d4b067c0cd93b4812f136427580a50096116419e834f04e2212c70085e71c92067c0cd80970b0607943c988490f6247842ff8df118064ed46f24c03850a048c15540978096067c0cd8e370876300c5ce8285012e04746ee4e73812a2a92700ce4909d613646ea8e4d1c0239cc6d3804b08b23a947544e739c023754017812d151207943c987970ec639ca752c43b173939ce18b8dd5025a39cc09f91ef1be539ce7528dd49c03160c6ea802f03ca1e5c18b87eb1c02012c6d3812d1ce53a9676d8439000d39ce04080631d85001e0688007010138066ea802f1d5210ec1e48e010136369a700c3f31d85212e052833d069e09c4275819d09b2139c0cf90ed00a611644258ea91baa384421d825f173a07bc6078dd182c212bc6204d878b6e0892425c4d909d6067c0ce90ed08b20294024833d069e09c42f3884b1b0e370c6c185811ba236fc11285b71b8e373c1f980632539361e12f8ba09097014c024802f03de39cc425819f033a43b474e484b84be10ec2c091e11806303c42582810fd60f241e681611c02361c11683ff1c1d39ce2f38049033e06748768dc31b0616046e88dbf045a373c2d093a49ba30a042d580611b4b477c10540a5867a0d3c138819d068a067c05293a703ae077c8769287005a448c6d2825f275637546df82950502263a6d2c4d909d611641a783451ba23c147528ec11b4a0a547398281019e25fa6d2c5a9007a08ac1168da51df204b41f991f580c602148fa921ea2470cf41a7827122454e9e19e834f04e23924891c19d033e4eda724ce49274e3742724c25904be39226facdf5050a09fc73b4df589d6138426c84e71bbe0a046fa47ef833e066c240811c814b0cf41a7827109d606741a284d9033e4eb405287ef05264ee4876928708b24ea46df8db31b86371c033912307e20fcc6e782311b054ea612f93bd27514ee61a2833d069e09c49d687ef05260294275819d09b2067c9dd825f27724ea401683b908b24ef64a3843b1cbe09fc6f253bb9b7e36cc6dd827f04b64ea29dcc33d069e09c4052825f12ad4ede4ad93b8a50f06740cf92868fdf029419e834f04e24eb427584d908c2115c230819d033e4edc12f89471be210e41dc90ed1cce3ad40168fcf0b6201bc2af81e507c21e3c1f687eea76f11840ce819f276e36ec12d89471be20ee49dcc95700594ede230819d033e075c876802d1be228aa943c1ff03ae15740164ed787020e9a4a3c19d033e251c4a4802c9be337c421c84351b8537c66e4843b1d31029619e834f04e24eb40ce819f1ce64a1c0168ed71d4a3b042d88dd103ae392412c89090076157c6f8894707c203241f68895227602946d24df19ba2075c724825909d6136422b848108c222540918df09daf0cf41a782711ce6075c7248dd104b213ac26c83bf25ba11643c789470fc610dc76b8ec10b6201bc9db5287867a0d3c13893ad1ce6374427584d9077211647528ec1007a16c403792871c9209642c48949224e10dc3c78ed70fc64ede8d184611be14a1e7398ec10b620ee4752803d0aba07fc9438ef90462369409683f322754a1e7398ec100de16c41dc8ea507e215ec9d7928700de16c40cf819b0f4621048fc820b250237c413b8ed7276b04f408e53af8b7e08ea9d6c4eb033a13640cf81d9005a0ee42ae8459275a37447528ec1007a4ebc72481ff045608b46d28ef9025a0ffc9d9c5a322754ebe1dc8ea5007a) (ReplayFast.packedGroup 6 0x18542b08d89044a37d45d84d8983fa0d1427080970c2e1bb438a8fc5069e07f41a28299012e185c0cf819d0b1618542b5856d005a1584156834b03362a941888233031e014c0cc4aa5868a0d2c3ad90d5255201622d7c0970c2e1bb40cf819d0b1618542b5856d005a15841568d9d03fa0d3c19e83450696176c36183ad0b5e1d6c02c868505324aa486a4685909604fc8468d168b5f36740fe834f068a067c0cd82951d8247345528f0b1cee37cc2d78684954b473473e85ab1bf21a1634280ad1b951a1602e8faa855b162c26c84e7088a101497283dd0c2a185c2b082ad0d09122619e834b25be1224943475b867a0d2c2db822d0bba4b7c943866d0913014c17341fd812e17b4244916b154a162c0458613085646fc0fe91ef1b0636246c8825925ba00ec3ad51ef812e45ac42591eea41f00d40188dbaa3df025c2c5808b08fa025c2f6858b0116184c8df81d90b660cf426c834b09ce176c8f786f90d8a19042b984610902473445a51ef8c26197450b857283fb16cc11681fca37f16cc19e84e1068a13643f4847d0bb61c6437c86c30e252a9604b848922d611ec6e78da11d4200c40968aa51c8a162486291bf25a143161f98ebc954b368455290c5237f018c75e50c58b2e022c215916b1d4202143aa90bf0792150c89d8ebc9ba3014c9bb41fd83ae0cf41a5928703fa0064029939305cd122623d8edf1b3a0cf41a7826b154a12246e58eb71dde00c409685ad22751fa61a783450c62118414944898b66367404b833d069e09ac2cb819f033a075c24485dd0bb607ac0168461090a473446544898b66025c2f6833d069e09ac2cb8aa5033e067487681d709d60d1426c84e703361b1436183ad095a1be43088dd1005a1fa484185df218a12240e647e9833a08040b985d9142228643f489a49ba316cc0f58dd0954b067c0ce90ed110f3674425ce9d07e63ada23dc47b1b3a0fe475b483587fe3a7223dc8351b3a2a9423d819f033a43b4952831710823b9c8fb8e9c906b36744258aa508f604b4018819f033a43b404b859703ae17b48df8e95076215ec2308de7015a01748ff87550ea642fc3f191e307960f2441a80fb093210ac73182770c2a16ec11281eb03d200b40b98e0902b60584443873ca37f3674552847b025a47ba23dc19f033a43b46e191bf08f637528dfc19f033a43b46e185a123ee20ec6e3912b237d11ee01b8dc708f64eca8b5c59522d511ee23d91cc954b3674552812d254e477c71f4aa59b7615f46e385a300c6483a425cdcb1b3a2a946ce884b1c7d4aee1488e2ea54f16fc27584e109b2139c91692cf254e018402e8ec31cc6379c11e8800a55b3a548ef8e36954b00c4950819d033e43b455291f5a7663a52552c031154a3ad42d191f4954b2a9484c52a1826604b46e451ef80624eca8f0cdbb1b8e477e03192aca39b049c0968db2a39313ac2708462a2df02b409191d4a2d7111404547e589321f92891c5ed22951f967648ecd0fca3b1a782c5951cb53abe0fa826a9ce706740cf856f22dd396e22283e09c93051c83f4e1389060732700c19d033e47326e8c47d0bbd361627584e10b66118a552c7ed0eba4a92156c66b0961025e04b8ee285570bbc19286b30bb9073e02f8080814b0cf41a58d84812f029419e834f04e2025c1558dd109ce13640258047095e13ac22c80491b96097c0e7843b1882382c19e834b1549073e27384d90096011c257825f005e0ab470281cf1d3237c40988e72839f160c0e7825f1d2a49ec1d9878f028e11846f280ad024601a4553815b0e7137461558d9c8eb71e4c3b1875b1b2b02b409180d09b0b3104552c16105c6303a3adc4611b090aae1558dca88f704cc2308dc88557025c052802f025a0aac3ad8aa508f636542308dee9b2b018c2bb83f90b464a8223dc063025a00bc6ca847b1d42015c72281e51b4f4aec3cb447b825a0fcc23d4d958aee0fe42d1916b23fd2a960178ebd154a1d5423091ef1bcd2a962bb84eb033a138426c84e7033e42fc3cc81e5245a43b474a843b07fe0f22422c3170f651d6e422875b108a13ac26c84570556029419e834f04e23ad412f807f172630ec55284109727100475e4aa580ae38ec75e884ba5661e5c18b92a4908b13ac26c84570556097c052833d069e09c46228063025a10e46f88ed500ae4ab47e7475b88723ad2155c2ab014a160c93d8797062e04b40178eb70eaf018c04046019d6e0fdc76842ab825a097c052802f067a0d3c13884eb033a1364273819f055618043ab90ed00a616440f784590eb6211421d8e7f1cbe018404087530fc6455475786370d8612bc3404845981e13642738dd11c151d6e26c84eb08b20cf427386fd096a1d6c6078c4918821fa632881611c251d6e21d8e7f1d5638141688c128eaf01fc119460184be0cf41a7827117410aae12f8097014a0cf41a7827109d6067426c834b033e1804155875721da014c2c892df08b20b9c5ce92cd08763ac23abc5b3044a09dc1138801025a097c19e834b1bba477c72d80ad0eae4b643ad87b105ca2e8c153832117290aae04b85b3025a097c03f80a5005e006426c84e7045a212c6ee82ab108a02b43f487550ec20344215843b1c6e01542c784050d0a43fc8a5865f0961212e09691df0eae11844018fcf1c7610e41fb8478908b180404b85b3025a097c03f80a5005e)))) (q (q (ReplayFast.packedGroup 6 0x2a8a04cc09f01322a4c0678a88953b06740cf8a9c95d706740cf804b153b00b4098813b118d29ee04b833d069e1f941358083033a067c2c58d8523ae44a40258409005a177c4a3c0a1118d242e2b5833d069e1f9413580970aba13ac26c83b914f51fbe12c8e368fcb13ac2708465014a067c0ce90ed09d6136422981d70106012401687e50fde370c6df83ef027616c4037819f0336047413b8fca8fdf067c0ce81d7009200b4098813b11951f960418dc71d2a04c421b88bb0276398c1a783450526379c13f897e814b3ad47338dc90106025c275834f067a13840cf819b00de16c4052811f024637a408e84630c5a09dc2f687e504d63f3c105879d0f461e643fa92b325ba49ec8a88ed51d3215d42c383ed0bb6012c99986130cd63b723f2c5b100de06740cf90ed00923a6410587a30fea45441f683f1015208c476a40a5814a152e04184eb09c204ec232447b833a067c484890b005907f61358614814b399c041819d033e066c052811d04ee07f40eb8049119600b20fec5b100de3724041834f033a0cf40cf826b1f9e096444a8897041600b43ce804b0f324b7474c40a59cce3724041834f033a0cf41a2819f052637a413f889b113200b4024826b1f9e096454e408383fa02946cd8eb500c61fbc9508dc908f6020c27584e108c611943f2919f1cce152c5758fce8fcb07f405286011b35029604b847b03fa020c275834f033a0cf4270819f014a10ac3f292a10fde118c23291d704d643b4425854b128e10dc74a8a0da33e397a4a3cdc7233e36fa3f7c19d033e483c876875a8fcb0294215847b03fa020c04b84eb069e067419e84e1033e360c21b8d9121da09ac665454b845a2002052c0a51b3904be11985de814b07f430081fd254202946e38063033a067c0978dbb21da1d6c6e182ad810a1d5485f91b9079104be0318035252d029623d81fd0106025c275834f067a136401887e503be0ab413580a508a63a548eb812f1d5102960fe854b0fca0cf41a781df04d64a845068947187601541e980a50fde3822506c3b9067a0d3c0ef826b03fa4a8404b847b0106162c0ce819f141a00b40ec856d0c261fbc0188e631d9a018437692d10b0e3b1a506c33d069e077c135803103fa4a8402a83d107b230f43f78e0902c202243c881e08fdf00c40318aea8fcb07f423d8083012e13ac1a7833d09c2136427387e504d648b403180312542162c09780851c9a1d4c2f691d722561fba3f2c03103fa4a8404b847b010613ac0ce84d9033e43b42298a0d1d2a2bbc1168e631d0601841e3c0850eaa1d4c85f87e307920f1c8aa85850fc92bbe0cf819d21da2bba506c1fd00624a84031913903fa4a8423d808300c6067c0ce90ed00622f6c506915107d63d2472f4a0d833e06748768a0c97b7018c8da4a0d881e43f22a5ca0d0ea644ac3aa8259049e00c40fe809708f6020c2c58bdb0a9604bc6c48e4d0bda475c3f7c61322521fbc8a88e2e8fdf0ee42d9819d067a13641a584e7033e07648a5802d07a21fbc2ed4d89849e13ac0ce84e109b2067c87684531997475c231454ba17e0964127819d033e38ec8768e9507620f242a585851d8e374470480c319952f6e0fe847b010613ac0ce84d9033e018c0308e631c7643b4116845315df103c5ed4a0d83fa4a84044408389d6067426c819f1b9e368476a8ebd00624a841fb83b300c62bbc04182591c8a075c876845308223a845068a0f018600b40298e0f236e332e85f873d02b60f1a041cdcf1b423b5475e92a115de018c1fb803109d6067426c819f1b1239140eb90ed08a610447508c3b141e00b402981f51c1e332c0b0808322820f1a6c4c06307ee00c45754aef80c60fdc018819d033e10dc75090ed1c8a2bae8dc92d0855b0ff415692dc959b15041d681cc954b14749854a7b88a61852422c085228e46423f7c65d0c821b1437c42ada16a48a20fec47b1dbe367415681fd1df112266df8e771cc645bc6ef42ad833e067419e834f055a09ac876884b09111d6e01880371b8512260cf833d069e0ab4135824f03fa0d140cd813f023a09dc14a90fd090607341d28dcb025a4a9442282a6855b025c0fe82ad1b3a12240968dc31baa00dc6e3806307e616a41f587f70eba4e8a244c1fd012e0ab46ce848908fa162c1a783450eb60a5414c85b70bbe176c10787ef027e212c8468ada8fdf03b419e834503360eb43958721027e212c5668a7b15d62bbc28b869526151d6e0fe84890fde3be2342cabb15c216be14f8aa88913025c30b84d9067a16bc37c819f033a162c30a856b0ada00b40178561055a36740fe846f0bea0d3c1a284e7154a1d6c029848903de0a5425a8d890bb61c9c3428df5192230146378c9525d6326a6c4c3ed1cfa47340448755217e37dc6e18d891bad37de6fb8d891d523a549418de49bef3b1c78492831bed36264308e0a954b025c2d7819f033a162c30a856b0ada00b401782ad1b3a2a941f68e3f1b12384a552c33d0b5e025c156819f033a162c30a856b0ada00b430b84d90df215846ce81fd069e0d142ef85db04661b14393868505322a92709ce3301121d543cc928f1d564b746eb4d89825a372a2d7c0970c2e0cf41a2819b0dda16bc6c4813f075a384a760c5a9227538ce6e08e831cfe38cc031858925a139f60cf819b090a04726c4c34f03fa0d1414c80970b16) (q (ReplayFast.packedGroup 6 0xfac3ad80310fe616546e480f9100616e4414910924ca11e254ec09f04322464771804700ee01e47318e1b230e3b242dc88291d9924660238105010601fc20a8aec8433246476a83f91d6903e66dc84bd1bb1027e023805b0042020c771809f0b2e086475e8de71b8e02b40188a9d23fe1d543a987610fc6478c8fc8e6300f6386c07c80fb04ee0a1476185ed0b76452c6c282150bda13ac270919908ca36d4308848108fa48326dac5ed003e008419e84d91b67366c41491089b3713841a2834b09ce190437687129b0b3b8c2cb8047004217b48a585bb003e0044041834b09ce08040ff8223049e03448cc842b0d4618449c98640953b100475a83ed07fe361474a4219808e016c04182190b460fe489b482b8af60f2210cc04700b6020c6e78def0062366c04287530fc60864711807b1cde16c441542199dc637bc6e780471b3645bc77d85ed0106016c01880850ea6478c056809f0b2e007c010807f067a13640ba84bd00fa3c042dd914b043209dc41491090bda13ac27086310c22119423e86a30902483407c48298bda455a10ccd9b00b600c4042875323c6485a04fc04700b6020c9078da1010a1d543cc809f1d7a2a744108e3a813f027c041920f1b424ecc023807f046e086403d808300b6483c7718da1010a1d543cc801f1c8a373c6f78e2325ba4b448b784bd1d42161c77d8f0110523bfa6d0ceb71b370fe476f4d919bba471c726409fa4ae45340418a97013e2e84067848117cd362686486e89b0b111485b4d839cce09fc6f44ccb88fa119261ec34f068a01e414c82229877013c2cb826903fd2f6e0a0808d008d2e760088045008d2e4e226915c95df04d40234aeb89d61384038846488b7161c169845a95d30144223915c94f70d3c19e819f01c6039c027826c8f5b1eb494849a584da2692507c5890086450c89349a589d613640cf80e701c201442284945826e45724a1c51d036524661fb8b928fdf140c1b586e88fcb05f434a8e2a8f37419c1d3476983360732052c3a50399027e8f08dce81330a0463d4097a152058a041cdcb010604b46ce4083808e01c46e581231bd5011e04c8083013e025c23d80a7008d027e04b8083013211ec023833d069e029413581eb1c0207b40eb8e73013e181c2b98231045607a41a2834b09ce066c0ca81972196152c1878a1111de26944e3816102fa37ea052c0970106026423d8047033a067c05281d7009208ac118802d0ed20d141a5819b032a152c187894511de271c063817d1b711da623d819d033e051c2a5907e814b025c041809908f6011c0ce819f0f361da40528147112a225c57547699b9600f404180990f36027c3f28e3f08564b7412c87930ec636543b447e5828e2a8c12c8e3e8f37372c04b8083013211ec023819d033e048c3cd87e504b2250c4a28aea8fcb0d3c0ce8345033e37747528461052a076404d8a1700591e6e6e581230ed3020c04c809708f6011c6f5834f068a3a942308295045e152a04fc099012e020c04f847b0136011a2a5ce9d1dbe0fc475b409f833a067c04f855d0abe00b204fc0970106026423d8047069e067419e819f0a9600b42b5809f046207f204fc19f033a152c016856b012e18546e5819f033a152c01680970106026423d804709d60d3c19e84e1068a093c135822b0f361da474a8e5f0b4601bc04f847b1cbe118493b8de48f3739bc75e85b100de1e6c23092771bdd1e6e275834f09c20d1404f4769869e0d143b482951d4a37d44bd83f11cc6379c76191f90f36300a3b4c4610ed20fc47318de70b4a49f23b4c19d033e283c0648e488a97025c1a7833d03ae15b40fe447b8b2a012c2038e5a808f0264041834f067a0d1402381d703b209ac484847b04b2152c75284610529152e0ec8dbf068a4e6c6d9827f121911ee0eb8dbb019e031c48d8481111d011e19e834f010611ec024826b0a96011c70584e709b2011c25780490ed209646e54769867a0d2c5cf816105c62e522a5c0491c7d11ee0ce819f124600b204fc2951d4a11b204cc083013e47243b480991daa08bc3f740998106027c0ec8a7b0ed23a646e491c9033a067c3f288011bd2048c04c8049005a3ad41f888910146246204cc7691b92027c8e487e5100237a4091808303b229ec74c80970bda13ac26c8453069e0cf4273826b0a9611ec5ce804701322e6c1e08615173e164c25a47e58106027c0ec8a7b012e47242f684eb09b2114c1a7819d067a067c115826b013600b42ae86148ed3020c04f81d914f61f94574822f04561da2575c09b00591da63b48ea11c8a3af421b803d04b2162489383ef216a0f223b4c4eb09c213642738aeb15de42643b487ed0b461d1c959922c95df3a5471b85a3256615f49364aeb87ea0fec74a4ae9813e1fbc8e447e5813e47243f287ef9002495a3f2c083013e076453d8dc3045e08ac6e78dc11b76026c021857b07f606746e385a3250220f485f87990796079c8908499058605cc6da454b9b9209647e740a58fde370a04fc09f067a0d3c3f2826b014a152c6e38a9d02622aa254ec4eb09c213642738dc704b248b2549cdef04fe39ba544ce2f04fe377253dc19d033e0ee4025802c92171c6437c409f89d61384232890b067a0d3c3f2826b014a020c27584d91b9604c48e48a7b15d6114c04f83f507de3a8204fc131153a026409d8ae9019e) (ReplayFast.packedGroup 6 0xab60318fcf1c6e04cc15647f38006088c77187f309d613840a287468fe7067c071860f01c11fc601091528fdb16cc2f6856f0ae239cc24487e903ce12145c944898bda0cf426c8d9b0e1a4422111c0471dc6000400187f104460aac03c8083233e39aa155c047003e162c2d980210bda15cc275834f09c20d1415582930c62119423e8db50c210aae023801f0b1616cc01085ed0ae60d2c27382ab24a6122432086610cba4b0c8a686128913007c2c585b3004217b42b9833d09b21a6436281e7221211f430842ab89d61384116914d1996475a111c063010602143ac87cd0ea644ac3f180031dc600042c5834f068a1fb414c84890b6e44ec2a185a91baa4b446c8822d2586088c16182ab1d191fc602380011dc61fa48e48ee30002011c3f48063010602143a987e30006027c3f6848900c602143a9912b21fa36443aa87991b964b7474e4489891237d496947ed8106011c03c919f227616a473b47e9803e00842c5834f068a17b42d985730bbe176c3f4863103ce118410882928fd313841a2834b09ce1a6438992950c81079e27584e103ce18c23a3c13708c910161e490b5224d079e08c8464813f1014782407f88561fca001c011008e013c0268051005e000c03f87470fd2018c3f881e70fda021c04f8753225636423f6cea90fda37920f3c011008e01340178e1103ce3b023f8ce8d1bc21fb62d492b4813f027c8c187968fd33a547048e3b1bce3a0c2c4812725ad1d1e771800300fe0044023804f005e13ac270813708c61134073824f1d6e018c04387550ea61e6489583eb0a8616a48938e4c80ff004402380511095000e008804700a2212c771800100fe16dc27084eb0022011c3f682910b161194226808b01b21d1c127804f009a014401788030eaa1e640018e051c6e4b1c73f40039dc6000403f85b709c213ac00880470fda0a4400c858b08ca113404580d90e8e093c30d804f009a01440178003024e37aa001c003141e38ea001cee3010a44ec3aa85430b5a42fc3cc91271c6e000c6fe407f80fe0044023804f00a200bc7718001069e0d1472f8e2f1cc6018c1f987f10b661fa43f68e67052604340998085141e1d5412790bf2526039a3f8c011008e014472f8e6307e600bc73b87f10b524ad46ef407f8022011c02880011dc60814030884b00fe1fa43f88df510061d4c3f19191041616c47614803805e021a3f4c011008e17b42d987e90c5e1fb203fc011008e01444258205009e3b8c000858b00fe200c20785b3025d20ae2d88fca9007081401780110fe2200c6f38fad1be5200e0308127010a1d4c3f1912b2322454476147f1869e0d1414a8047033e066c8e4813902391fb600b80190b160cf426c85ed0ae618c46d987918c22037c309409f8b1249e2000cee3013e00041f691cb106a000404f8ee307da472c8628ea08433075c027802c8003000476f41e7824e376a001c8611c9a395c72885ed0c6e164c8a54001813e01fc771800303ce00040178037006a00cc2a285a3043211bc0998791089e4ab4702826926ee3aac73f919524391e460cf80e904d21fc471b42199dc6067c07c80e904d238fa0f3cee3033e079c4018791023e038c5c980e11056093c13487ed04323f3a3c8c80303ce4ecc3c8482b885620ac07c47919dc6067c75a844d172604e40748de7049e09a402e8e3b010a1e44410480383ce04cc4018755010a016c031882980ba1d1c09b8de6900704cc77184eb09c21364273819f217e1e6440191f5224a10ac074824f04d220849d9922c900711bc03f8ee30fe310548e541e79dc617b40088051009e200c0f3842b01b61fc485f882b1d2a03e471b813323bd200e027801109d6138426c84e7049e03643f88799104248b49d98127026637742308fce8fe31d1c3aa87f1010a049c09991fd1bce118475a4747833e066c031806100ba398c6f382910239079e027804d00a2039c08f81e70eaa02220f3cee30f321d1c7028e370afa079c30a82d30b263aaa3a3d0bf1dc64ecc70488611d8e164c30a42198e8e2082001c09f0006047c77181330432018c2d188031db611345c980e7005e013c1278e4d25362082401c5a31dc6200c07c915d01ce00bc028804f049e38dc2be93b09007168c031919523ed08667718ec31d6a11345c98ae901ce00bc0278e95049e38ec8fb90e51041000e04f821903b2000c9d98ec30b42200c94f91f690073b8c0ce819f1d2a0ee4028802d0a8a016c95547f3849e03a207cc44d089e3a62001c1d91dc606740cf8001005e000c01b80350066200c2a291d50fe601e401683b9255a3814134937701f23aaa2a2c4eb09c21364273819f245a151474a4803833e3aa42a28e4c8fe7067c6f28ddd0a8b113c23cc26901d1086610c85a5013e11e47618545005e44ea2a2c47900c23b8c0cf91c9089a2e4c074813904d237cc72680352592021223cc5a500c20a042a291908433027c03f8ee31cc6477c717823b187503e62bc929c813f011c04f80791cd6011c04f807901f2368410c807700b6020c2d28479006236e48a48dc088f3011c02d8083010a1d4c3f1922305023b9a10cc04700b6020c6e78e6f1df600c442240f9813e1184023809f00f2020c10c80f91d7a373c7378031233d03e610c80832382027c10c89191dc617b4023807700b6007c0108083067a136454e85a32276))) (q (ReplayFast.packedGroup 6 0x1b5c8824de780c2021a6f2c58924e537862d192809bbf08b49424a9388422a4a6eec51320f516862d092468b5f0a8c2d74ddb80c64a326ecc09126e5375e1b993129bab019c8d142b383aa0aca3d4c1d50f511eae0ea87aa8487074c121474383a61d0a3d3c1d30f4d107e1da841e8f730ed43dc4dd186ce36ea6c8c51d1b2130f61c48c3c973b147c5ce49458a3e25123f6c3750fd91c3e1b5870e8c03148c30045c58a0e17126e7c06f25a5373627d934a90c301044304aeb8b520a142f3862085bb149457542198b2e0862049c2dd0125372e02b90fa9b9308c496d4dc7881248fa6e1c05722e937061cb9111227a1c4a6dfc3a10c56084c8514dbb8a024e826dcc501074e42149d04db5a16e472c1354db38a7e122a6d0c51d10da419483081b31b370a149884d91871e1c1a6c2c36b0a061dec83481a525fa41ba6c1c37502de19e41734ccb841e45c261ec51925e92f6e290839d0e252e76210847f08d12e4e27e937e95df1474832906103620bec38342ad8a020ab2575c39f023606f2566c5150a5d2a7633984b0952748ec2294a8b856e1eb2544c737218d283e2898870941b37346e584ec928b141c23f85409233443c0d848918a4e0e8c38b81872686088a04bc0ad0072025a422c52f106b440c383482b87324b82414c52707461c4a401c67326551fce0c3839b061d1fb633686f68fd30d2419c81e904d91eb614a8299016e4c3a3adc373260a0b923a9c37303d24c14989474786be4c0a387c503034d1806314869d0e1d1716210847f08ad15160d384e18f0621dc374448989ee14c2202c60f0df50f1e311857285ff1d440d942ad8192069a155c69d2379088e1d192348433013c134820283cf164c891414f826e462207cc04d23624afa049c14f258102160ce819f0431000e33586f8800300040018d9c80ff3adc74e83ef1da1000e5ed8b9d1dc606740cf800307da024c023807f22ba03841e3842b089e093c07c81d9005a0aac202822f010a224207ccb9d033e024c02380e1049e3b8c8ae844f08560f1c00183ed033603e4357827703ce04cc11140f98126011c5ce8ee3078e000c1f6915d089e067c070824f085601fc1a7819d068a0a4c04280f91512226444d802c81f3000c1f68ee3173a024c023915d089e0ab2042c0f902660212049c09300070bfc0238083068a01d41a78071052612240018ee3152613840488a9089c3152c23d8d8307ea3ada244c0911515000e17f80471dc61fa400142ff973a3b8c03f83c723960bfc700807500e20274156854b0b663be2156c19f01c2093c8ae842b02660ab217fcee3173a472c03f82ff09120aae8ae8ee3033e0384127842b078e152c1558e451d4204ce2c4813289132e74771807f15d50bfe5ce8ee300fe0bfc3f491c885ff3b8c5ce807f22ba067c070860d0bb6479c0ce83450696066c17f802d09121b14188818f0a8a1c842704545833606741a2834b0622063c24481cd0e3e13860cd88ff13b61f945334489867a13841a284d903362b3217fc33d09c20d1426c819b159a3b8c0cf80e122ba18342ed819d068a0d2c0cd86c50622063c4ec8e1f1cd60bdc17f8e9088f30374308440589d61384577880308c50f1e0cf826901c10ab674a8e5f227e3792155c19f01c610ac070824f09d6067427084d909ce066c155802d055a15ec099922d1f9e168c940883b1196021435792432576118a156c4eb09c2066c74a8e370b4615f42e288cb107603e492186af1cbe0a4423142ab8336076492b86af04ee079c2be813304473a5409c8e5e83cf13ac27084d909ce48b4717813980de20aa099c043080903e674c812b1bc902167e7812b1bb901fe0a18b9280b7010c2c49126800713ac270807108d90006771800300b60004425809f0c01016e7718001000604cc111809f01f23a5403f80470106016c04287530fc604e403c8e6323221184761413989c203e426c84eb09ce3b8c00080030266027c74a807f1b8e088c041804700b602143aa879925ba48b43ac87cd0ea61f8c2c582ab1d86464473185b7045a4b0c61e85dd05860bbc35983251d0501fe771819f089a2e4c09c80e9023e379c134805d00fe38ea099c4eb09c2118c07c8ee30002079c1e382ad1c7616dc0ec80030b1617b40998e950772113c2b987ed0c2104ce75a813300fe016c41443c781f23ad409981e700063b8c0cf8e6300c211e40ef82690a8a03a401b8e8308560f1a23cc0f91cc6018475a813303ce000c7718e3b00fe3a54227894524ad01fe01a80850eaa42fc0cf8a0f00fe4a420f3c0f9008e020c75a847900b6007c0108ee30002162c6e38031010a1d4c3f1925700f2398c8c88ec30bda16cc30885730912079a155c04705561fa223cc42b008e016c04180f91b8e00c494b40f988f203e40188dca88f33b8c000800301f2088c01a803709d6138423c8e37089e1d1c8ae44799dc6000400180f9006e067c13482ad01d203842278e5f227e04dc6f24223806a00dc0cf809f0eb638dc226847881f3018c00180011dc6067c11180f90f5a027c2268b93027203a408f824f04d202143a9912b1b22283c6f291c71d511eb607c91c8855b08b461d40f984463b8c000858b09c217b43f986110c2610ac226844f049e09a406e82ad0cfe200c41a81331cce1eb407c483580c6283c5064803833e066c14880790239) (q (ReplayFast.packedGroup 6 0x4cae2939080a54316cc9505317a10a0e9a989c68d091e246628d8918a5eb188c97a52cf80e201d414951c58a4a42028c3c18926a5399e8c38e67230e34c216dc34905b609b28c3d18706e6047c5f681e9259e0e4c12283ad262e420c13682b90c16183c37682e9029e471414c8293004e448a967c373230e2fb40f4811f26260eb496782b51bae0b8c98b86650cee09240c892c3042e3b1a967d18717da047c1b99313075a07a4995860f0dda3b7c17492cf21054cae0f483730fd209b43ad82e30492199433b8197046608f42db87f121a94c4e0f4837306820d0c1c882e3262e420c20292cfa59e065c119530f87ca4ac4028826aa50b0dcc0fa9284a61716ec31853078e3a0eb297ec5230e2a1c4c3118e5aa5eb18a49c952eb86e619dc30586f6a3731a1c0ba91b8a5cb03240d152e186d60ab296fc61b26214b7617192dba5a61e0c43b9350a5af1a2455252d382ae4b461b59072a59f471400d90d5032e16dc11e4ebd9d7a15ca966c6c70e5949de93b8d30a2f30e3c28e917926214b26174858b032e08f2963c6891a114b1631791010b7a3a32953d065254d418e1c79062a3070dac8c152c3856a0c3a79bcf97024e3cda754c36b1d514a1e05f92868a8b0dac2818544a57f21dc37552bb832a08ca95acf0524a9461e6b9918717d94ab626884d508d94aae3c381b0a5531084236518783d20dcc1b591871bae0b8c321815720de427483951878a060dac1a487e9210617d48c3520388ca19fc90152a78a060dac1b9877910da41cc38793510dd2055c05f82e70bea0d2413852a18b6a1c5a94fc61b08cd4a762da86a8a5370dac839878326994a5e24b84ec878f148c30083c70e294a4e28d838f187a05f48bc5291871a4c6a946c15703314a1e3a6870ea2eb0dac8ba5285808a09aa831c2450526428c076861b20c6250a941c299052616ec03a8226a50300b406b8610a4f31b742b95277874a399a831d0632621488e1d09222a4e71a7c414526d873e41d2932c4ff08721ba291ec73b247937ee15a916b20ee1b746fd4ea9a0e641bc0ab8ea8a3c3142c99748398a4e0e8c41c518986be1b9a733ce6b23c21b648c48eff1cce17d4307835d0002355c83b82ad24b7341c929c77920c230f2923c4d926ae0002921c19105b948fe27e81a4a38347040d34dfb856a41dc1cc86df1bf548ee339923582de0ba26fac3731bea0b8a916c1e904dd48a638c90c6a44718ac3128eaaa42f19c40f882e8a41f1bf49c9920d849a3af28ffc4270c4617ca8fdc375262d47e68808e8d0b7a0a528c4d1891cd547d60f782e2a3df07bc17451d5874218ac14a85bd1cc5462677f918923aa047c8f08bed1cce35d45248dbf0c0a182c1d087691d5547868c48d729df731545c98d66907320e477d8e62a3bf1bb417451d58db61b646bd51cd841e1fca8e4c16b05c5471e1ae82ac9ab30ab46ac5189a31239aa8e0c4c50e0d46fe2ec86d0a37b3914441515da2ba3082545c34106922a2a8dcd1791b2146de6c892e3036146d626984e308b144f60b782b7227946c60ca82230399468e0ee8eb4a3133bfc122835f2311455e1c19156a33f064c11950dda62243744a151999f9607328c4cbed1cce420c2fa8503230f02fc2a25183a0d21dec281870f0dd202fc2fa926e9d8318bc7605175a0d21dec1b985031b0a1c3c3748349260d45be36f824906a945ae1b981f70ce20b928aecc5726622cc273fc51d1cfd455e436887722a72bbc7225151830a486221fc5f5087d453634f8ef8a293381462a5147832e0ba28a1c66105cd45060fb867105d144f60c0931e9e0b045c782513b83d208d289cc11f039944de28186e8a2530abc3e84e499c922a22892c38b0365443e08c91faa20b067415b9074a1f7140c1b590a903493b7608a8edca1db07d40b582e8a18b03cc1c58e36a1534274837507ba0f62fba67dc2ad19f542660fa915ea11b01ec112507f8cf60b9a83dc31f178d419e1a482949f97061c16e4e6f8a1639ba7d5c2e91b9612ca7a5d06703653d260ba81989e170dfc1c08b3e9e130dcc1a482d904d53c16088802c907308a441c807904453bfe1518c9e9df73d2c41c807b03793be629187129dcf0d2419d834f1d293b7e1a4833b05c93b76087802c9db70eec2364ed583220b9a766c2e505ce014c0ff4ec7948a29242b94ec3857219848834ec18742433a75ec4270be53ad615b802c9d570dcc83a9091057215ca705c50b079e382c25644e186d2140c2708e049d53190c1754e5b8d4a396a746c2951d1a0a62752c24b05393a861d086db0d4a1a8c74ad09124b60d52748c38106fa2d62746c079044d3a0e15c83549cff03cc0d941ad82fa06b26a7c2ad1a9d39f62ad85570d5939de1dd846297cb0ab45f24e7380a20f92737c3cf08a139ae1528c549ccf0dcc1518bed193e07a46f74e638a4e0e8c38b4e5f8c5615ca72dc6a30ae5395e24884ac9ca309242114e4d88fa1152724c69f220139163a783a69c7f41bc71dc1570c8612ca71bc51b036538ce1c081b29c5f1dec1564e2b88fa446a711c47d2421386e31284229c270e6c1aa4e1182fa383e28d81b09c17138c2284e0982de12ca702c50326fd380615a8187062537f61e784b29bf715cc34d821d062137de15a8dd69beb0d24139469b8d361a842b94df383d208f26f7c24504d937ae01f92c49bd3) (ReplayFast.packedGroup 6 0x1b2aa00c61b05394ff60c38222a7530e2418e82b10a3a3644552916510fe03b411f87c726520a4a77ccbed1df24ff49d481c10e3a2e046ba93f117024ffe9498d06a7fb4ea477c83710ef94fee30486690de90f1628786fb0df2180c30483c4a7f319ac36853f78cd61bd2939c71924e536ee15887811b751a0628686809df33be46b9428d841e20ac14b834905194fd62ec823aa7e30e6410793f10f1622046c893110d0e186c9b653f1871e14744a181b127d703b49dcc175269b4fdc4155067835e05d49b88ccb0e1a419a77ccc5527e23be408f80a4a29b0e748a64ef9a7e23be49a68d311c0a1e0c43b93b927da4faa9dcc2a1193d4d369a68d31193e0e4c702877906d64ee277ccef927e94fde1a48cca9df334c4702878310ee4fac1ce869f0e423be29face050ef24fc49a68b81193e0e649ef8d74a3eb0dac8fa53f38576332a9f8c1c11cd54fbe12887d0a7d74fac8ae53ed8e42431a8b1c3890d2a458c61e53eba11235c2448c69f11214f862cb93e0a7d3086c14953e785760d52100c59104014f9632f915aa68f18bc9a353e3832e105a9f0c04904014f7e8329061236e0d2486e53dd848a426c43e878721b94f1e1b585030daa1e1c3c590690dd241bc2fa82cb04e208fc19a53b58bea11529d6d3c709c6446a9d5c66f0cbe31329d3c2d320dd4e7e33786d0a64f0d8c27e816103494296281816121494b263ee92c786fa0e9a84dc36b0a061dec834909aa1bb0e3c86e4e11870e384295fc36b0a061de4436909b8e1e426c3745277873e3b52929c5b50d61483e3bd81a4a23b015c88e51f58ef641a483991c985a241ba182c17d0a360c1499381b0a2e7163433e477d87260eb216bc77d05ad45760f08cd8a16319bc2b94f4f8a060dac95f870e9df709c4136804f24e93b9e012801701c5137626e84529ccf0ef41dc84ac9cbf013c02682e28cb7196c9638d0c8cb71a543468d788caf4e9c3ed45478cb6151c32b4e238a4a10a4840802c989b189472f4a8ba33e2a2a0f0c1e124ed254e1ba93ad0df9253e1ba801927261386173805305c907869d584e103c223de38e90c683c34eac1c984e106ea2fb40f082b51996083c0ca819106224e7c7e282e683c335d408f8e67275613841ba8bed072607041d6872703c21bb48f7894f12a61b642fa8001212231341a482b711ee4d72626d3ab09c20dd45f6839303820eb439381e10dda47bc36c85f50002424417383550322065c0b2824b189a23de47b929313a93136016910f12ab084403e49538bea00041c98ee723ea310c8b98e8322460a4a4a7c1f1259107866ba84e127b20dd436c93ab1cce078405f93b50106143c84886fd0cee254c00c825d069225520f0c4e12756399c08f81e10a1e253c0ee8349084225541dc90b11887009c00c80e092ab0dd437e86770cca467c14a8213241d253e27083750a1e1bf433b93d90db24eac733811f04ba253c4a9c50f0842388c1f190b0929f47d4070819f06a909760f791c883c313849ec83750db24eac73382c3023e039c041909104ba25544a9894f1662308462b8c4322ba3134345850110fa2a943bd80ed01e203bc972815b02be1d143cb81e11df60d2415b935d053207bc8f791611e9d3bee27083750db2047c73380e7010642449d591a924a5097608f8e6701ce13849ec93ab27ba3d6c12e8d0717023bec0c68778a7bb341c5c08efb15df0e245778778a4a713841ba93ab1cce25545988c2118ae310c8ae868b0a0221f4552877b01da4b940ab82e7276219949c9919f24a54f6e28e838f03614f661ba86790a1a1bf29ebc38f15dd4f560cb93d092870e3c4a153d38a16116427184b4a7a307fc02482e29d4b15942dc8ea500594f3e2fe8d56a79b149c08d862f255139ae7358d30a797186c0768296a79315a42b086aca78f0f3c86553c58b26184a9e1c5bd0d594f068de8708851b1c3414653bf849610a29dec1db03b20a520ffc2e3276207fa9aed10f052610a49ae53bba41a15ca9dccd071aea4b7e0c68b80a4a7084c14b51a98dbe46a2146c28d0621467e313862d0ae53b9e9dd8ee6a2931584309418da0c24b7c36b838720ca41844a182fd01da06343e84ee787260db48b991f50531063611f8298831706340c5802c9dab046c16e93b700f60a4a270d2772756399c1b684e1056a2fb46658ee72772190c76a4ee787260ad4107831119960db41d6895522921cb436d870d0d461a9414a8ee703e2467c9d8514987260ad4107831119960db41d686c10d8a0b9c0c9823a89c3399c92993bd277235cc6838d712292190c32486d506d213843bc8d6704aa0db40e0816f17020b9c1c39128a77b399c62a525386da4eac1c983ad0e42399c6b98d751a0e494c8a442fd871214746c882fd03613a0e36e8e82a777013402782e8a3eb0d2412580e1009a47d29dcd0a91ae54ede14c82930b76089a485c3750cda242a9dac0c70192310a510ca21144600b28dbc51d071e419483091b6a76711342315361873a4d829d8c2e30b360b9a0dcc1b910d5384e15a8e12a75b0b942cb8ecca757399c9d4d34d193d4e9e8308d90a3df05ac8f753a380a245ca9d0c69f06254dde838906ea6e7142c22853578d1a123c0be84c2a6a71dbc0b1534d85423152854d0a91c094afe3c192bea6970e2c1c68b86a687139426b84aea65f1de41c690651cfd))))) (q (q (q (ReplayFast.packedGroup 6 0xb5c9934cd5804a007c08e4bbd873a148c5f286230e2d2dce302860b1cb51f1634f87168dcb024c5de88f71cd6024c5de8cd517da078466c8d1f072e0dbc4fc82450db60d8c5b986e51aee342c6ad8b8505620c7415683870ef21f14880862f0d0e4ca485146e586c635c4325908910ea1d3467d870f017e020c18e86e496e7353c5b98d77063a342a5b9c5e51b7e091436d81e1257e419468488750e9a1c3c05f8083211e09ac84883550c0e07ac5b991c10ae534268448d089a9f35cc12286db1a9e192c84488750e9a1c3c05f80830dc9353e95f90651a132e0c7088d089a3f18bc2144cd59cd62ef47608092977b024c1cb8e6b177a1c743e0c36f07591b961b2909f04e21f042fa88730dc933362fa826e977b2ef48ae4be58a4615cc72d86290e2d2ef60498e6b038235cc1b789f9193e2e046b8908910da41948624a4f81be09aa4fcc3970e420eb23ded09b0fb9024e6ba8e6b1a3e09140f08093177a0d8c3de8a4f163633345ea89f917ca1de43bd87dd14960e645e38cd186364b1a666ca4f163639ac0f08bbd06c609141c989f917ca292c3bc4a4f873e39ac1228fcb1da927e61bb860f1df6422a3dec0931a3e39ac08f8bf10f7a073458d89d587260dbc9ee47bd81262fc468f81c103c22ef45ea8383283a3f2c61e8bc681271ef404991388ddf1bbc660940b19651bbe377940b28111bbe699831d19d518fe15e83108c77083c1cc90628853083c1cc90a281730e0c9e040938172347c73587bd01260ddc08d824510561ccc16e81951a0e1aac37740b99a3e39ac31f87bd01260ddc1cf8245017227540f58fcb149e0a4c109822d0c7615bc2148d5893ab39ac68f8093017218fc1bb833f073e066c122826f149e433414985ed0422149416e81950302064411e85d524061844222844900b2388a340d0e50b8502e631f833f067209948e680b88c7f0e7c08d939a8173046c05c463b8e661ac436740b9848a0e7c14982110336047c29282dd032a06040c8823d0bb202e431d80e3005a19fc22590808c77078408f80df00a2122c8d6887b095e353c66c40b981ae02e4a0b40939cd6347c122863b04d607b40eb8093073e066c3de81e10e6a3f2c31f86d906aa2dcc08d90cd052608ac4fc463f9cd6347c3de80930e6a091431d826b03ae3f2c0f6839f03c2275431f463b8336347c1cf8e6b048a333436c835501261ef40f08735080a1a043058fcb16e6046c8668293224618f431d82dd0df206542868f371a9e1a546594ccd8f7a347c1cf8e6b048a07845228fcb13aa33346f7811b219a0a4c2f6821105ba06540c0823d0b161e449404ccd83c239ac68f87bd01261cc41cf8a451f96275412281ed0c7f293c8668293042608ac31f89f9a33e18f468386ef8d2a3cda31fc39f033646a493c83548127347c1cf819b1cd609140f089f90db20d548488093211e09ac302860b03d63f2c5b9811b219a0a4c8e0914a812707840cd839f048a1b641aa811f1f962dcc848811b0526084c049860f0c0a182c10c85730cba18fc31e82dd032a064411e86cb0bb21bbc8e584b51a9e32cc66a8cd1199a1a5497c4d4fa4b6353a049c245073e0a4c0cd86d906aa37bc0f5822d0456024c84580e300460b0431e86cc81274b040498151033127e67358d1f0f7a07847e589d513f239ac68f824504d607ac0f681d7211e0e7c0cd8a4f219a0a4c89191c1857e4d72527c11b1a3d27e63de91c093ab26bc4fc8a4f13aa0d8c1c1909b06364aba8e0ca4514921ccc68f839f1cd609148e0811b219a0a4c16e8627032a48646f7823d0baa184290cc1ed045a47ac8cf51c19a3e39ac12280df01ae356215fc6dd057e0d526acc39f05ba046c149821124312dce2b7802b05811f0e011801501c51ef668f8e6b03824b7c1b7877d07260784a12872d19b209141b187bd0f86292c3bc8d59275233ea525d06520c243723e1c36316b22e0c5b9838905620c7434582ad0ef241843e287050606186c10290a28f7b0d8c36c82450bca183c845908f1bde190c05f80df01ae077c3de90630422084c3e18a4b275227523e1c1d7010a00b41aa82bf233e4eea3dec36316b22e0c1c482b1063a1a2c16a87bd0f8641843a691c0a5bf0dbc1c9941503c24b7c66e93dd16954b7e1c9836f282a5094a1492df25262e1296fc36306de0e4c96f92bea8532d649ee8d0aa84b4fc45c046819bde1bdc86081ed0c761a02a0bc48b08c91c0e30d87029a3f347c6ba53c786b2504268fcc9f1a3e4f1c0798aa50d1235c29e3d41717014d2e053840e9a3f457473593c7282e327c9a5942505460d8c5b28e7f0f0e1dec15693271a3e508c6945425a6960ddc3938405000650946a7c363264e353a9e3cd7522ba505c73593c7193d509e0918942a78f047c0e6836f06c64d2c6b993c7284b1de483294248dd717d432186eaa78f1c3c83980bf278e509673f8b80a84719ac8455421a64e42746e65255830e4952a0ec36b2839507e0f5809b0479507643e88831c8b47d4722541b83ae076411a541988c24952a0bc1c11dfe34c2001c50d0005505639383ac85af058416b5413808a038aa08c383281f0c841d3540d8fb6418498d53a98d164ea2a05c31b063e336aa04c3211a115006832906112864c440769400a80f095c3e84ef9a7f60aaa735cef91cd54fee28793faa80b500438554038cd6) (ReplayFast.packedGroup 6 0x52f601a90eea9773ccc1f9901a922f406c1f7903a921f244c48b831b121d52e63629004a96f0b3c12d81e2a96b3f4c800904500864a3aa59c25b00b546f61679016a28f127c7d340f98baa174c5ef86c50b1e406c36280f91e660fcc81540f98d8616448a385d501f22efa803c77b25a10f0e8de934e81f303e436283c3059e40121e1c5911fb503e62ea83c317ae163c36285d30b1603e4a598687200e0c6c5e4869f17f214648379097269d401e36286c3200d03e63f692c1239a4fec5ef8bbf17d22e845f38161019e0f047d080f91eb952ce2ea8bf6a963141425654ad8a2614c2934c4e309aa12b285acc4f0bfa354241ac4db0a811d6e3ad8aed08e22bca3adc47708ea350a2bac51510690f0e36286c30ba616442c5858f0baa52b43ad83a50aea1acc5ef901b216a2fa41e18fdb209e40143289268a16b406c21584991fb6413c8028043251e42d41e6475b97ce41247ed904f200a17f41678ba10eb62efa934d269251d52be1e0901aa95b1754361858b0d8a2fdc1b886f6a9571ca437c54a98a0614ac85c906ea76b283c412877b20d21c3c3f780bf2769529e96894a5a35606c2a51c35f159a5134412882d20d21d3ca50d1890d6e0e9aa4fc2b525152196432918895170ae4545549d8cda51d277cc719258220a43018ef8a55f1c6495742098e4e0822a4dc3a10e215266314852308c5108e3018422a92f182433a86fca92b0e3c98d549386b2503aa48c3630349361e03c8d86a8d70e34a2653578a364d5a972c50125c9433e1cf90cea77f0d74a3551cd86ee47320d6c3870359458636091609c37093470d520d82264efa313c62724194ef61a780010bea0cf413847ada77a1eb29c0c51d2701201628c8804a2cb0e248b24d8989ea362298bc35d262d0afe0ce82bea91f0e1c1c78c809b430dfc6d053218a2a4c84297548d87060dfc1be8c80a9170ffc7718f2507f63caaa44c3690dcd521e1b381a6a90b145428b8b22a8d70d9ca355317a62e069aa33c58f28cd4f3e07993cea907427426454819b0a1c3c1a4905e908b145c1c78844a8ff0a144a1512581e644922f0d43d0bc13c46093812302563c429e0c4db2781434e8698530a8fb4a4c60d547b8a2e1de43bd9065104a06cc09585309d7b077475e4e73889e39ca75ec34905723af2a2fc3ff1e4a517c795547989c61354258547786ce0692a3ac3750df920d641a8530a6434c8441154738a2a4d3a92ac39b24a951c61a0833705c9518e0eb9462a1330dcc136909904e151be1c18de8844301e4110546d89be13a42314e8d86920ad4746546b86d630da982c0e303ea4c1472f524189264902709c19b1c2536e61b38db8a8d31d444a1546780a20f8aa32c35d034d0ffe1ff901107e64082a31c1db04d951861ff8f2528bf0fc479343ff87f20ffc8044b11962a2c44538525f8bea0002110c22124be4a22a2ec25b1f9d1cfe85b83dd0e7e1664174545b8b1a1644172545989ea13c469654579a4e03245735455a71a30e216dc37305b5514e15b818ea8a324241528916a89f0dd49c986fca89b14544225297856e0d3415c9296a8970d7476b544982ea4e0aa23d44714e524ce15182a5126550f60eb943ca88f374453e405983de0162a22c3e1002e15ca06dc0db0059510e15a839d061d490615b9240990b0c3414b4ab5990a0ab455a40138026004408e5441900e1282a1fcd231ba230d2a1ec1d9046550ee3bd8dd09dc7407c81983f91e5137c66f88ee2a87316541ee4e738b2a39ca58fcb15163e0c7c5895437873a1a8c31f543582fa4e0a869d0d303614e0e28b9383036150ce17b90ee9e970e047a554319cb61c5a926c6db056a4932a17cc1b271a2b2aa16c5130a5d50ae0db8198a85305ac0b28f04a84b0d2419d82eaa82f07dc2c6875aa81705940b5910e80ef01dc03c92c296230a94588540989ea462275ad0911d6a0d529fbc07700e206629f9c74706be421a9efc51707020bfa9eec79b03654f3e1c593a4a0073f7c1409002a70b145c1c09384a783138c236507f85ce18dc9d8907ea777203425f53a98a2612fa9d3c56f0aca1ab286ed06120ca09141cc90dca40702842e79202a6bb4c9c994d1ab1c21007600e801102e542c632f90b0a1eb108406e848121e94be623484ed0922467a96fc50d0a46442c37a90c1222e0cdc3148714a58314349fb52af8c02148c957860322154afe1c18381170d4abe1e28ef9066e1c4a940c50d222e1be289bc481115d33361b5877b20d21c3c89b80bf199949e6107810d0525496e1588e22a433062410d8314a407085c11d51f1872e0eb2853c58b214d02ee05d83068fe333543f885728613083c90d882a82a30c240a847f18fe2009c08e51cd8c1619a437b51b9846a08cc05385da82a305448dc51c183de026c11951b98c7a0b028b1c2b1060b0e1c182515d8a1a12b2872c18327e5427e339928aa0e705f48b14e7f871a39fa79bc39927bd3bfe10e83149dab0dc41c8941485af0ac416b420986e2000a0e8c1d123e20822735c35f0dd10c0613c83009c4709041b087b69b7f104c2454cfb8732083c1c7851d199646e418846e59ae64f3c62a440586ee1012049c6e5023e024c0e647df85620df496387df0605024e73580931d8233ea527c1eb149d35661bb865d0df1353e1bb83549a134e9c8394cfb9dfe1b9469842d786c6)) (q (ReplayFast.packedGroup 6 0x121450b40138132367c00987a3045a3b82009c7a307f2004c6f085bd00c621e42e440638f46004c6f085bd07f2168c0318e931bc6464a009c08707f2018c009408793be3ab41fc85a300c60fac3fb87f50eba210404392a523e600cc6e28ea71c0e0b8410c49df87f2168c031919513bd33de36e86db10d1277e2d1921d1d1121861f888608f47026411d8d8d1d120d1c1a687a30b9e16d42e885b30622277c19f83470db6368c1d68cf71a9a33e43448f0e9a9b1b6c18f8da91a3533de36d8cf71a9a36a634a8f0e9b471b646ccc6db0e5a364e0e5872e93bf0d341a3831113be389476549df87ee3bdc36c86db0e5a271e29f8ed28f47075c2c88d8d1d12026436f86dd1bc215cc4e38e97006e083436e86db0f461a9c3628ece8f47399476591af0f460c5c6f349c7868e1b6c1a68e9f07e6364c1888d9913be176450d8695138d277e1a6834706221b6c73682f913bd366673d8e691f5a3c326c9cd930d8a3bda6c9c6dd0db61a9a6c6ce2d1d1202646d18d8d1bc236646c94d8d9b1a0d441a386db069a173c2da85b3062236bc14a8dcf1b5136666cc8daf0dba1b6c35386c51b6136666cc8d8d05f2466c1df820c90f30fe403188789ce31aec7764e698dbe1b6c3188277027138b604c93ae9c4f3b841fc8d9e9c4b0d441a382950db639947628dcf85f20a0463e86891901277e4f5868913bd210e34a8e931cf60bdc716420d9b3e3aec1f98e9e813308ac1068dcf032a38941a68347061e0d4436e86db1fee386435586b10d6616e414a8e891086399470e8ec505ee0262421c3f51cda11ec421806f096e46447134e259b9e08341158ff71c32389475d4e5d98b6329c14f8d389c4b0fd47368e891de211ec03786b922aa210e2bb88429c333aec1f88e9e9b9f08c4770420d846208ac1068dcf0fc63a2c7388e19032a389270cc4b71d7d08366e787e3032a38642d28e21041a3a2270cc22b032a373c8958e191fee399403683ea9bc71ae47444dcf907608ac1188dcf1d1639c475f919d046208ac41d8dcf1ce23afc09c82311e0608ac73886df0db609dc1408fe51df9378636f86dd03ae0ee42ce857283a30a042f381d08b93172435c8ef08b8f15ec8fb85c70d723c326e7c351068e3ecc7df8ff71b9e09dc1498de31cca39842bd8de108c239a26f1c139243e3a5a6e7cdcf1d0a3974740857b1bc23a1c230913f1bc53fde2d185a51cc9373e36f86db1b9e3f962dc86309b9f3f9477886b905f2373c2bd919b1d2d3f967328e611cf61ae47894fbf8dbe1b740eb83b90b3a15cc2dc8fbf1cba39ec35c85c89f7f3aec433c06f1d12219c7784fb39d763ba47d68e6c88f73b9423d8ed29f5316c46ea882f00b53dd61b894aa9ee33d841f88f5c9ec701d4024822b01513d1e58385fd15e53c4e2bd83f122ed37ae2d985bb046d373e2d285c69b130e0c27a94a2933b1b6c91147638a2e36223b0c36f21351d661cc94308a9b40bc2f1454786ea14249ad42f58fb221c2178c31f258d080e21090e8802700dc2d19185243d001e36294330026001c030c22f1fdd001e362800703c9004e36286c3297250cc00380132036413c81d806103cb52ec815406184623f6c021928f0f1e1f8c81585b100de37548c882f0802711bc48b4007a8661b1400380131fde08bc7f240138d8a001c7f283ed286608c4a5c86c3209e40ac7ed82cf0b0e004c3c787e3096e06547dc401383c649ec12d8f6f23964122005c2f71339001e41b9433297203e436186c50d66001c009823108f6002c7ba8f631ea23dc47ab82cf0b0e096c0f1878f0fc612dc0ca8f46801703e41f6801300960f8c24c8dc7085611eca1982310d661b1436194b9000e002c7fb8fbf1fe20b3c2c381e4805f00ec12c8d950bfe1d942a1879724f5002e009943304621b14005803b1fb5002e07c83ed0026012c1f18dc7085650cc35986c50d8652e4003802f209e126435982cf251e1e543e6885d0ee61e4c3b1878f0fc6002c0ca8fb280170ca40378dcf0546002a017d43304621b147ed40138d661b1436180f9297250cc00388371bd63fbc0308f6f0062004c3d183172319004e6f586c5106e3dbc35986c301f252e4a198007005e00c47f78061209e0fb41f192a31fb64a3c877879705ee0c5c040811f0242004c13b8dcf2055004e7dc8f8f036e004a017cdeb0d8a20dc7b780310d661b0c07c94b92866001c7f7802f08560184827849907b204b404087550eb21d843b8879910b61f349478fdb2322002c1618203049e3654178cf8f01a31184826400b8016082c2a1854d0cb1002e19282f505e209e42a383290daa0d7c14f80d10016140c3e881630ef20692017d04f07720fb42da90ff07c242dc24c802f00aa3f6c877928f1f5251e42c382ef0f1e1e543cb87e310ba0c5c32c854d0c66511401780610416020413b811f0916147c358862301d6004c2364deb8d8a3cca2ffcdd51b2a1d8c3cf4551a23e469a003c83707da08bc87e8fdb209e37ac02a83e307c2027c24c842b0aa200d494787930f2e1d8c18b800700c646347b74007806a3d8c0968259000d154616785871e263cd40f2c1e504b21e4c3ca884910ba19642a885fe9bd73ccc8158fa71ede018c6f5543387da40be07c85b50bbd37ae0968dea9fcb3ccc81583f72075245e48b902a9f530b341678fa89f6740bc7f294331f65) (q (ReplayFast.packedGroup 6 0x11bc4308533104a1dec83492d120de126c0db81bf090241a43f7877b0e1e140c36a8a2b11fe10cc28b87ba836f11bc21e88610a66209483487ef0bea1dec38780bf06d64c0c41190650da650841f683b909164dec26881b70eee1d844188e05119520c61dd893712c207041b688e3270227e44b64777936a0db42b5856500420eec01381c1023a361423682b50c6220c43bb88a91c222232418c9751c22239a3bbc3b914b223fc39080f31f0506de21e83ed091611bc4308533104a41a43f7906f0ef61c3c96886d328421b840e68777036e22844b882a3134506de37083ed091607340db877787720b749e681950e6607920dbc5f507720fb424580bf26f613443218157036e0b9c1b9825f0d0a24cc4a041b78dc2159401083b906820ad486a901b039a0ee439b87331fc23fe40db84610e1a46c480c88331e4906de1dc8edb0e2e06dc0038faf0eee4042369d42108de10f41e08701104a14cc4208481144510f650b843d0da614f451994210b8e210229ec831138e14ec29e903a938f20c443389c70a3e42024e3ced1118714fc7794867938e3bda369c6d3087a21822e3c3b910cd10f64188503295a10f42e38a17077220943bd90690e1e1fbc05f85f51c9910f621e88c3104a26be3bd90690e1e10ec3f748c39062140ca56410b890a042a2e3c8310a0652b421e83b9104a1c04266c7a3143d10f64188a170b8e230c242847d10c228ac28188cb25c203243bf877b0ffe209421e84cd0a6124a606492ee9247142c733491f9d3e3a7484048c390620ee48054889904a52b243cc6492951171e43c853f0a76171a43cc3b9201e3a6c74c885890cf121421b410b877614940858464906310e450b45c19466170451146bb87060e9a21cc46f077220c420780a308721aec28388412842170451944398dc215ac2ae8019004e18440718a2b086a218428f843890c315ac2b2855d0ade3b1a420c8c303c226ba21cc3b908de37c44308439203a3a9c420486187723d7c6e2884090b314e4420c53d210120c623783b90a26200c412877b20d21fd438787ef017e17d422a8a2a9007140c29747f7814e17723fac36b0ef641a4932870e8f471dec8348e3f25a110de051840e886b10dc21a85448e7742743f747018ef641a4968849f20dd1b4e1dc83bd0a0a1b4c96d84ae8da70ee41de94b08d770eec1dc939508a61ad62fa8651817e15122e3c3b91d623acc29b90808b830eec1dc83bd0a1612b49b984530c8617d405f8f4e8b5b17b42f882988b3b155c2b08614888b0fb42c585b5000e176a1e5c1210101080633c949e835312bc99284b083274e1c0d4405780860f2a029c5091ee900ce12d91268027080476980130326372c222801300ae4ae470681931bc2167c02990b7080e367c75d8033231d11161a8833f088e11141384057832616b402b859d21d516b60098193223a0cfc1a6928a8b43378c77843c986d6421c3f7420188de064c2ce83b90dbe1b741e4846f28da064c1008de100a616e475d88671cd9166e3668bf4840308040c9859b08123b822cdc19300264474951816f067e0d3417386730bc63b821f5c4751ab9080623781931bc208042d983ea8403105410043eb88de51b20c9cebb0f46064c0298013081a2f7a1e4d14b28d9064e029801307920fac2e08e9f1d121aec77885a3243a20f441d90bf0fc644ac430859b1c1a367c0c98e6d061a465c7104193a3a6064a2cdc5a31bb50fae1e48ef11dda166c1f586c11ded14ae5f08bdd0ca22eea1e4ce9f0b820f24774857b00a6004c7448de31e2620ec89585a11cda200429545a180de21620c9c1931c4114ae02991fd00d237b21e4cef70b823a7c2bd83c90aae186c2d6868700a6004c36f84e909be135c36c84e51d1214ac61d8611141a10ac01e90ab0b8d14ae02985c11bc63b942d0883b1d3e15ec23780130a7e16b41d986d30db21b6c5fc8bf717da247c38084f50a5612e434788230e7617ac3ea45c18f463b821e4c5ad0d0e1e8c1d980531dc23a7c2bd83c90b2e166c7728eed0bce18d435a85c1107a20c43668a52879315ec02980130dbe13a436e84df09ae1b6436d84e503ae15cc3fa8ee518761844506842b007a0f2453390bf0d1249623fac5e71112299c344868f24791e8e100859100261b7c36e83470db60d340eb87a30d0e1fd41f58eed1d121adc5fd89290d2a15cc5e585b706211fd62c880130dbe1b740eb87f48f4708042c880130dbe1b740eb87a30feb173449185728f47164400991b31de10fae00986dd0db24ae49a1867a8403004c0298bde81330a045d540738dbe1b64308405380e60fb402992a30419014e1f580990026014c0b782008b93172475d43eb81320fb400983eb0bc517266cf83f71da50fae039801307d6447410643eb89ae139454e4099813201cc7138ebe813301cc03acd9f07f23aea039c013009201cc100911d00ea386475f4075802601cc88e8049040201d470c8ea280eb0fc4770407387d602640398e1d00ea39940098347069a3a2417b830f17910fae04c808d05860d1c038807300ea004c1a8834d1d120c3c7368e21096e0bdc3d08a8d0f9a0a4c19182a317510266009804907da02a40a383ed0026012405484e909ae13940438dcb223a42dc95180dd1006115c2f185f51d763b841fa847a810f3a7c75d83ef1da5004e0098eba80c7) (ReplayFast.packedGroup 6 0x127c7f6432386de0732072c56b0aba1b6419f8351002609ac309402f8152001c1f68019077240447ae84cd0462479c7e38fe1005e0392146c07f07720a347b842ed832e3e82146c44900660fc426684810772232c09180e588be3e0203fc007028e17d400083ed008101ce1dc8e191dc101062ae807305d900ce0548007077240240208fe3045e40841fd901f028e001c05480411fc608ac7e4822f20420ee480483fb203e00cc3c988490b123aec75b83ed00fe408c12d895b04de0bb475d8eb707760ef4215844b239e13b422e902480ff0fb400380a900823f8c1179021077240241fd901f1ffa08ac7e480331d763adc1dd83bd01ca256c176844d0892183c7b084ed051a148c1d2807f0e6640aa072c56b0aba093c12c8615089a3d82019c3b9201216240218019004e4acc41080331ec2093c072428d84b21e543e687930f62159401082a904ee43540cb82ef1f460b341914041808202a41f68ffd1f920814146823481cb050c072844d20450a36146902a85db14ec245428d8aba15942ed86b30772402402192950d8a409c81482f921dd01061dc90090152001c118902107f6407c0a3804080d70e74146404187da001c1dc9009015208c481083fb203e16942bd8ffd1d763adc0ca81970a763ec47d1848b00d6474c17b804108561e743d087e3217e0bb441d83cd08d61274247851b0ad615942ae856f1d8e170c29686b92776208a054c3ed0aba15941938831064e0ee480480190042001c1f680a907f6051c80f432787da15942ae85df064d0ca61dc90d91f9d0c9e00c8021000e0fb405483b9028e00da0f2cfd104b640fa01bc03720160fc4819403787ea0fbc808400787da15942ae83b9000e0ffc2ef83b9000e0ffc2ae856507da176c0f280370e32017e0438a5e806f0ee400383ff0aba15941f685db03ca4a5438085c1006e064c49187a30e6500de1dc800707fe15742b283ed0bb6079436292950dc61614359884b0b820834010801900be1ccc370803706520fcc81490270c6a0c9c7e492271fc60be44ed43298772001c1ff884b0e0211bc10680210032402480c90170c6a0c9c7e39227105e3f8416882f913a2144c25c84f1222a48142514327806a4a3c2c382cf0f2a217432a40378772001c1ff855d0aca0fb42ed81e50d8a4a5437186b3109608341778037202e0c9ca5e8fc6864f0ee480b855d0aca176c35980210032489c18a882f05a206447d0403785de0ee400383ff0aba15941f685db03ca1b1494a86e30d66212c1068021003200dc1f99029204e43bc7e49227062a3f8c41981911f45017e1dc800707fe15742b283ed0bb6079436292950dc61acc1d2805f05de0c9c3e587c90f321f8c194803707e640a481391af251e3f8c1168fc886530ee48049017234e3f841168fc7006a4a3a02fc55d0772001c1ff856507da176c0f283a50d8a1b8c2c286b30e0211bc01580210032070429984f7104a1dec0c787770332055c0b982c306521f3c18b805f201212f480c405f800e017c01b8081025a068a417d01910a63f823d2c9bf02c252423bbc00707723ec41f98fae8dc7001c1dc8ffd07e63fe22c2c56f0b8215742b2856b1d8d07961dc81e4832719ac430400787da15941dc800728c220bc795400787da15942ae80210772518479585db1082161417781931246001c7908f310d2a0be45208f1f220243520c9c58510820fb42ae85650772518479585db0e0211bc3bb85c1032621840f286c50e323cc434a8a40832728e42b5855d0c223cb479785650ade0ee41de84b3095a055c2778ec71456297c289843b0dc6064a2c2c9db0aba15941f683b928c23cac2ed80070aba15941f683b928c23cac2ed85df1e42210435987771e5e161479383e907ce3cc431a88670dfe1a5c42f886310b61e9432c9155059e3c7c1168f1a90cf210443389231471219e2ae856507da0ee4a308f2b0bbe210438085c1091615ac2b283b9077a21643188a39095a04fc956486187720ef48ae4859821a0c22420c3b903ca3cbc3bb849f1e2e0fb42ae85650772518479585db0d8a3c9c79884bd03223c62417d29503c91e8e0e3848a8eef0ee479245c1877208342e087010a770eec1de853a8e030ee43808f251e4e0fbc794470187721ddc1dc900b07e6407a2e0c3b9110d10f628b838721a504ee28f8e76810f10f409d807f8772021c2e088c300fd021e1dc808708de219a2e0c3bb07720ef442c89170a7714ec29b84ec899b0ee448f4435905e4a3a0dbc06f0502369209dc8e7087a13341fd83ef086a0ff43d181b707723c9c8108231045e43647f185c108ee04ec9da88ba8277050409d8f61005e3e122e0c8e7087a13341fe83ef1e4e10d43d181b70b8250840508840899b239c0db8861077214cc412877b20d21c044d7870f0fde02fc2fa84550999239e1dc81b720160ee480487a3036e10f41fa83f707da15942ae83b9122e3c948088231045e3fe486c8fe10bb615461dc86b30d8e001c80b9019059e0be42a847a3836e10f41f685650aba0ee43d1900b20120fd42ef90108f470fb42b2855d0f460fbc1fd88318bbe40823d1c3ed0aca157480f83f10bbe40ca3bbc3fd07ee402239dc73b25a11d8615a8373267d06de0db88608da7520c6e8449b86de27e20dbc1b70772126c41287a31471126e23785328867074c0ea87b6836f)))) (q (q (ReplayFast.packedGroup 6 0x28aa0c9c193081d018603088ca832715942ae83b90fee1032085c007010e285c52f851309ee08ac500835d0326112c2878a2b021614b4412877b055a06fc465410b945611d408588ca8327021c52f871909ee144c0038a17077223fc0c9852d08de10dc0f24193845628040438a5f032628e4411882520ca1dec7088535264e276c0ba83e7136908ae0438a5f032628e438c84f70a261bfc1d281c104564c9c0e3877b03ca469225cc46f097114ee9c39326899b1c648a644b98a4600841dd80272262118a25bc8cb08ee285a25ac441074d129646b938f12cd128e1bb90c08897066c225449fa0ca384224ed2bb061d122e043890288bf0e6c700444b8db64caa1dec16f07791126993880b0949111615a83fe886b41c476b43cd87060f321ffc66d07d30dd417343e7856a0e749d043bd87720ef433c850d09690f361ac940d28210c16158831d0d1a0c121d7c3b9077a14342574329a10a0692191d00f08763d9a17cc2b507220c3a176c1e905d10a461c69320851b0e0ca26422b940226d4533820b86da47c20f2c0210776009c2378523218e44ba0e8c82520d237320dbc7330d9506d623a8530827b19cc704413b8d0e51ca072c1c30239034605484830a3e03442a08509000e14f452f40d18152120c1dc840f01a215942ae80e50e4a1fda072c0a9090604ec28f83bb08ca15942b580e50c620a4408d861b01da0ee420780d10aba1fdc3628195062a021c4818a6f036a279207dc5090a421c6c2a040e581a215942ae83b90e3e176c9a585dc81a30ee40548483081902a60038a1680ff021c50c4073a12e1d1a034c6830da1018647f80f3131d00f651585fd12b500de15890a480670e4c89a402f8726428a015c8570eda03ea003c033077200ac01b83ed0aca15742ed83b9000e02a4019802b006e08bc01e8fe1005e08c41948551203500f61dc8033005602a40038037005e08c4194822f07da15941f780431fce01bc01e9035122e111494a903900e640da01ec0330056001c05483b9006e08bc1f78fe7005e08c419494b30f1e1f8c25b81951f6900be7fc83ef1ffd00ae01e80a9000e00bc1188fdb00660184037803d00560ee480d9049296601043c78f8f0fc646440684061807a001c0548061005d00f6017855d0aca0fb42ed86c5252a02a4003822f046200ac01983b9007a16c4034806f00fe03943ce8799027a3f1c7fc90170b0652da09ec0a9000e00bc117855d0aca0fb42ed86c5006600ac1189295007a16c4034806f01ca1e743cc83b900fe0ebc2c094b31ef23f047eb8fd90c6a0be423081d11fa903968c8820b01ca455480184611efd039682584611f1901fe8098fd3208e4004822804300e710d48aa4069806602a40158007005e08c4117856507da4a5401e85b1077237543ce879900d252d48094069806602a40158007005e08c4117856507da4a5401e85b11baa1e743cc83b900d2160c12d81e3008246f47fc4069806602a4003802f046215941f6855d0bb61b140ca876a8083096c7d4403d9fbe3ef47f58fed04b60b3c4ad8753136900be0178033000e0fb41dc8323007a168c1f88f810082093c0348fc71ec63f8493e8c431ee101a6020802b077200cc01e83f104b6404a020c033077200bc01e83f11f0200ac8098007064601a47e38073104200cc01583b907e2404c0038041203212f40ca8fae80e70ee401f82ec80d315dc01983f10b460fb400380a907723d8c7fc8fe104fe37544ad879f0fc644ec3d8883b00fe26d2020c5770b4615bc1dc878f0f32213441e8aeb0b8640543599201203500f6015903f005e3e2419180411ed2097c01e404187724044015903f0b0200bc7c483ed000e0c8c039854b006602a41dd83bd0a76122c215844b07ce13b422e9041050a010201ec03300d240fc1dc9011000e0fb47b4803d087602b40918d95112e1d7c13791e31ec603ec13f8fe8805f03940178461208100be01580e5207e179c01985a9000e04f40548021004e06dc146811d04ee188442b802f0f6a3fa4154822b03c90a360db81c1140106de003813d119601cc1dc854b036e0a32193c6c101d50a361d2853b039906de08d82a3131d03960108007027a009c072811d1196263c0e082a31401039601983f107720394230901481cb09dc01583b900660fc480985a3000e02a42f380e51fc201bc6d240e58772404c115820f1ff23f1c4ed825b12b637bc1b7837314020c6c4da407f85520c842e14041a07e179c01786211fd2213c115884703ca473a017c5a9036d00ae00383ed0bea00040158143089a0102015c28d00fe112421580a90bea000400383ed00320eec1dc83bd01ca13b4015832308ba41047b5823123ce3f54017845f1f150c8e0a38006805f00ec12c8d950eca1e5c893805b0a8617fc7f0402b800e051c1dd807f08920ef42fa8001000e0a3407284ed085600cc1d7802f0a46147c22f852500563da47c4803d00d202b41918fb7032e3e940a58123050a22143a04323832a001a015c3ed000e00cc05485650aba08c42ed802b0c1e15942b7819506461ac476a81cc86471dac191825912b50c8e7b684bd1e8500ae054800700320fb48f38231004210ac019856b0aba00ac2b783b9077a184c1278323088a09ac1a4921b031e065c86582e30d061dac1f480430b12016c3c787970fc61fac8c883cd1f3a) (q (ReplayFast.packedGroup 6 0x1c00986df0dba0cfc1a682e528b61b1c22c85730b6e08cc2f144598ace178222bcee11dee0d1c1a68195032e115c022814123ce0c3c23d845889df1b1c8b944599d76388425e8ef088af004c1a6833f05c63bdc36f835109d2135c36c86db09ca09ac2b784b908ae11646e384af09de16341698c0d18220f0474f42d380260b4c71a8e5505a237fa277c6d90dba004c1a6833f05c6139426b84af0d0613bc60982d39c2a0b3c1698e028adf162c309445989ae13942748351067e004c135834d05c63bdc36c86db0972115c6e38c49181e12bca108c4088af116422b858f00960f8c29f92cd096115ae2e791dc8913004c72c82cd1c2d11ee362848884b7004c721825b08f638622b2c503262d157612d8ee48aa3135c27285ca88bb117476c44b98026154425c8e4a8aa3096c12c8dd28a7b004c1a8833f04d6472c1d744b984be36f204ccb9b09de096c04c8e74894b004c727825b1e0d122636e86db25390eee1c0835d09ee51ec0d3432d800e09c413680b721bd0c96058826c80ef001c1cc8245056a41dc882819f277a397c016807727d1042e1a4833b05c5036e00380d501b503460038597224502c60038085008d021e00394371899018e2428416807b0cb41d3401982ae4162003c007142e034401e80190b8e073201ec08714be00f40cd86d90a1a471201ec1bf0386042c5338a4909ee2b3441190610162144c1dd8063117e00f49c682a3129a260c214891c816306fc0e1810b14ce292427b83bb070651343478acd1046418461e8513086e20b43a78021104a1dec1ae81a720b21a1c99086d7091e4c9c0ad93990bd602c419288a908be2282192c3bb06ba4e3415183250f961e9c3d587d088971d3c220c35d05e1042e0318e6303860064524810b01d61cdc225850f09ee06fc1dd93a7030e50b4412877b05ba110415188ca88830eec1ae897f055a226a21bc689269d0eee00c8a0087731a1c6ee41e58e6a207a030c4f7159a1104010405fa70a0a14990402186ba1aea00cc1c70382008400c83b90e4e017a00cc98f0aca15ac2b7855d0fe20344524801900c211bc1dd81e480c303445248021021623fc1c5855100c206cc8328823091100860108a5885070e44944402180421a1c141868914cd0a0e03183972375008635980190aca008425281c1097243541c887c1086e263c0688a4909ee034452485510aca15ac2b7855d0fe2018c233846f0a621a9c411906100c2018c7c982830e0e299a25cc0630032459c076839303821acc1b783ad097210dc2b2856f0d4d12e688088ff154a299a252c1c100c60064017898f01a2292447f806109ee145c1c581b320ca208c0688a4911fe145c55285310972299a245d05705023fd21dcc01906470dbc3be41b58a2a06d2130c71d2221064e39387ec815313d4a44403d948230f44e840198152071c0688a49072e0064237803c8153071c00c846f01a229240e080a9075a0dc40c940a9803211bc0688a490152064e245851709ee021c9c384a48153006423780d114921c7401ec4f71196299c28a8531104a1dec9c7895a804f292c86d4019838e018c1dc801918863e6a00cc0a9077210342b5855d0c2a14f400c803d2069006629e81930772103c6e48fcf0ad6157430a872700320ee4013903d01d20c8c1308f668a7b071c06881e5149113be0098e42896f1d24374426184c2252222ec01328b90ebe1a883ae8873096c7a844378e3a017a01ec03d14bd0ef607680bf02910eee1dd83b910f6119422984510a3e03743078a4914be10e425b43af802609b2045c157017e068a03fc37526b1018e30d856b0aca001c0688a49086e11bc04580630c62117403f86d9075e121450d89ed09ee51ba1d7c0d1149207340cd8fcb210213bc50083af07060df44f543af9bd2299a03fca4900fe11f429e406381a22924085808b086e11bc2308063039a4954500835d0a6620b43a78a5905e2276a031c437000e018a115c36704be069a045c08b086e001c043822b08fa2862115c0d1149213dc0458437000e1b64287822b0e3a112c22e84610c5e11f4240908112f622d447780f31bf108ae28786d9086e11bc0688a49000e186c22e847d2102286c0cd8de9071e23ba045c43708de034452480070c3613dc115808b0a7a15ec2988823104a41843bd83bd034a055c1d78a11143e12142bb43bd86560d8c38489bf077a29022bdc0d10a2629222bbc1a5055a055c1d788be8a7b021c27b846f0aee286451785151bd21214298832b11ae38bc412408b80be1c741cb822b0aba1f0404593630a1a28e2115c05f045614b61cb852c8457034452484f7086e11bc30d856b0aca008400c80270c621174230857b0db20704054822b090a241c46e80e30a2e14c441188250ef61e949c7853d006609140239083257915ee21b861b0aee0704115c0d1149211bc0548485045515de0438a6e8aa3145428b89068a87004c1a8833f04d914f61dd896d2702238a296c371260d10de21b8007142e064e1dc8192886f0344524861b0ad6159408586310a5a10dc0038a1701a20ee420780a3039910de0e380d1149214b40858007086e286c25b88ef071e13dc6f44437877210dc207452d8776149408d8464886f065416e80d11492042c53388ff09ee0e3c990422b89ee14546f4853106560e3c412888d1c5e23c20f2c8cb08ea) (ReplayFast.packedGroup 6 0xce0898393048a0db474180572122053c882826905d2164c0e280d701be113c22686070b8213942a892cf096e15742d98deb082200cc2b5948b044d07160a7811304d20ba42c986430bea02fc1c986110b5a04dc0e281cb03c107160e58f4f1605044e02b9077072641d4122836d210609ac0fa81c50b92044c9db42d98c1e1cb20e2c36d048a09ac1c9805724de165c74190910b06459c03c802e829f091402b836d0726053c78493bd06a9053e02b8393220a09141b683ad009a13940e2905d03ee07a416c8355029e21bc36281911d6e387c25e8eee829f0e4c12281c520ba0db402b82d906aa02140a780dd259e07a417092470336013488284e5069a2ba4209854b0c5e089a1a6c245038a41741b6839300ae0b641aa808509b2053c2758451259e07dc026841502de0f8a0a7c393048a071482e836d00ae0b641aa819f260a053c0a29256844f0d3458b41c580ae17d40009077072609140e285570c1a053c14983af044e071c00d43af838a162c0cb8df2869b2f8c4ea8be0838b0e4c02b85f5000241d41b69091009a001a02bc39306da0eb41a686d90dba0d4436f801300760b941718057075e09ac2c981c50cf639cc3638611089a4f8a0e2c36d069a004c171839306a2015c1358e5f05ca0ebc2c981570c860eb401d86df0dba1b6436d8673095605a4272825b0e5a071429f87f121f624048318a6a8fe302642d9840c80af072c1b6834d00260b8c17286df06a21b7436c86db07260eb43f8805705320a4c12d86710e591fc61a6836d00260b9432182e30dbe1b6436d8393075a1cb496693c50ce212e43f880130dbe1b7411a941b042602623f8c1570db243ec5d247eb856a01dc36e8013075e079c172401b80360044071479b8f3606c23e7c13d216e48ea3e6c50101924c5a3e5c35d10fa22043bd878b284e069a211c24d08451f2624092108f8311dc29947b58c5e459a3d8c1e30e251eb628986ba8f5713dc56647a78a2e44923d1c2450f451e9612290cd0f470a4c84780d104d500ae015862086530d7419480208f43055c803479fa0ca14d23cec48323b51e5e3bd906925a241e43734795890603ea3c9c71b06ea1be23bbc5210a121c4c0f18714889313f40b084488edb20243c4476b8c52188c04c426784c6099c1aa47658b6a18f404c412f8b6a04ba3afc52322311d6637c84d109b21c4c84882aa89bb134426e470185d2372c9e946e386ee35648e690c10c0a02620f1c5b9218217b40f143cb8d3e2f6a02ec05d00620f2a35dc4f10a5d025e96880970e1d1aae28e86aa8d731de443686ad8e1e1fbc05f85f50b891aae1c7906520c2250c38480ed0c362e72353c51721a518de31b86c10d5911a629184270c4611a234dc6ad249a1a9a003c00715151a060038ef88bff001c3ac45e1800e51122edc007289d172e0038ebc8b93001c8d145c7800e50a22e1c007281517060038eb48b7f001c94045a9800e4aba2d2c00725f1168600392de8b3f001c858459b800e2dca0c5c0070315162600391508b0f001c5f24585800e2ef21e2c0070789160e003919e8b03001c626457d800e4eaa2bdc00725e90f1e00383c68af3001c95a4577800e4bf22b9c007221d15be0038f048ad7001c76e455d800e26722a8c0071d5514f60038e948a57001c6fd44ef800e396a274c0071d41139600387ac8557001c1554085800e021225bc0072245079e00381e6894b001c34d4489800e370223dc00721a11176003939288af001c99e4347800e4c8a17bc00722b1096e003914a841b001c88b41e3800e442204cc0070ae500b6003802c80eb13d428a84b680af013494c403b80ae096c03a8099002613a426f84d709ca390c744857d1d760bdc8bb883d0f32448470692391dda083494781e3007628348e5855c80af096c03a80991d3e004c721857d0dba1b6475d82f71bca45dc161820d107a42fc3cc805700b6126434185930ab90bde36e86db0d6621a42d0425b813201d417b8643068e004c2bc8e43041a3aec2d186811d760fd42df8e270026390c12d81e285ef3a247768e19000e004c721857d03b21b7c36e8599247215cc706859f0b7a44842d0868080eb026417b8075013216fc00982f704722f7a1a3ce711d110bde04c85bf1dee004c11a82f717be0d1c1a68195061e004c2df823508ba12941a6804b068e0c3c36e84d70db61394358855708ad11762df85a10b36012c29e85bf00261b7c19f86d9069a48e49e282e30aa23a2423d84b9088e11742ae917e88f71b6c5cb8ba7172a1a5424442f7868e0d3477b8099032a0c3c00985bf046a0bdc2528e1908f5129636d86c10d5511ee36d8be3068e0d34187884317890bde1a3834d0132065418780130b7e08d419f84d70db2139417284ad08f62f142958e8f1cf20bdc714447b9c320262106c20d1d11115e91583e281333b8422b809888b33a041678eac81331b6436e8ef708b213bc00986df06a20cfc23d856b0132162c13680131d12390c2ae8b95041b0b3c77640998dba1b7c2b580990ace177a04cc0070dba1b7c2b586d90ae616dc04c853d0ade14f436e86df0ad608342e4883709722e82106c6dd0dbe15ac5ef409986a248dc36c80130dbe13a419f84df041a02643088613276609aa04cc351068e0a54009833f04da2e6c04c84a48ad7001ca1e856a88f71b646cc8ef688b3))) (q (ReplayFast.packedGroup 6 0xe4c01286d707220dec00b802903ae24c44ca896f12e622641b082b1059208244c0817301c22e4c063816109710b261c8839312e60e5c2b3857103ae1aa4128899081d327844b2925b1371014e005839307220e5c1ca837b01d2014c4b28a6b137224044f0899504821b5c1b082b10f6e1e1c73f81c711a5014e029800b07260e441cb837b0daa152c16489bb12d2279c4cc836504820ac43db87870f4e071c46c42c98a96014c27a800b07260dec1648931038e2264a3d8e048593152c164800b07260e540ec831d262216b40e38cd48b5b0a141408f7c863b152c440878b1cfe1704440878b1cfe1b540058391063a071c452431d91021e2c73f887d00160dec1588e230639152e005839511f50b261d4800a80a703a4029809f00160e4c1c8839706f6254452889d3130e26b4526824105620d9436b87d10ef238140e388c081d3190c0298727002e009400583370df2143c0748029041205cc1c98391072e0dec20382c91376279c4cc8a31147a0d84158824125da033c0b087791b6e1f42164c029002e05cc164896f05421702164c3610dae0b244c089cd143a09046dd42c986c21b5c0eb854b12e6272412092ed019e05843bc82c91e71152e1b086d703ae0ac424e897d264e058406784b98ef24fbc79c449d85620d8436b82410fa21de4993440780160e4c1cb839512d224d4470893112964c9c3bc90651cfe0c760e3889480a7159c2af81d903ae014c8dc890880a7152c2b8800b072e0e442b386a914aa0e541cb83910726190c029840714c6276428a81d7136609463458361063a45941288fc2880f294447a89d3130e26b41b0851d04824592005c00b12ae071c2af86d90ada005c01280e10c2612e2005c1db03ba002c1b8849c8757101c259400b92ae096400581db003e07741aa85ad008d002e1d5800a887314bc85d870e8017096400585ad03ae097c21c45ad802e00940a080e0893b0d540e385ac8017002c24e45e182120a4a2e0c1c7113912762e08947093917060ec81d7046612760e3888e80170004848800b04b350f4490400b924217041b6835703ae002c0988fcf04b2072c0e085e08017005c012811f01c207640ee81d7014e12740e58195032e002c04984771425002e0ec81d71f9e3d4c7ac8f4100163cf22e0c017004a047c070836d06ae07640ee81d708de17040ca8197093a072c0e0867b1e9a3d547ad8f4500163cfa33dc0c70bc325944a8876311c117062b6855f0c25002e166800a8b5b005c00f802501c2011a2a8c1db03ba0dbca31925f06a9152e4d98a550c96296a29bc60f06ee518a275c3e1095d12de1528956895707640ee918a88a30284a1e444d870207640ee889d0636229428d81b102ea0c3c18a839d0d0e364446c409f8396027c52d89fd0392231c4d982a5054624841b281d903ba075ca1e819512ae262c8b889d908870c6c66692c888231dec83486ac875f02740cc434587020e0c48242e18bb21b3204fc725039214240e1809f136615b42b3855f002e00a42b88345128a1e7445c85e111620b840b988bd02c20f047cf434d802e009407084051dcd0d164d987250386027c0e48017005200944a280e305c205cc51380c91e76058451a42e18ada157c00192c106ee1852097c37704d5027e4d987250a12027c097833700061be4479864303fb123c224412f839623b418d88eb11be07740ec8311061e06540ec81d704720ebc361932c813f26cc39281fd0392072c1a2852107961c4c487809f069a0c6c45290c5218e25ca04fc7250796072c2af81d9002e075c3c3877b05c219ac04f93f9237e065c097434583fa07244d98725002e076c0eb8025068a10141bb80e304d50f8e0ba93da868b0d140e581d903b60f8c208851d071e113449f89c306c6031c221877920ca41849ed89431cfe0bec076940512ed113618d89d88887005c17081a102ae027a208ca090636279a1f1c345039607640ee830f06220654a2883af8e4a14242b6855f03b2075c11c86c30dea251430a4345839607640ee81d7115a0c6c452849d111d07f6392850923b607243928337000615c401484970a1243041a286d90ada157c00b81db03ae009429b84ed0886038c0fe434d9c22270a170c2e106364c9c4e642e1a64e27ca04fc7250a124b0433584b30da212c404f883485b7241429a8a5085af1cd486042a98636458a113c4ef21f1053e18d82d68227026c0f58232810b083c87840579e8e2aa2019c277074a093c01993bd00ae0e4c882824506da0d2c72f84e5075a053c17382e303d24b6404292cf03ae01dc8b08227276218bc1a5819b06da044c5918bcf1c221a343c38bfb1b0a1c9c5fe4113a2c2066c08986951625089e0008dad1e023b241fc85a323e620fc15441138c3645e44ea81750fca2f3433285828067015c1c9824506da424483a8113044e0e4c1b683ad029e044c13482e90dda0914741859300ae41d40198529038a0b6c88284e501be4a1417090770c221cb49e4910085c3164c1c9836d075a1bb436386111be6158474642db816e09a417485930dda09142f6879127ee17020e2c299096e0a4a019c113029e0e4c1b683ad0066071413491de838b0e4c019811300ae41dc83a824520ba1fa416d804f2116071c0e2403382260e4c02b907506da42441228033044f41740fb804f000d07168af801b276d) (q (ReplayFast.packedGroup 6 0x16542c581e70bea1b6c9cd855f043615b430d85671056016c044835905a6055c0c883130d0e06842a28bfc83430e0428e870b10fa1dec0d040898a8a2f0202dc6db049e09dc02d8bc3178227545dc405b8026047c1f68141028a0a9c3d787b30f320c5c02d83a9075e3f3c1fd80888adb0e6419c82bb057a115c3d2456787320914149821b0db20ddc2b38457033a4f9a2b3c3770db20e6412293bd21ee1e922afc3730fd51556190811c89170e641a482bd03890d561ac835484cf004c1334459870e122a1f6c45907d910de28a84368aa3066c9364537873249e225ac0131bbd12ae009922683bb07743b24451872243c2100c3750401113e287949687971c7c1e544438c0e39421f6c0131c710ebe0098d8a8753004c723437b8b7a3a921aac31b0fbd0c761b18d0885b70e8496242c986964a5a13cc39d0b0d005e00b894e84b3162ca0b4251873a15da0edc371072e076638e87b104c1075e38c8002826f14cc881949482672f5c1528ba0825748ec6e5813c823b12d429740538576060c8b840258e361dda00fc3770c1e4c32005c9570ada159c0ec81db03ba075c012801f06de518c13585f5000204ac029800b027218c41d4813304a204dc08e42518b5a3e5413f8ff28267071c44c412b83b6077436d839706a9014e52d81db03ae0dbc13580bf28c617d42a2401f804a255c0ed81d70266518c137905d06ae0ddc4fe89b3017e014c12882a306fe04ac06e801f05b602fc0ec81d70daa1c3c3bc878310ee41bc16382cf0fa209e413d81371eed04ae02981d711a623042218503114a4c5c09583211199094602981d7132a261c22185030e1e25cc3c1812b10ee206c4c84133804a255c0ed81d713fa0b2419b826b0266002c128814104b10946128889885b7114449542c98bea00040ed81dd027204ce099898b04a30a8c46341398db2353a099c1d7075e0dcc4d984ab14b5038e0648544804b00944fe827712ae15b42af81db03ae038c1b786d90a8600ec13583ed0c2210ac22781d903ae094409c8e3102663982128ce3d02663a5a012c02512ad03861d08354804b03841648551004a076c0ec83990526075c228892b06ee00a609b826a804b0e940ee81d70aaa00a418f802508a224941b982e50cda24aa014c31d06ba00a405082510a6e0b6c1bd890084a315b42af81db03ae094405f826f04d60ddc3084251863a072400f402983b6075c49583770a6e09ac128891a804b1144487401f802e007c0148025262e06ec27b8a208aab1144489455183ae038437083af06e626cc255c4430dc212aa070c3a501c2296c0eb86131366110c255c0530ace157c0ec81d7124229144ec812b2371110e1ae844288f315c476b444d9b36250a1d7c56d0abe076c0eb826b08f2518a1a6c2b120e5094605f81bb8a024c5a071c3930aa1002e071811f0db209441bb800b212215443b4400b823e06ec1d4834d001506ee1d7839f03750ebe0719138837727f4151898a823b007c01281bb023904be1b182ac81c7047c071834d025d038e08f872901c3005c012812f01c214dc071412f83b6075c005812f01c1002e0ed81d706e209ac005434586ba14040d242db80a62932143c64f0c8e1552095c1d903ba04ac34f839d062104ae33e84f71366014c1ae83450a265074143890505b60e9c8fa8787104a24bc0d9853108a204ac22642db920a144c1a284f706ba075c3ed87dd0fc241943bd90690fb20b6c0d990591a1214c40ba80ed02ae11bc1d74287936619f41a2941d0a261b541ae81d903b607740eb94730e121a1c35487db0fba41943bd906923ea41643878d0928121fbc16580bf0fa2095c188831509563eec19b817504d60a1c29a8b248d535074a39868706ba07641d391f5062a1e1c0ba853511f519f60ec81dd0fe5027e05f90e280a7014c04f467b999a1e1a309c3730c25027e49085670abe07640eb91b880a7296c04f861306e60724029461383ba075c2f0d2dd05c917060b782e28ae31f6c83290610729152e27d864910c912e627a843586be0c8421a881a896f42e4a16431d86fa0dfc18e82c912e512769bb83a6891705f4989440786ba0dea1cac94327964c421bdc51709ee0e9c98b87db0fc202fc83287d9036614c4076846f02910c761c0837d11d50b260ec81db073e178213ec5150e11094608f800b01c105ce32b802081d3002c22880e193fa014e25b88c6801707740eb800b066e014c17180e100160e4c0e3890d12120a8444740e1832e50f2054d0610fa209f4384405380160e444ec80e10dc2014c005839307220e5c2b685670abe15c431880a90d5219f4531898b03b2122c3458a5481530384029800b06f6027c0748957015226ca074c00b0726262a054c2b106ca1b542b685670abe15c412087d710ee02a476340e180160e54070839311ca2384474824106c20e4447588df06f60ac41cb89050dae114444581cb11ea1e049c740e180160e4c1cb80e112d22664497845105422362070c00b038e14741c8839706f6159c2b881d701c203a435481cb02e60b2418e8e7f119a094444a431d85621b5c3c3878b1c4622044af92f112a103a628e81c701c2002c1c8817301d20b2649d82a1114905ce49a82a1113903a60e386d700160dec15880e90f0e39fc46988950412127445e40e980160e441bd80e91c46082420340e18016) (ReplayFast.packedGroup 6 0xaf63c085170ff613dc3b2878d101627a415e820113790af61b1880f07220dc43c085170ff613dc3c6852f271a0ccc4058823104a25ac9d2877b01da03cc3f881a713360af405f87a322cd203e3c087fb09ee1e3440581c711b5202e38e8ef48ff71e0427b83b7076a1b5c28a92628ff3190ca4f475f86da527a37ac50d01d21bd20d0c3970a461d7c1e381a10e251fde24091d088130edc1da84088fe3146c1db83b320ca20340d892e3097d1fae1db84488fcb143437c86f5067218243018489044e456c2b847df86ba05f428d879a8fa7108471547b38c161bf2326c3d707b216b432692a88f23148c3c847b188fa39ba3d6c4710a611e963ad85308f331c340f147958f0e38423c8c7370e251e361db83b50a2e498a3c0c125148d1dae51f87638a260ec41db84f10d7614e43b188250d6e51023b1c3b7076a14bc3b18823065e1f5225bc4f5096e206a326c64d04051da6321908a8ec70edc1da811d0666498a326c4930a55076629181d883b7148c0ed461380964cca29cc3b707664ea485e87ac898b1c6c8634125839604944ff4409a5a2140c9224125881228543b1864d145225143b4847f0ed6131424c851b0a7229742818124898b1dac35984c501f6184c53247778d561ae2040c00d001200140b187710eaa0202201c679211504961af86d507620edc1d983b50702146c09287fb0faa1eec3fc87790f0e100c387812103651dae52b876b14ca1b5c3268a29076e0ed43bb872514ba070c47e85030a3a1f5435c47778c9a2514514476b8c9a28a4328c71f128919362048a150ed211cc3b544c594ae28dc2628a5c8893193422445ff879e17fc3218e0b24d217d4328911a881310243b1c1c311f9102620487950ec51dae1d883b5238e1404494476394ca1d8c204876b0e4a184c52b47638ec628a23b5c4090a121e723b1c4090a121e7420487250ec6147436b83b7076a14043dd887d039252544674769839223223b1c4090a121e7439486d70a3a0edc1da85010faa1de48e389fe899f0d7c76b4125876e0ed4267878d0f0606cc09281a68e8f055c27dc0a3033113161d883b70c9213ec8998746890f148438f85408813121c28d84090ec60edc1d983b51d721eea204c1cb0392146c1db83b3076a1e1c4078e11098212fc0ba86870812278c45389c50daa140c1c084cf03661e0c091946488131e1c20484c5014e1764367853f08291316281892c8813072420488d5224a265c9b8892c88130edc1da86d5099e1f4c3c18875098a10249698198898b4d44366440987620ecc2049008890f146c1db83b3076a131453486d50ed227743b58787101e130425f81750d0e1ddc26787830392233c89292e125a21c3c4c98a2d02ae02fc9388487275a26dc9938a3a8eef140c534476b94d21b5428186468ed3146c3b2c3b7076605f426088150f1a3842262c3b7098a1d06346838702fa2462262c4c50a360edc1d983b513c61b540e589c50a061d943dd87d3097e1f7443a8740898b146c1db83b30ed21b5c34484bf101e131432347698a360edc1d983b50ec61da436a87bb0fa61f744078875098212fc0ba81cb0d0e206c3a08a0b13420e7494447698ec629b41ce85210a360edc1d981c9039623545028765097e1a1c38b82a30c5e265a3b2c3b3101e3ae432347638a062972262c4c5102652523a0c35f07025282371c39d00491b7e1b6914e8d8f0ad49d8847b251106f627781bc8d8b0e6410782950d5b0d2467d46a9a0ca418422643e9856a0fa2340c5c30cfb42ec09741b589fe06d2323c3b5076e1eea309c689154a03b4308c47f21ad14e638d85390c2235b229cc53906ba0e0438d86110c8e3b5c3ed90650c25191e190831f19c6080468946118a720e043088613836603b433f44c5898e131434484be8c230e0c3c58881263517fe28590fb20de055c43a9287116517be28486fc8bb70e649b745c78a2a145c5bf45c389e606d20ecc39706e2143c0ec45bf8682424a13fc51f08fe48220a1c143008a457a103c27f00ce081a2b3c5930bde0262005c00b0acd0226005808883b3002c0ec41db8016076a113c00b044d16b6005876a83c7002c0f145a980161b8a012c00b004901de0058076865b002c19640db8016036a043c00b010d001e00580068b4b002c34045a1801617fa2cfc00b0bb5166e00585c68b13002c2e14587801616fa2c2c00b0b51160e00585a48b03002c2d0457d8016167a2bdc00b0b35062e005818a8af3002c2c44279801609e22bbc00b0b090f1600583c486f7002c1bd45738016160a2b8c00b0b0115be005857c8adb002c2bd43c780160f1a2b5c00b0af1094600582508abf002c2b9452b801615ba277c00b0ad51296005852a8913002c27742ab80160aaa23dc00b09491176005848888af002c23d43478016117212dc00b08ad0836005834681d3002c106409980160262016c00b005900fe01f825a80172484074824f0015150e27a90c91b99137e97f949488b707b46f743ed8422046414b43af855a35921d4c50f0df90cfe392924a862f052c0328738854f0194056874084b7052c22d41e78922080a0d0c0f9273d02260ce84572779016e1cc939b067e1b743d290cd048a0a4c2a181e70bea157c2b3882b00b602fc26f808905a606440de85451641016e19f83990dba1e9405f85430dbe4334122829304b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16d420a489d85462ec244dc38306fa2d7a265c4cb0d7504ee09d86cc877713dc1dd489996c64c9c5a448979a5e4c9c664489599ca4c9c6b74891904a20b43a7863c9117222c57f488f960a219c69c488da64e2b02445cac928422c3a443c0eb07465062442c42108c62a4c2d647b386ee19a43d94037863600da42ec85d01ae00b2070c6db048a0382434c38129250bfe28b82fe90cf0a8c65348018a521cdc802431990020c62432c4751a41218e1c1882322a620b218cc2b50631218630686070131217642e802c90bf19b484545d383ea0baa2e6c5cd0ba602620dec39f0379217617b922e90b70a8c64a485783d202449ba4853854632aa428c35919a1213e1518ca890970aec09c4849a416487a423d39119e1210e1518b408e071a1c38182969083042c98a82e8907f07a4841826f0dda3b7a074c62701d118fe107863e907b4e8c927483ba582500c301847a906711ec36548318e4a2512417c21d0a7920a61bb80029043473415547f3a176170a2a8c2ab2935088615a855124aa061c1cd82210fe5080e29183a303361b6424b820301be035c24985790ad5206e2af829887671c641d948198c16181404c48178cda37da32bc6570881205628187cb1b21048e28b84f5071e51ec3878131024651a231ec35f23ea3b5a183c3070c7a4f0a0dad2e1217606d2409c363034d203e2ad9220901716648c047fd8d96153436847fb8bea46d23f8c18711221a7c9b84317862e473a3f5c4b30c9b1b6c29381e70c991f860c8856a8d6b1ee435a47a78d2e1ad23d1c77b29011e3623b93888d8f0dcc0cd82b5030e0e6c92a916f0b361b1a3c4d1ab271d1e062d68e628eeb0da41da4771a65e4b823a8c5170ea21e9a3b5c5a70c6a1d9631088510e7919662bf865910ba1a6a3b1c6dd21ed1d760f4905c8e8f1de48e3474583ee026218bc8490e7900160028316854f00141534287800a0a1a04bc005012d003e002800e8e73001439c473d800a1ff235ac00510311a6e00288168d2f00143a24655800a1cf2329c53f2035191e38f90c68173186c05c46399d061a6a2f0c46f0bfd0eee1dd812302624f7a2d2d09b1049153e15a8d8480d7083c03580ed20cd0c063c387890f6e1f1c180454986ee00921e3c523078d14e638c91cd078d125e287908b0842183c2768639236a4844254859921d6005424b43c78e261a641e344c186e607a415a85e088134b6c17243b7880a09d484543b5a60642e435d43b38c0216a21d8c6b51bdd0d5e0fb82e48687208c40142fd871e1b5c832906105fa1f42199c2b519f50cbe1af92f320b60bc20e7c5030ef221b411587ee82ff14041c781bb15de5192092c343236d02063c3887d1b224f6c006c68702ea0a0a002c005039e295a002c7810a2604942a48005039e191c32983a30f221a1c3c084f7076e0ecc2978823101a4ea2002c409000a1524329800d14524f34845898d053e2562006c4090f02144c329878109ee14bc412877b238e1d72004c0bf262d0016321878109ee0edc1d883570a5e209440384a1076a498c197877b034a20b43a78823101a0ccc040800d001200141d984090882503c0b1876f0eea05fc26044098c8e27fa0e7c54908121a1c0e787810a7228da204c6530f0213dc414871914ba1b542a783578a261e020e7c409039e297434b86530c8e1c640eb92730b4a207c1ab89cb13de33444d341cf8f02144c3c084f7076e0ed43a387d5065e1d8c412877b039e0ab432a47638f0213dc329853108ea1d760df88c88cab195432947478ca61e0427b87791046073c29884750ca910263c084f7076e0ed436a836b081228a428987d50d6f1de4411886d0e1e499429844098f02144c1b586d50f0213dc1db83b50faa10243bc882310da055c387853120de1ba405f846f0c8617d48f046978fc21f6450787808cab06fc46a4653810223f2323c081038223f2040c78109ee02043c64553814205222a7c647104a21c2040c6d5010229722a4c7fb14c913360508198857b05d43a341cf8cd614343c084f70e32075c960833706ae06940ab84b30962165426d87130e2a17b41554081857a12643c084f70f1a0cbc28b852f104a1dec0d383332706208c40693a501021b843fd8553000a0edc2a7854907661d949d4869710be218c42d875d0ca613340918927039e1e8c46744cd8cd63baa15ec78109ee1e3419785170a5e20943bd81a5100e208c40680810dc21fec2a983b70a9e0ecc3b293a90d2e217c3b8885b057a4c9c51f8a3b099a273a15ec78109ee154c1d8800d000a0edc2a481630caa1282040c081057a1adc3c084f70f1a0cbc28b852f104a1dec0d2815706664e0c0ba882d0e9e201c411880d076e0ecc3b293a90d0e1d8c4fa89cf281e0e7494489a88ec71e0427b83b1076e1d8c3f584a1138a268432183e88d6f1e043fd876b14150af63c08517010213dc3c68ef506664e0c0ba852f104620341db83b30e3a1d949d486870ff628fc4f487eb050626f2040c2bd09321e0428b84f7076e0ecc3b2942d0f1a208c412882d06660cbc406877b0e9e4e949d481a5034e1fc44e283a7281e1adc4cf8123122a020433c88a7014236aa3f8c2bd0f0213dc3c68333065e50b4416874f104a1dec0d29383034e4e9424c82010fe2503c4ff47f1801a00141d981630ee2048c3aa8911039e227c3d1c0a11b2d) (ReplayFast.packedGroup 6 0x38443ef867b06362fb40f48cd88a7314e46b3942119b20dcc1f3854f11fd14e634f83ed8a460e7438b86230c5215f492e86cd0aee17545f643b3876634d43698c3087671b943e38d75218e140439987c71c92341c1d986d31ae50ece62c8b311cd61e14708429b83d222fa062c24726a9022e04580c5037e0a6c1f68d7505ef47341bb86010a720ecc1a0855922160bdc37b455989a6181440c86f3104219021f6c1bf1ae22e046838459060a359c40f8cd8853731545c0829b1a0d06ee62a829f193d031604580c5229a35d2062c08b018a0ddc6b88d7504a2155c2ac92eb0b0e33640bd8d66818b31546ba90c70f51022e04587191ae9022e0df80c503760fb45b28d3319d6140470883050f0e33043bd8bd506ee022a1f6c0c51ae206fc5c086551a0d06ee0df81bb16ca30c4675829ba65237420ddc735037e1d543e391010c5e04341d08e9103761bbc83d837505360a649cb83ed04260d2431b825d05ce059401647558ee61d540678c568ee7033c6184755819e2cc46108655863e1f7a062c883018a35c439a8d3117da4d140df865506ba232c3bd87dd0eaa0c8466c47559dae0e9c1bf8b3e8cab247415a824923f5031639a8883018a34c20bdc48f089103161bb81bf06ba35c45c0851b018a05d40c8879b064233644208bec818b06fc6b89345019a0d743b980c517da06fc5c0851b14860dfc1ae80bf06ee093c1ce80a1107e33641908ed70f361f6c3ee817b02f241943bd86551c6e4c9c3aa87af1ace0174601827b0a1a363c79187d10f32237a3b9c0bf023e32844c28b3f0ee60c84636883f175d1dce28d83811dae1e6c3ed817920ca0a9c71b41d58ee6058a0e9c1d303aa1f42441c7350f8e24845f647c798aa1ea664f829f1a61192e325836509bd07d60fa802c801f1ea40074073870601cc98d435589f20d52012c375004915de34f85768f7b46ac89243038a0a12c2147c7bd099d0816830906514960e541478466807b14741c0868b063e2a949a780ed10fe220c14b87c70e9e081401e83028f2f0dac3cb447986d64c0c23c886c8e8707a484188b125b6042a385c6a90ef11a4e01087db08f3418494843558dae123c97d931a850f0a1438540b386be09dc18d885108f21f6c102906505fa0d544a180b30d261d0c143494981da4a7a045c83f011621024a3c31b0fbd232e28094648caf1a2c32b484b8ae6119a139d2b104e508d63768e571031085e1228399109505060f48217267208d40a085b52436420a459c37303d2420c91688b30692232a04bc14b012d25063258321093924fe1c1941d262218f43c3947e927703240bf4937914a2ada49ac4f51cd524ce331867504f119662f386588d371b5c1c6946b0fae1a3c348869a818f2b3c0638c1c9263092c016492fa18e31ba496c2a3160d24ae14f8b3291b30e74494468591b21a12494c3771251013e02784e492530ad48b7891c924f2e2c7608ca886330ad418c49258ce60bb2491c39700d61df2490c10d041e0a6a48fd0b51ad507ce0f985708eb30dcc36d87190cda1fb48e686050eb1247615a839d12390c66834877b1d51062e0f486db06e6384c123839d056a066c8b781f703ea12240c58e630632088a48ecdd7068e1a9410b90f09223182c37686050af623a692e82788737092c4884139856a0e6c0cd8139048e0dcc8b788e892370d2419d82e68d371ea434d4919848a14da48bcdd11541245630d90ce8e07083c381830891d319b48b584e108f6062c94444a58d2a1a246774255839e0d7c8ab82fd04aa1fba1a9c4a506a601da20bc8e905e101fe393807e87ab0f5420b4913a92205740ac82a68c4f189c04c49118732453a487c101121b04140164909866e426a483d0dd0d6d2416086800a8d6f0dac27986b6920711d455d490182ea529247fc175255513265c584c9166523f62dd908c80fb052403e825a91f719b436542f78cba02620fcc25b103209c4137824905ee07e404c48f588e2352a46dcdd1155122f623a8b0880ab015445e48bb884222ea1f5c3eb16091f7e1c387de91b3236c08f88d890431c64410464d8336193231fc3990c7d23ce1b993488a73148c29c46df87221b7a0f3c6dd03cd226e1c0889a91e309144154085873202123acc7190eb112761ae849c8f370e043cd407786e601da477c37f06fa31e2476c37f07060e045a248eb86fe0e045a048e9a0b64bc2473c6a91045239627b835d0239238e1ba83470df123866e88c388f4f41bc31a870f0fde033406285f70bf21e9a46fc2af06251dce3b9800e91bb096c84148db99160a8461948d98b5e235e1528c0491ab4efc0d347518ea229fa463c001118e4ef2469c8250f4741a43d148cf86d60ed2466ca83272229da3d1d3190f451d469938a748d4f42dc6da826c825b3ccc0968f6e8c631d44a4786a68bdb17b42d986309197164c17548c987221d8a078c0f101de1a5a15fc2450bca293c10982bf0abd231e2fa8a7a918741fc14148c1882a103c2c7886e917f042c84148bda3ca48e437e484183d2210245dc47d10c239ba15fc2bf0131177e3f78b8a8ac7158c2ef48b9a0ca22d6411887091674b9c13748b183d23b7c84144eb8cde13aa034d1eb00d1049e79981271f1d22b6138859704d522a63b18860914f15cc01748a588ea325229dc4f70a750bd617a888091430df41bf8ab2913f)) (q (ReplayFast.packedGroup 6 0x1e662898ae5119e2b7a3c2c1c10d091e0638787ef017e1fea3acc69f0ab11b260df86c88eab30f467646c982721b240e08d3d09ee0e343888d388e03145427b938d272230d2364c1c1027234f434286c709ee33b434a946a8d3741a43bd836b0e1e4b4437480bf02ae17d4380469386e6153a2d7c475271105361c686d704820d9c27b8a0f264251ac03a8823104a20b430e86950bf61f443bd84330d3605340d24139837e04e22a5c31f0a95125e3bd90690ea905a61b9869282a749040b4815323d9062e0c5926086330a7c62e4247848e48ba09cc5af06322ac43648bff0eb204e463a85270db2066c27b835d141e20943bd82ad28ca31a405f8496827316bc09c831918e21dce34484f705191d662d78139063231c45588c7309ea0d7c6c48c750a2650b41da882518d61dec8348935281217d432182ad20b251946348157017e19349e946c98b5e1b2418cc5af06322aea3aac22b12690c662d781390632235c433819b0a4a1d541d186d909ee283c412882d0ef61d3c8e39465088202fc24b8c7912522eb23aac3a50a520b5c27b942d10462094830877b086e471c64c4675a70e471a16bc50f0c1e0b5a18cc5af02721d5433a837303360c641d183a50a521cdc07586290f2218e450788250ef641640ab834906e6361408581e917650c663ac8373141e208c412882d20c21d3c21b8441195e2ed464081e906311d661528c071b1230223aac139194e16be15185af158d152e346854a8b5f0a8c2d781390cea144c27b819b0a5e208c41690610e9e2c1421b8a97161211041d1892915a51c46344944c8deb43b43f082e88b5f24b427b85af06e6234ca1646f1a71e318233dc6c10f0104e633d86750dea1c44558885f02720d8427b8ab711422acc55f89030de11c4633d86750dea2b1c09c836109ee0dfc5698b090def1a54a2646f58cea19ec1518c6f10be04e41b088a509ee523463d8cab0de31a542ba46ad98ca4e3c587467b8d5a19ec63741318ef604c4a3246c9854a2ac233dc6c906e619ec65446ef904a283a364c8d715751ab635682a3158d1ab633a8373054619ec58346938ce6427ca4f86d10d960ae4929467b91a6283a33ac3a50d090d861d18758850f147436b838b04820d846e8877920ca41843e893db12860abc0ba83130d0e0a1a32ed129236d190628186d5039e0f24a0393168c1343d40f388608bbb0e7434f85c18306499a03cc07908cd005619c815480230054008818e81131b640059077020a0222139d43904e504260c4818304b5008e084855d038e008a2dac00524fd157606e860f0a1e1f22226c87d0f0e1132228c09523c90d36080939685770aec0b3931e821304240e38d30865f0ad4a2d85dd238616d422841f98d423bfa084c55d0212341c2e092931ae906ee18d834c821306ec1978d5702122e040dd85c11aea07e45f645c183760cbc23c8d56844f17043f286030c12198c2b882268abb06fc5c04109821214942a8445387b2114a16bc375293a0b5a211c50f056a108ca3a89530aba0212211c375074219dc21145c19c361f9437a86750c56089a2d9c71927f6075c33592c106720cdc88386030556026438885b30d91113e2ae82510de2113a2cfc14b02be0a9a2c9d3fb10751546240867e884719942a8857121e2108c10e83468aa3143c3cc8423091111e6291810d08f10f161d0871927f615441e283390b2615c421180988b271c6432e91068aa3158431585508abb180c30484888a6f1be4860859304a1113e227893311d111e631787f6865f0e942158022835b4d5c88681ac819f0d0405cc34905720712059c1bf1695008e6ab80231a61022e083802c804706fc5c0808b004602e4067824f048a290c6b98bed06be13fc31d8d0702fe455c05f86e920de420c2fb80b319b105061d9816511e5033e6b986d318a902e604586ff00461ccc3e380b917da14046b98c9f1b421c2c8c48e6b0e1e4b4432185f5087602fc0ab82ed237e09bc66c90b705a23fea05ccbed0a3a14046b98c9f1ae210d4197847919b2341c6b3837303d20ad42e040239a62008c5f6403d8cda20ca011c1bf011602840a080b912322e04683851d0a020d7401e802319b20c6c19484090f3500f628e803d1ae1008e336885707660bb4011853881730e0c0df8c551702033c28e8501290e1de483293db036605d4076934d02fe341a01ec03d063e02e20fcc6ad0a6d05060df808b02821f1c5c08c9f27fe480c40b8cd90e160ddc1a2932702ae359c286866b222612c42488818824b0d24092414181421f1c64f8d710d260f3418f8cd91a0e4ce40a0821506ee07a415a8dd705c619940b281f883db17540f6823c89cb0ddc122826d211e0e8436d910503ee139431586250aba13642cf42f78e320bda1abc2b506ee1a94244834706ad18fe28686fd1266092612491fe8c030e743e245db811a00b20f9c69f24320284184820f21ca08cc31f85db020207cc01643b3848a0eca2bbd16f0d4a0d1a2acc39d21e24a2447e87168a7305940b5802c881305d494643b390ae2372045cd31037e022c1d98d750a0206fc9a28539170223ac64f84091a0e35cc36a835d0a3638440be8787294e1dec0ab88cb017e2fb44598cd905620c6c18044099ae645341288d71086a33641b982b503ee10249d84539a68a06fc39b8b8111d635cc28d85391a0e) (q (ReplayFast.packedGroup 6 0x19842b9851308ce11bc090853080bb07042b34007800e07041cf819b0a52005c08d82dd24861ccc085921700ba15cc33091eb05d2246c8f784b50525042e16e84212486149408d839f033604ac93b834906760d44085891b27620b7c435862d25590486412877b1046418441d938f174e30f45cb40fd9a0630f46b7401785ba065408d8007038206ac13b801680bb149408d92a8802f144c2948731002e3e3c799812101fa017200bc4f70a5e20943bd8841104d001e36c8375000e0ad40c391871c2645c4125821d0a720b9a003c0170cda1cf48f782dd248615e41ff9217000e4832430cd27187a339a39ec0170cda0dd41cf811b05ba06040c284e08acf144c27b85670a5d1bce4708d268b9730f421b8ad48acf20b43a788250ef6208c830883b271e097225dc4f1141e123c903441f922e2b7212ecb99172e11045d141b995364bc4546401786ea1b640e0839f0a521cd440f8017083e039c08d82dd241a15e48f7825d0cee19941a48573053a084c2e585670de606e220fc81f06ea1b64430401786ea0e7c294811b05ba14949219277030206140ca83490496093408584e1005a4ec400b8dcb0cca15cc14b84670b6e4aa46df40c78192031a05ac52f10464194412838f264251344a193db0866179c2d3868f09761cf493180b5083d0ee60ba83b891bb2a1c9bf8b3891af4a4c69e48d39106306a467c2130131109627b938b034503561258101084a035405e48bf971a2d6c9c88b88916310843d8482188fa1052047c08f12a91fb6907882481d719c407546c18e321fb2075c6c10ae203aa3b3c3f720410b7e33082df116103f63b380fc8d8319c433086c1104122ce0f8857089c34edc452834909c122c6870853c914b24c49db48618a1e1be443082dc91070d9c27b81a490c310840dc45d18ba2175c04c41b9833606e2420c8250ef6208c83084f726fe1c3c6138c3d18c920fe1a482b90ae20a5241dca8d187a2a6a173c39f033646a41a382e68477084c2e8823a907332147314833843a4762413c70f290e2ab2410c5711cc5205e109906a8efb0db43be4453848a0dcc75741038a522a2206dc50b0842041c08180db08a600b23fdc6db0a4647a23d7c3690f5d1fde2ec823c8fbf31943ef8c628f471b4c6e887a315f91f969c58dd080af10ac02b877b20d237443f78aac85430a8459947df919e314a3e3c0970361176e04a85da8b8f42a49c685150b8e19245c747c58a2a2a049c68b328f5f2e241da8b7a8f532bdc57a83b515e104e61b581388f4742ec35d477595421dd456f47998a2a2e323c2c4f509e22df2364c86d10ea41943a681b108124b42318c37311a504e628b938302724e920afc0cd02be068a2e9c92b16cd166e35d8d2a86c30064637403d8a2e15b435d4019801a049c00c8361168232ac01e836d0ba6153c040403d89ee00f45a0838f25264e0ca2681750d0e0a0c63f872711f500f627b859b168a32bc3938193044247343028c99038e00f445e8abf190205f4318459b8d922d040e3836d0b36301237ac903126d1b260e38b41157632a427b851700fe088426884d5114a4e242988c090d1b4e04411436180320034105c7210415006600c868d0ad60d8409380190d1a2d1428a855886c3003400c812706c115661b985588d1b006464584f5141e20943bd9069126a08ac60243619682322c1c084f506c2199ea2483e68adb13dc1c0851710462094832877b0ad9174e9498c7a8adb14d40d9856d20b1167e4118a0e8033049c0068b41003232a22b6c59f28c9006664584f70702283c1b08825088a1dec00c4361a70605f463d400d86c2071c00683610ada13d4a16882506da1e8a2cdc3690a2e13d436a852f271a20943bd90691b0a069c37482af056a095c55983870f6d15b60938b410a2e30149c68aba86c30d84653456b86e6145c2acc4f511a614ba1b0c127001a2d0428b84f51312322c1c0835f06860ed48328535036604e604b877b104a200a04bc065012e0692006c12702722d04654852d06c232b494984f7071e513463e800d27050d86296851709ee14bc4119061292a32aa0eac03903a904e60938b410272322c1c084f7141e4e0c41281750ef62ec482c80a1251908e629185588273322c1dd8aba824f049c09c81c119150886287807e824f049c09c81c11985062e289938d1825049e0df81c10f0a04e43648ae1044214a411c86b3024e2f5c40f816f06e62102093c16f03160dcc89e83a30f221cdc73e80eb024e16b429582b90cce174a11cc221047234e20c5c373031508e689e816f06e6149c84f8673228243b415c94790a5616b4236422187461b6c0cd836104721e64507822106c208e4565868d10721e6456f848f0a260e8c4118827101a1d2c2b684c30b3605d42b58a8e84730d841d186db033614a43d782210a520d8427b942d10461ebc413874b101a0e8c41c82390b3613dca1688270e96208c4068ced1a561a346ee8bd702ea15aa11cc3a30a52088c8d8856d030233a43468bd303d21bd43d482388f5f1acc39b83a303360dcc359879101d618a431c8349024e166c83f4127a362049a110c929044115ae0f488f30dea15ac321809b26d641aa1b0c3611a7115b61b983a3044605d40c081911bba1a1c731856d0dea0b9c0fb82b90b590d861b094590a2614bc412836122ea34ea3d4c64326d5) (ReplayFast.packedGroup 6 0x1dec219856d012d0d4610f80c31552071c61942fd98ba087e10f84f7000e0bf41b48351104a2b345c64369800e087c17e80c31502001c369847916e90bf610f80071715003e28b852f104a208c9c193a508661f44032800e843f0da427b80c3160e35ac0e385170a5e20943bd9487019651dc411906504ee056c17e8387043e0eb21c3c5170a5e20b43a7882320ca4e1429a80ed02ea35f45fb8441269a344217ec5170a5e20943bd948706ce208c1c382531b023cdc17e8d10875b35045018016870f145c29788250ef637444119065070e14d40ba83e71c2234421c3c1c708f234921b4c4f70a2e14bc4128351a0d20da4374877b045506de05181b70d924d42173c09727b5087e0e3810281870b9c10f851709ee14bc41288230776030c1a882b5070e0e648db8c38870f0ad41b6839306f7153c8db8c6486a3145c2978823065f41947088c22861b15fc05a40c3843e0eec173851709ee14bc4119065023e030c2948e1127da392460d42e7843e0b7e28b938c843f047c0618007043e0e6c9c6851527da2e32116c6b52731030e1168517271a030a11ec53905c5030e27b822d0a2e14bc412906910464184832823d0185097628b852f104a1b541b583b5086604e211ec517000a0db4708823d0fbe0ccca4a8c24847b145c49182e71a21030e27b80c30a2e14bc4129069047a0a9416f830c847b13dc28b852f104a41a41dd823d0619030e00380c30a2a048408185c7172104860818b38818713dc29788250ef641a40618121271a2cd2090d38d26022cda042c2b5010a0ee466540c396fa38145974017a7b60a9c4a140058186005c00286d906ea0cbc09084f70a2e14bc41190651c222a32090c0c3000e29c2063d38f0ef241947088d0e8187030c28b938d0186005c00286d906ea0cbc063812109ee30940ffc38728690486507882320ca4184708949511ee30a2063ca0f105a1d3c12e40c38736144c9c64005818e088c00b8007058613dc090849902de0dec28b852f104a1dec0ff836d27a20ad41a888d1155a2b5c4138883070e030c0659383274a05dc002935286a30b0c0b7836d27a20ad427b85170a5e2094834849906a213dc54f8893070e04e20ffc4f70a2e14bc41290690ef62b940ff841e86f713dc5428a730da629f4121c6ef20d207fe9a8869a8243031c27b8223002e001c13b824306da0dec28b852f104a20b43bd8827024223445568afd1106032c0ad815727a20ad456b838727060a9c9d241218a2e13dc3bd8827017e41a436a836b1b0a4b443f782af056a055c2fa81ff075a1e8c12b87a90fae11541c3846f02410eb6553930115550dee00380c71501090e02c851714f1031e1218223002e001c1bd83ad0a2e031c9c68ba486a306e4a4440c78a2e13d4297882502de0db49e882b506920e4c0638387274a03b494140c7a0d21dec387906f06a2031a1d6c0071642090c0b7839b1f56190c854439b800e2cca1bdc4f71622145c186938d0a2e14bc41290690ef64b848378c2d06a3190c34d433b983630d49988c388487088c116851704860c3400b84f70a5e208c8329061104a1dec37885171c22525435686db06764e34613433b86da0cbe15a81ef27a10c369c68c36848708b428b84f70a5e20948348223002e0b7c186836d27aa13dc1c393a501da0bbc1c98349250503c60788242861b0e4c1b6851709ee14bc412906910464e3428b82e7056a46dc9e887df0db607ba173cc1f2602309216fd38d047b30bc9808c34845b001c3c285130a5e20943bd9069045a2df45c98b36845b144c0038b7b0f5e4c0459a4223874a087a0dcc6431f55067e380945480f733a467984f1094a211202ec38702fa1d042639382802f067c36c8529000e439c0dc805d02de07bc00b405d8372001ca42819900ba14a4003807a80bb14a487392611b960734197805c833f14a400390e70372087c1c9819e83ff372c40582e880f7439c00881ff06820adc03d405da8be104c02e421f8a52001c0e641ef856a461c07585388373001c29481b911ee07320dcc1b90a52001c87383a1020607bc0b2816b218e18bc880858925ee229414b8349043e39f431b8ecc83df06e4294800721ce0e840cc862f22020c3414a8349002207fa03dc011031e07fc9fb807b0fcd06e62948007056a461c87386db01d614e49d881b924c107762b883a10db602c441782968373440405884e8821f2a04a4a8b08802f521408786bb10462094830877b002e06e49c68ba725e22e5a00bc0171745067e39683ac82432b5443c8ad0821f2a549c68b9e81d7067c1cd405995c61dd45724007837e0164003811b01d61fc41cf8223030a0644174891b276e485c085c2990526189411682ab0d9903ae33080ea80b3001c02c81c10a52046c8d84059800e0164085405d95224e345cd405986ea016402e8223030206140c8810f0242398c3158625068e0b9c17482b911650486111819106ea39f49e4812103ba47bc40b834683bb06140c0839f033615e41bd824b0c7104861ba8527073e4a840ee82e6821f088c1ba839f09c219dc33285711071042e0e08103000d017608781150a7250aa02cc2b5030e461c111942b021e14e200bd38f1531001e7e5800701ce017416e9243241a06542bc91ef03de016400b8673047a176439f405da486017448d927680bb046c02e84f70ce2)))) (q (q (ReplayFast.packedGroup 6 0xbae27b82c3093250b427b835d10462094832877b0a6a0d0c5d241b98622092c161803d09320d441ae81b905d61f743bd841f1a2219546be41b986220b0c01e835106ba092c28b849909ee3174197853503720d0e1c0851706760d0a1a8c24b007a087c0e3816f0a521b6428683750cf2207c9ec80d581aa1cd2175cbf508822f2206ac3a1096612c46e5859509b6139c248942505d615c438b93c9060e18542df80d5103a04142e443118a2e13dc297803d043e071c1a882b504020e6441191b702060c421a8c21f038e0d420b1c1b3036201940a581630ede1ce40be89c0883f13d41c08517039e0cec3cf41b982de1e0c43b81b928110eb60d8833ba0ca1b540d981d3012d092e01e821f038e05bc29480a102e204041a883ad049606640ba853520ca073a125c33b0fb6419412543ad8a2e0cbc125cf490a69040615a820f21ca461c8e0802d0202092c415435189ee145c297834d904641941a3ce1119d907160be8cf082e3071c0b78679103e4f646c18171246a246c39a834105720adc0f88571038a0d34486433b9a2211046be432fa0ca1f6c1a18c610882309a10fc529000e00f410f812b039a043e91d81f102de19cc48d817106da0e4c84f82b9056e043a14cc4f70f49087e10f851710e1087e0038529014a208c8328005043e145c003852905320ccc188832f03990c46294872d0efa34f214cc299104641944128e110ef64e3c569429990464194002821f0a2e0a64199831102060cbe1b68922862314a4396877d18710a66188821f10464184002803d0532040c1d0882520d2208c832836d1c22309c8378d850fde190c15c85f5246a386c0f88099042620fa188c8250ef6208c8328005043e145c294831106da1df419789230e590cbe10f88250ef6208c8328e11184e2a7c9708c1c862330dc55092e118590a66294872d0efa0cea10fc03d000e14a40ad81dd841207320adc03d0cf205bc00281711b0648d448d834105720adc0f8810f8ae6206a068cb5d187a2e42061c4c916e9021605385d9082901264238d3e807b001c0248b33018600f414c851709ee14bc4118049065d00f628b84f70a5e20943bd804901860dd4042938520b203b40ab80d1007a0ad48c3933724c24ec433281dc807b0eec0248277021e24e401e8c1e821f0eec416874f088231444ae856c81a3145c27b852f104a1dec82c94650072208c83285350296055c0ba83bb04ee056c08780d082b70d74416874f0882218c63140d1985224e400b40858a2e13dc2978823101a012406180d102b60ad41cc91b718a630e40e3808482b7087c0ad947d1871056e0e38393000a056c02e8c28843f30d463181c70726056c00240d18092030c10f8c328093034427b80c30622012209dc5d902750c460038299075a144c297882320c22e34126cc3d16b5014e5b381c71501012612683a5000e034427b80c306ea1b6429483470e6a22fc15a839903de4cdc075926127621994024821d1de614f2024c2b5230e0e6418880530d0e3f14016828d009241ac5914347849a001c06884f701860d1c5ad8423285a20943bd8dd116e90d1e0038b8906fa0c7c28988e4849b001c06884f7018609341a8841f0a2a4e342978823104a20343bd8dd1068e29fc0e38b62868f001c1a3851507320ad41ba8529010a071c39a8b610df6143c30188e3043a0c3c0ba9368810b0214002441f800e2e321a8c0c301a2001c27b824d117d0d1e5b481c715050936003821f16cd043e15a8399266e49c4419830e81a3043c1a880c301a2093214cc3750db207bc22240d18cda13dc28b83750a5e4e14411882501da1deca3b8dd102ae0ffc174891b06820ae414c8293149603441d48d60849b043c1a884f707020d6c28b852f270a04749c1882301da05d4830818d10c63cdca4a8d0e831b35fc5fc831f269a344a0add06120ca292c1ca824b049a084c10883470a72246a087c3510a2e030c087815b1a56071c1108afb0b5e35420adc36709ee34ac6b681c707262bec002937f06661de40c68d00821f0d44061815b021d0ee62e686cc82b70d9c27b8517271a14bc412877b290e51dc6e880cb02ae056c22285170a5e208c832882504ee0ee40e384130dae0e3c21980168827145c297882320ca384467943b98772088457388ab002d0ee657c88b7002d043e1a88517000e4e340878b05038e34e2087c4f7021e071c69e839b871e1c42087c51709ee14bc4119061271a043a1a8c0c3075a0d441cd838109ee145c2979385270620b407681750e9e35a45f48441269a34021cdc35101860eec1c084f7075a145c29793852706208c412882d01da05d4832880d0ef61d3ca3b8dd102ae0e6c7088175077233f40428be68773108c2668bc887370014582934d08822b4a1a8c0c30a2e0d449c6839a875b0e8438c866d12160f1436084d10e2a475c368439b8736071c695439b843e2b7a1a8c517271a030c91480c306a2071c28b859b104a1dec411906501860d440e3839b287e108c7088cee873720943bd8dd1038e3484211845919d90d461a883878ef61bba1a8c4f7074251dc6e8815706a21c64336890b078a1b0476182e909a22b742cb845c86a3087c20f8ae308461164565421f8e3a1df2061c21f01860e6a17ec15b002d030e17e80c309ee09dc161835106d30e041b586d50a2e14bc9c29383104a) (q (ReplayFast.packedGroup 6 0x490c0c082c1021e1ccc1bc812b0cde15cc954412b9bfa12cc16986d10ffa0f5c2e7853c821f490c16e811b08421494285819b0db219ac07c84b30af20f5c90684470b0503e60b683d9096503de688820919d9032e6e88cd280f70c6c320405980f6016403d81bf15f60a9462740b9a64e1dec41284cb089101ee03d8513141e20943bd9327271a01fe0028c1280f706fc50788250ef600149938ac680b307046954053870e4c9a01ecc3d20b62142007c48101b6001e0ce84930ff5001627b82c3000a001c00781270079001e0e3836d000e27e416180050a2614bc412877b001e049c3e288dc807b174c00c400f89ee014c007803d0586001400c838b000e144c9c1852f02ea0f9c03d405380b2003e01e80530586001400c807f01720bbc00740c780ea17ec05a400f8a2614bc14f882520d21dec411838b270605e49d280f701ea09049df88d50256032c0638d410daa41bc322800e818f0e2c9c18179274a03d436b810f28d502e616180050032014c01e807f07164e0c0be829f19e60534678407f80a6001403f8391056a0db416180190a264f3c2978823104a46dc0e3854f161d01fe01e80530586001400c838b279e4e0c0be81c715ae053456c403d8586001400c838b000e00f4333807e814b190c170407f807a01fc161800500320e2c0528c3280ff014c507839106da0ad4411837b104900f61618005007a006202cc20b000d00f61c5803c80a713dc16180050032001c02980590716144c9c1852f02fa208c41290610ef60a7ca3b8dd102ae11143aa8ce70b0a33ca02cc2c3000a144c29788250ef600641c5938302fa014c0038c23088a055c82c8c3280a7001c03f84d909a2088439381930cda1b6436586d101f2475c130859d0c2a15a42f886df0d61001e02982c3000a049c0038019053e2d9c0e382c3000a049c003810b00a702e4003c4f705860014289852f104a1dec00c838b270605e441193a501ee03d402c8053000e1264063829f02574efc19d9477290e280c0ea40c787160b0c9df833b034a069c4b181d480f70a7c1a6405989ee071c16180050a2614bc412906900320e2c9e7836d000e014c24c8059293e190c03d9489160d01ee5568893027101661c5938302fa4f3c56b88a30271014e27b82c3000e014c100800500320e2c24c8513274a14bc9c180f5104620940be90650ef6016414f88d3290e032c0b14059800e080402c4053838e014a003c2c3000a049c00380190256174a003c0c706ce0b0c002801900f6001c27b8a0f104a1dec834829f038e08ac3748d3a8257071c003410f8d1e003a03dc375058601ec06384f7000a283c412877b28ee055c1f486650c860ad49d8800700320e2c9c18175038e521c05f829f104641849d280ed0242043c1ce83130912148c2d6842708d9043e695810f077e12ea090d4951a71043e379850f226d01ee06382c3000a00641c5800709ee4e94507938301da20940be877b1ba20a7c0e38ce700f6148c2a840c78586001c0028019071613dc9c18175038e283c412877b186641640ab84cd1741029602f8c5e80b30b0c0028019071613dc01ed38302fa308a003c2c3000a144c09380c7000e02e41b3938d150629fc1da8a84800f031c27b82c3000a144c00c838b000e0ad401e80a5141e4e0c41281750ef651dc14f815700b20db446140a58f12431201ec4f7141e4f3c4128aa715564d9c5564007871613dc00384f7007a029406ac25d1a21031e27b82c3000a144c093801900a61f1450788250ef6237405c938d053e031a029c2c3000a049c29481cd01aa014c161800500320e2c27b942d270620940ba877b05f20a0c29694770b7a055c8ec83e881ab0b0c0028019071613dc9e78aab0e222abc296868480a713dc16180050a26049c00c80530f8a283c412877b11ba02e40ad938d018f29e40ec944681730b0c00281271665014e27b85130716001c01e80a50e22014c689850f053e076ca1740a5818e2b52029c4f70a2650b49c6882528762b3a01ec4f72869001e1c593cf270605f454f4005807a0014095923b03e205bc33994791236001c2948053014a071c19781010422063c0a987cf0bb246fc87987330c2e0aac34c85710be502960038529014a001c01e8005025602e40878b6680a704ac0b7820103ba0ffc197821128a5001601e8053000a040409080d509ee02e40038b8b0da6090c5ba40058172001c5c4812101aa001405c800709ee2d6c22087dd0ef641a411585de8243035400283a50172001c59b8b351b12048206ac005007a08049ec881f0cf20dd428686d900a60e940b7852902e203520adc15b054a2a0a0adc51309ee50b49c6882d089629da029c223000b02e40038005023e014a002c0b9000e0014085c513271a2a02002c15b09ee001405c803d000e2cdc59a8b2b14e60daca16836d072620943bd90691b0a4b8437386e9056a0ae459686430bea2ca491a939103e2237441f8e1b119d02e601e821f037204ac108832f020248ec0f8816f0ce6246c0e380070172063c15b8153213e1f3c19b91bf0a521ccc086810a842305bc339891b020a084498e82930682427a05cd3d907fe0d0415b933b01710cbe050939c862321b443a90650e9a0eb2175c77b0675092e69f805d19e106e601e82c304960c440dc820105d6126427b942d06ba20943bd841f17ed) (ReplayFast.packedGroup 6 0xbe628b878d1609094e08585170f1a090c54b415b8216145c3c6807f001e08241218b068217090c02c810a80ff094c03f8c4e81e341941c7894301e21f420a6c475270d04ae0a6812a80ff094c0ad807f05a70d8c141425384a6090c02c8afb05be2dea160d06129290aee05c8b88850713c40b0824084c329d40908ac484a7014c12180050a264e345634243838e003a120c5170fda14ba055ca4b0155048628b812083f707ec695422b8bfa34ea111c4f30a6211d4554422186362c4a10fc5130aa908461bf8b4284172e2c5bd81d1169900ae36b8381141e123c41187d500be4e14990828d2706106c20e80650b4e00aa0fdc1d11a7507ce2f586210f7221520e8c1d1141d0756662805d1961057669680b91a7d043e6a08d2f2842332204eccc9071e4e92007c10f013a03b402c800f02ba04345b3851719160e2c0d987870ef60752007c10f013a0164002800f18662d9c6618d3b0a2e508469581f315c24e2423784770bfe345a0f9c50b01b6060c00388d719d9003e27b810f013a03b402c800518662d9c661851703e634ac007938d15c107ce99380b90ef234e48328585128634f2007c50f001e07ca06dc48101b507ce076810d037a4e920eec51709ee0bfc298838b104a1dec0cf41bd871e0e2c647419f86c24c9c643410f80b214a40e6809d01da067c0de810d0a2e0e040d9878720ca1f6c0ee877b09ee4f7c03f863d264e524c0f98c4f18b614343bd905902ae13dca32866b021e12c42468c4518be10bc9cc41dd8ef6374414f8c94837b145c076838103661e1c83287db0f1604340ee810d0702145c07681b320ca1f6c3c3807f0c7a524c0f981bd18b507ce18c8c06837b145c076838103661e1c3bd84f727be01fc993905902ae11bc62780db092606f20eec4f70ef651941c0835d289641640ee829f04a60d849939493058a0cd436b8e5d1952326c2d98caa8307060c15d41dd89ee125a0ecd32716f9067e04e8059021a067a0ebd3110c361b120d2c475023905766198b670a2e2b844329388813b0164294809d039901ee1be807a818f1b5c0634155a7be0a14a3740cb89ee4164a328157017e154c0a4808d012a065401682bb092605541a08349276d027606581a50a2e02746198d21024313dc3f2410f83ae0cdc087409d813a142c215815d034a145c065811f09ee14bc411882520ca1dec83481d91106521c0ab80bf09021f2454985f51c221fbc6768d3b0c06113c28b852f1046418469e91ad037a04820ecc51709ee14bc412877b000a24f46058c01102652441c58039274a4e0c07ac0f50b69057627b81a50a2e032c29788250ef605740eacc331ba234820aec479023e032c0d2827709ee145c29788250ef6208c8328005198627ec69e8813292205740ac8016837b19ac8f641b989b6139c2c141a580b2032c5b34181928e343a0b1c4b91a91032e0b181a5030213dc1c085170a5e4e0c41281750ef641640de80ca834b058c27b81b90702145c2979383104a20b40ba877b0e9e032c42881a518464d345d040cb800a032a0dcc05916662dd41c38dd082c713dc0b183810a2e14bc9c18825037205d43bd9059037b055c0cc81a501422e820b1c163030301640cf416382c613dc0c0418b879e103a0c0c3810a2e14bc9c18823104a20b40ba90610e9e06e442894930c7a06f40d28c5f18461c0c5d0416380b200145a684f708f22e341c1944d007a1a1c58e830916b5027604e8d2b02c6027427b80590301058e04e805909ee00140b18d2b0a2e14bc412877b000a4c9c661418196ce145c29788250ef600140c0818a82c72d8c44c81630ef64df441286ba80f70d74158807a834b0d7427b83810a2e001447293830a5e05d441188250ef606940d38157058a0b3412981990fa202840fd8e40813b02740ad41bd837a2fd49a68d0e837b0f145fb81f31a2106e61ae84f7000a208c41290650ef614d40d2819382ea055c2668bbe813b0d7427b83810a2e001447293830a5e05d4412877b034a055c0cc80a103f6051c5df82cd0139056e02c819302b5067e2e98b40832701640298b7a83174c9c60541819ba2220c68e81611979032e0658c1282c72d245b1942101722dac2c28b6882b700145a64151817e204a02cc1c100b1043e38c866b0b020f1c2ca84b280b306fc294800500b2043c0b18685220218bc863811b24860b740738151030a0604906802d02b61cdc0c58db308cd062e28683d3278212ba0adc3a30db6066c38c815b0d321a741bc84b307b614f20adc15b0ade398a0b1c1c102c505c60cd852703ce0e8c0b8866f0cf60f1a0b8c19b0a161fec24983a30fd603e43f04163821e4f340df868482b715bc19341538a1612c4259849307b206f20a6caaf08ea312a09cc85115b104ae27b8005155e312c60c811d8cfa14c2087c10f0a2606fc002811d038204ac09c868108ea4e246094139988a0a94690412b9ac2317c45e9388823b06fc00281c116122b1c5548ae1007a0a7c5698fcb1575043e0e0810f0256047461182a519d904760df811c8257070408781bf15a604767e58684821f144c0df81c10272043c095819f06c613dc289837d06360472095c4f7025650b2087c139037e070402c82ef000a14a40874139837e00140c58ac68257208c41690610e9e30f44288ae6821f1a140cd852503ce07041cf811b05ba))) (q (ReplayFast.packedGroup 6 0x2cea175c36309ee1c4410f8163837e2db206ac321080d01265a78d8916a100360078049268a00346a380d5001a0bac0e3816306c20e2c27b825d1a91058e0b18d1685d7071c06a800d00920bac68b836109ee1954a1688250ef60c4c66742eb81aa003408f82eb1a2e03541c5830d86c613dc10f42eb86c6145c27b897919060e0443483210fba1e6c98b93dd0ef6244a0c9c2eb0fb9035606a800d8092003c9a281c7009213dc0078193061a0c640068a0f07164e0c412817d0ef634e427b856b28ca35f46878bf5017e4ef446c4319832634e4186819319be0c646be8891141d0c66186838106ba145c0c98049001e0a0c472831b1a1e091c6b4430d83260c1e0df8b88832713dc0c982c3001a283c412877b061a0c1c1c5825d1a7613dc161838b04ba003ca329059017e055c14d8bf6861b283c412877b009213dc007830d00ba0e2c9c181750626090e1218cec862713dc1c5938302ea003c1b9946520b202fc0ab93bd05362f241ce82b5266e15dc944430d941e20943bd8307837e2d9c17fc00f037e13dca329059017e055c14d8b1c832706fc0c982ff060e330c27b85170a5e20948348318860f13dc28b852f105a1d3c1ae8ed707020c8412e8ce085ff2d9c5c588eb05fe2d320c9c193060e0c3402e8cec861b13dc28b852f105a1d3c1ae8ed708820c8465a4307832606fc183882d0e9e08445b34307801e14cc238830c842311045ad4193809208440c98cc3001e02e41238d2a832713dc28b852f105a1d3c412877b104641941ae8ed70a6a41641908192842306fc5a68049001e02e41238b7a831b20b43a7882520d2422410894928093071c0248d4b0092351c02487731a2d03560df8b6e8093071c0248307037e13dc69e8b8d270a145c1c0938301da23940ba818c8093071c02440278a2a13dc01340ab8a2a13dc0554049860e012400781bf0a2a13dc69c8b8906ba14bc411886321ba343a024c3070a2a003c0df84f7272214bc4118825105a41a43a7831300920c9c1c790dd01a90c9e5b38d8917150c4e27b8515001e06fc297882d0e9e208c830949516ce22fc9e3808916990c1e0e3830680ab1434258805509590c362ae8b74860f0c346bf830d0626003c0df8d3d09ee23b4193830704ba3602193c8ed06420bfc472851717150c36189830d037e34e45c484f700be329a186c51509ee14bc4118327037e0d84354830c864f13dc28a852f105a1d3c4129069278e0c668448d3a86270c4c6bf800f0a521cd42028313021614cc412882d0ef61d3c0df83019a7a13dc007830128ca416405f815717f20a6c6714313801e14a439a8405062606fc18c84f7171234e40aa8ca6863311c46ae43138a2a13dc0df852f10464184a4a830d8a2a14bc4119061086e2d9a183c513060d0c265c8918316a101260df9089009235044348b908093003c0df84f7278e012486e8b6a860f2e442ac8b50860323b4a494049a78e012217fd49320e24d9217cc53911e502a61c686d70151022e062808a84e71a7c30086230c5215f492e83b884c313d436a83810a2e0d649ef853104f6209441687b720d21d3c8c482c71dad094e2ee802c84870e74121928882130f9c3ac8189021214e414d424f821a09141b980dd049e22b484181490ae6028c33087fc849f04342408466848f0ddc286853712220ddc31f42438af609241ab40d98db60e8406c910509ca243c2fa860b019e000483a4223856a4ec41284217a56e09ca0edc39926d9042e47a8d60820b33dc085408f820a023a0afc4f902bd06f628c9368800f142c0034179870206f206cc0d908a50036161800c82b7067410b40c7849e031a069c0d7048d00661618018818b034c062406b874201aa02fc37f00bd04ae1c283008243148c442410b86920c1a02bc475270e4b82007c059018e090c00780051666145c0858223104a1dec02b92e10241042e063810b188904860978c1680ff05e43d3400f818e003c03f810b00b2082428681db0486094c28b812b02420e3c27b871107d504860638243001e01fc28681db02160164129820909ee145c29888250ef6208c830812b000a056c09b8121025e3052129c005164e2cb459c868114e5056e6258137188d048655794951555042e09084f7018e0014507882520d2042c62e92e918b5042e507882320c2048403f850b00b2003c06381db02162cca090c4f708560164007807f018e001410481a10a26283c41290690242317436a836b0dd21b9c1868c5e824341a43bd850b164e2cdc0908797063a056c7e04121964e47d459b410b98b6525462f40c78216145c9c682f90486001402c810b018e094c17f812104c212dc57b42ff96161b4c57a42f98486003c03f80c70216094c28681db0a2e4e3427b8b09071e1c441f582f8818f01fc08584f7018e145c3e980bf2716521a17cc4f70a2e14c4412877b1ba23572129c10b0a2e4e34085807f018e003c104824304a61b4c57982df88fa17fa129c517271a2c1a0d0c7210341031e08582df018d056e6e18780818f090c576810b0486145c002815b018e1e3427b8ac7160a1d2484440c782b6042c121800f000a145c369878d06ce13dc56380c7141e2c24412872123ea40120adc10b0a2e1e34121815b160e01fc007850d03b6042c12182530a2e1e3427b82f90a5e208c8308b0925e24a4456993f11575) (q (ReplayFast.packedGroup 6 0x1deca3280bf01121ccc0678309070637a42ba861b0d0e0a5c866833704d643f436740cf904a1dec06c81d8811313dc007800b037e054429888250ef641640ab9465017e04341228377120a22b41388089019e0ffa044cb4d105a1d3c412877b264e21445ab4009801e002c024810d268a14a400480dd0aba120428587d302921ccc54980a10ffa197c42540098a2614a4007800b009204349a281bf09ee02240518485029202fca32878310ee00243998b8b20de190c8df8b1c801313dc051810d090a052405f94650ef241840079345037e002c1bb89050012444c44d826924761fdc23382210c3609f45a84089801e091400584f702a214c4412877b013a41640ab80d5171501260df8b67001e012409d855d037e144c0448b8a8277003c024855d037e43d42fa851309ee2e2c73588750fb2200a024c1bf16ce003c0df813b0092144c044cb7b28420222024c5130016003c0df813b038a028c0628169168201240078b4d02de19cc1768b1c8093003c370804916ea1fd43ee8b1d10a24fd42ec941f16b6085412941698016003c0df813b0dc214a439981d502d20c4a0eac8ed02c6200a0e2c4f7013a0544444418d86e6427a0c0c2c5058e43ea09dc1bf1716003c0df800b05ee1e6400781bf0276002c17b88710a2620943bd905902ae0d74411800b16822dec5c680a9264e0abc1ff8312827706fc5c5800b001e06fc17b866b0a1a06040c6877920c22e3409d8b1c831b121405184f728ca416405f8157029212cc25883d30926022a0c0c00f037e002c17b88ed09ee1f3c1898513021e14c40a8cb7508e22dba087c00f06ee444c335835d10462094416877b0e9e41641d38157059a0b1416880d5047e098c72987d081b306fca108b7a813b003c3bd9069199a027482c40d586ee19ac35384b2813b41bc85b8e3a811315645a6404989ee14c40248b8b00c718c45a6404986fe13dc2988163171500a669d85431a55004e412882d02c61dec3a7932710a2340a006c82d02c61d3c4288bcc801713dc007800d01460544014800b090a4d140868149038e02fc233861b1a7251943bc9061262235fa005c1c7001e05449a2800b0026012469e806300510126014800f02a20034051838101aa101c18f804902822f22031c4f70735012665b8d891971004e0058029001e0544122800d01460e6448c80130092018c0c1808908de086a044c51709ee14c40138825199242546a040638156043a024c0d5178636245e0400b801e05449a2800f02a2091400f8377001a028c29480d900921cd4005808925d64c3c0a08485021a119c437806281130604014400b81b200a4007815109ee022400580ed270a0272024c0d9001e0ddc0148151001a028c294850d03ca1cd486086050b0e01240ea8381080e0c7c11d8bb68303338c09fccc30cae32d206cc029001a028c05c80d51a560034007815106ee14a4286873521821be43058663090a04344254049848a028c1cc89190016087409f88c1052900a60e381bf1712003c0a89345001e05440df802900922dac0c08b4906e62db406c8b5325e2426c43e40d9837e246458a4049801e05440df818100522d2429480d901124df45b68b5325e222043ec81e50d762d8a014c00f02a24d140e28181001e05440df804906e60634009c373048a01dc009802900b507160078151268a0d740c0800f02a206fc00680a309ee24140e280c500122c7c42b82f9076507165a88417168d06360c6844116be36245ae418d8fb61f74830909b06124bc45ae4181837e2d9c0a8800f268a060405c800f02a206fc122800d014606340e283990306121410dc10d02920a4c10d825a838b0d8c44d89411722105c5ae418d96fe36245be4181801e05449a2800f02a20c840df800d014613dc004c485021a24140a4889b001105460e381511a72063428b815105d606040e2800f19be15646be41c5830206340e2800d090a054427b800f19be0e2c9d2938301da05f45fa8469123a343a0c0c18d038a00342428151014606041838d5d1afa17fca108d68860f0d741c5851709ee35f436a86b720ca101c10881b320de09ec16387d083030d740c68151001e060412382831ad10bae0e2818d02a2088c6bf42439b424992111c4f700bd07160a88ca6831b0544183416386c62094722882c82a3071c27b818d05d650b4412877b02a20d841c5938302ea4e94076825d00ba003c1b9800d090a145c0b180a30a52052405f9465084a055c12187370446071217fc2b52761090e27b942d104a1dec05f94650486003a175c18d02a20d841c5800d090a028c27b942d274a2094076877b029202fca328cc2831b071c0a881bf16ce06fc27b942d104a1dec17f8b4c82a30634006816305d60e2c0a8430189ee0904204938282a3003424280a309ee50b49d2882501da1dec0a8814885d70c040e382ea8603028c06a42eb8172003c643805d096e31dc1238c8c842321b443a90650e9a06cc1de881281ab0e0406a418d838e02e40b181bf06c613dc007818d285a20b43a7821105d62d9a108cb3b167a091c10842eb86fe087a0c6c4f7037e50b425b818d16d5058e0e3816302f206ac27b8711285a2094416877b0e9e0c020b1c163037e0d8417588ed071a2db2189c1bf16990bae0df84f70e222e320b1c2eb0632058c1c68312863306fc4764313837e) (ReplayFast.packedGroup 6 0x167c83290610092250a032c00b00520034004851709ee003c03480651a7a051c1a685311a760d1c3c387f51a41019617b806480d300a4006800b001e1bfc0328d3b00120e3c37f800b0a2e14a40db868722f636440ba887d0f4213ea032c48501460ddc889860500f900a6006808f0012145c00688b520ca0d1c03480650022003c0058009001a145c0628d3d0052148c0848cc280d30194006800b001e0bdc69e40658012145c032846f00aa22d2032c06900120e3c008800d0a2e13dc29881dd0aea37a441188250b4e41943bd906927b6019469d8d2113f601fa034c00d00d2023e69084711a2d01a6008800d0012145c27b8531104641843aa80090a2e13dc298882320ca4f6c1c78575001e0ddc0068125042e34ac6908d17078212f480440118016002400680110f9e145c27b8d211a76345c66184710a6220943bd906923ea4b44837831d02ae190c25990b71f8101561c7906520c206cc024c94926210046007837705ee19ac02a84db09c634f43468a0e801b0024005800f0a5200349a2810d0022012406e855d0902052439980a1012a028c12787fd20da01a430684548093003c005810d268a13dc04780a3090a052405f80cb28ca1de48308048811f0274007800b268a145c0478353015a02f40858d810a86338a05ec00f00160d4c28b805321ba338435b8cd2815b145c0078d511ada241c6b5409d801e2414047c00f268a09dc1ae851709ee047c047809d021629842b68530813b13dc08f809d252633f204ec5170055023e28b8d011aa235146b688630f590046007800b001a04349a28245018a0024294801101ba157421084810a161f4c0a48733152622bc01d8195032e02840468095049e44740dc802d002b00541354011801e04349a280c509ee00440518485029202fca32877920ca418429a817509f6115c047804988ce186c9888bf88023003c005810d04ee145c27b811f009204ec05e8d5f08e23522006c011001e003424084210aba037400483810a2e027405680db0a4622e40d980ed08c9036e6b694210ad6338a056c009001e003400880dd0aba027411180a586c2508464d409d86ba13dc007816904810046007800b001a12042ae80090932036487a85f507020d7428b84f700221b543f783c910da0c440c0906504221f440d980a104f62ec2008cca900be3602006c009001e0044006809d014a028c1c0835d060102960528d5f1aa250842b58cd2814b145c23880ad0ab2352204ec009001a004400580db013a02941c08517001e357c6b0814719fa05f44a394a719a62f9c0ab8924828f148c13940a589ee017c64a409d80160024008800d01b611bc28b84f7001e051c052809d02961fd4896414b99c205bc33982ed17ed0276051838106ba145c005814b0daa1fd435b8787080e02740d9414b9b02148c4a382731a21029605183810a2e002c27b8361195632a44a38c7b04221a7c83780a51761051e004800d023e002c00880db01460d7427b85290dfe1ccc0a3870b28ca4164121815717ee17649fa86cf045213ea0a3c51709ee32a409dc13b0a5d036e3e780ad19a60e046af80d582c6283a056c38106ba145c2388d49199e324436a87f50d6e1e1c3ee81b32896027613d81810fa10036008800f018a0e041ae851709ee047c9ef85311046209441690650ef641a43a7853528ca4164a258065029602fc01c80ad001a054413d81690daa0984837833b03a61f44322869705e60aca006c00b0a2e13dc2988147104a1dec82c81571046419429a817507021f3c04e81990142023404a802d0306003467040118016003c17b80db00220e0406a835d01460c0206ac4f70216017c044c36100a6326a008c00f00160ddc889860501b611bc17b8011014601f6044816d02ce022c0c88467261601f2008c00f00160ddc88986050c1619ac23782f70356042c02a8493092246b4045809901da02540b68aa50332035434380110d9a486c9018d8681b7002c00782f70a2e13dc08f93df0a62208c41280db20ca1dec29a946520b2052c05f803902ae07140ea815505362fe20eac51709ee14c4412877b20b2519401c882320ca14d40a593df06ba07140aa8ce3050635b20e2c989054d05a60ab8d6b17ee058414d8ce082a320943bd905906c204ec0b08c9c80d301a42b18682828f208c41290650ef614d415e905882770e0427b816306d1032e0f687f7215a07ac1f240bd801e0914005851709ee4f7c29880ed10462094832877b0a6a519482c8175017e055c0cc84fb012a051c09d80bd019504ee27184d509d651e206dc00f00160ddc889860f0cd6208c41290650ef614d482c817502ae12cc0cc84fb08a1036629180dd0902142c87a80071526181c06d82ab23a218a42d6860906964f92044c66b0a1a12cc25883d30926022c8d64009837e00245b34049848a0ddc33588290a1a444c3538055046a18b49e04009801e002c024810d268a091429480090112033e06e855d09021ccc0a4824f0142023404a80a3032a065c3fe885d20da49d4457826b09a60052044c0090092022427b80a3021a12140a480bf28ca1e0c43b877b0fba003c12281bf019e2e2c7358b7b284217d45a6905d2562103a067c00f120a2d6c4288b4d02822c72044c00f00924d140df8799001e002c02481bf02a200240869345048a13dc2948531104a))))) (q (q (q (ReplayFast.packedGroup 6 0x4c84931869101de07ca066c0bb0197019402fcabb158e02f4006929301962c1c27a836515a6017c57083910dae0e2c28b852f05224e9441182890cb9017e27a805e81970e2c27b8711160a003ca11805315f50036006806501763254340836081770024655402b8d1e1a4430e86e70dd2193c18b400d95762bcc015838b0176145c05e92930daa2b1c56983650722003435b40bb871602ec58284f50dc200242948ae10e6602f40aa8da10eb6502432191bf152d02ee27a8009096e1c44564402b957602ec5838b0500562b841048ac705a62bea015caf3001e0ddc28b84f3017a4a4c015815515f61d6c889866b0c0a2b4c305847b05c22a5a05ec009161102ee00480bb157e1bd409b40bb89ee0e2c0048711161102962208b0481472b4c06c8cec802f18bc1d091f88013002400b80051d82028a00ec37301d607bc15a9261230e07d2004c00b001e005c0048ac7003a0eec7608b4c812b13bc0698578803b002400e8cc2811f0dcc9a08758802f002c0048127011d00260518095001e144c00b8ec109ee02ec05281710012015c42d4009802e0074004851315e62aec1bf81630a620a643fa81470fba214456940a5803a002400780bb03a23b0457d82a3014902ee007801705ee007400481ab125a249a04ac0a3003a003c00b82f7012a05c40fd4095803a002404a4063854a2cca00bc00b001e023c06580630406032c047800f003a005c06684f700c61434161942d105a1d3c42880bd10ce02ec68740bd80c650b4416874f10a2005c05e40cd8a2613dc57181a51a45032e065800f00c6005c845864303fa35a2065c0170a2635a41f5853a817b091c56a40178016005c05180630196003c05e8063002e143405180cd01b611d41238ec111de0c3206dc2c30a660a8c412882d0ef61d3c42880cf017603668e38cfc819f471c64a40cd80c6005c05e8359014613dc066821e817709148ea83770746066c9fe815b0ec6045405d40cd848e3b0445040bd802e028c03180bd0197080c00740bd803a025604a88650a6620943bd812f1a4102ee40c86fd065a3bea05cc363156902b60978ce6802f002c2898871104a20b43bd87bf0e9e02b4007949306620c841ac8063002e183c845864305aa077c13780bf09ee519200bd49306fe028c7608016815b007405c8d2a8147002c047409d83124de204ac01d15c1023e00e828a80fb223456f406380c600740814063811e018c00e8009012a0a8c03e4095896e144c27a8abd06fe058c297408f803a018c25b8d3880c7003c6be8063003a0c844004063803a018c6468ec1003a2dac1258063191a14a4724406389ee00740048ae5279e2dac1d1819b285a20943bd8823101a144c2948363034e057409780bf1a4a142c3c887fb0c9a1a1c2468737115e130c0ba8886803b002c007801d1d820074007836f27da44043178063005e231c08280e0810f10a4107808680ff09141b790af277a22a2031c24506de0e5c36d85230f6a44043178119005e110c15f82db0b4202ec3068324803b14b403140178a2613dc37a8017023a0072034c42103ce11f4a4c88ba80c70704007806900c60dbc4fc836100fb12dc653406380fa01a4007836f13f201fc27a8b89096e018ca16407f89ea4f3a03ec069001e002c540838b00fa01fc24d8b0480ff13d412e407d801612dc0e88b0503422bea034cca900162e2c583806589ee4f3a02ac5b7062901260fe8d2e805311ec3674027961a0c1456c401f88ea2dd200ecc9702f6324a00bcabd02f62ae200acb7b03fa2d32008ce1102fa0d6418d82b10255003683290610cba06cc14493108017071c004c00b001e14a400e824500224d1408680cf001e0074086934500220034004851709ee14a400b87331a7a00540518485029202fc21c8d3a802b003c122808f004e005419b8d2d1a4a346410b94ae802f003c00e9345048a0034004851709ee241400b848508260e3c29793211046186c1024017801e00744828377021a4d14008824504ee0034004851709ee047c04782170a6220943bd8017003e346c6978a071a4e33cc1e0815f087a05dc7c082a7201605147ae401f801619b4007801d0012145c27b8531104641848328245071e15d401383950d0e51c487e86cc802f002428b84f7001a003c00e808f0a6220943bd8905268a004413b811f112e005c29d81ff1961005e412877b1046419427b89f11a3a32fc409949102b2033400b4015848a145c27b8531004e24244124011801e00740068009268a043400880a3090a052405f80150e1e34f43bc906521ba0d1a00ac00d1a76003c00e9345001a34f4007801d120a002c0068009252603da008c00f001600740869345048a14a401d801101ba007c2858421090243d439988af152606e40a4824f07b20284046819727c2065400a885c803b003c00e802908560034004851709ee031c08f80490a5e0dac36a851710462094832877b033e4b44387838b0072074c0d880f5036501262ae8d3a8053003c00e800d0012002ca11848101b243d42fa8d3d0a2e015443687ef1a750076507800f001600a40328009001a028c034804900fa0d342918485018a028c34f85dd0c02042406586230c5200740c4908d005a50dc13c85cd07a9007618a84fb003a089203ec1791a820dac1804069801e002c00682f71a7a012601484850012) (ReplayFast.packedGroup 6 0x42bc30780270d0207045aa4027838229da00fc013002a0064007801f141e1a044119061187a03ac67e401f801e0ddc28a850d09ee14bc411882520c21dec61e8acb29220e0c14685cb02ae1a1c3359423222612c43668605021e12442e64019801a0054009800f06ee091427b8a0f104a1dec40980bf0032007a010c21d114d007e006800f09ee283c412877b2922055c411824506ee0e6428680090a5203ac0108681003e09d439a86fd0f661814258847b09221b3440c85b70b9e0384a008b18803f003c075800d048a0ddc1cc850d0df243043318819043a50047e5801f16c10086007800d09ee283c412877b2922055c411824506ee0e6428680210cd6444c3d98605096211ec24886cd103216dc2e780e1280229c2010c00f001a283c411824506ee0e6428680090a521cd437c90c10cc6206410e940100420f347e58a82804300347e58a78802b004c00a84f7001a00240078513141e2094416877b0e9e204c05f8021041242bc3078027025e358c67f805d2165009e01381c1150d008600480eb00ae214467f91c715b1005600684f70026003c1bb8245141e20943bd8813017e005400cd0af277a22b430288c901320874316802e802b003c50788250ef6002407580bd025e3582009c00d001200ac27b8013002a14542978823104a20b4830877b0e9e0d8c4099327187a02fc07e800f00ea47d42fa8021215e33a2009c02b09ee005428a852f104a1dec993800d001e006400983832642058c30d842917d50066006800f048a13dc28a852f104a0e641b780ab213607045be4013801e00ac27b80150a2a14bc412877b264e0d8c83486d7001a0bbc009842b1a5a01d4837857f016a3f2c00c4015802a00ae27b85130a5e20943bd8013001a003c1bb82450c1e417c4094013801a13dc01585130a5e20943bd8049001e013c1c193210c36014c214801280a7014c0b18bea809f003401584f70a2614bc412877b0092003c122882320c200240328393009e0dbc525909b00fb07040684065809201f402980ee809f1dec024800d001e0dbc79b81c10ea2426c34080531aa50126004889503a20122015c4f7005614542978823104a41843bd806507060a3499086870c360e9461e80a3001a076c10e8399001e17041bb8245118e1d8c40c8271009e09b2032c4f70056145429788250ef6208c8308c3d00ca02241b8800d07265054006800f048a13dc28a852f10460e4c5259061187a0704466868116a90226056807c80cb016427b802b0a2a14bc412877b104600340e08ed51e6e1d4415d868116e101660068529233100ae27b8513019a14bc416874f0056019442880590012014c68240598012033427b85130a5e20943bd8065077601647e5800c805713dc289852f104a1dec004802b038201660978b78805713dc289852f104a1dec00482d3025e355200fc01f070600346f4861b08522c7200ac0091b0207446b6400d819600ac05d80890172003400a805901d6049c060838301aa32a2060c015191502e627b80b88113005404440b9823e145400a800d024e1bd429888250ef6033c05c40bb802a002c55d402b8176005606580c10546030406d800d002a049c06980f5085613d4063851513f600ac3e085310bc2345a07ac0c101b6003409386e103f500ae1b2838d1046209483090690e1200ac38340ef8d02347206dc2a301b503860c3831481b7036c0068127001e038469d80eb801214a41db40e180a634aa06dc2a301a7005400681270d023482060c0c1001a049c00a838d00162b840b187aa818300541c6800b09ee1c44006812715c22c1c582803d15a6495408b811100a62bec335818308ae50ac295804b0965005600681c1001a049c00a805f06fe035202fc0091a79015e004800b01822b9a024c00900161b8428984f51aaa015c445401580be003409382c3001e002c02483a506fe034c1518009161e508c00a4049801a01240e0800f001214a41db8d408093003409380cb001e00246a087690091017e02f82a301b3002c05e40d385460336004805315fd032e0e0800c80bf00240058513001a049c02f81c10183002400594571a4e13dc0a6881280cb144c004800b1a5e515c0b0842480bf0704573400d8016003200cc0190d262d4a00ccb4903a22d8a00ac00915ce2b241868b0c801b003400c8b4100be00540328b8b09ea142c2158009171a0e3428a88f9001e032c29885750182209434a8b4d0d262d6a065c46f08ee17fc5b740c186d613d41c685150a6237a42ba88250c3e1874347877b20d21e5c0d3906f091a0304327822c80cb00540068009171a00645a0805f071a13dc1508009171a508c3888b88802b00340048b8d0a2a00545c5800f141e082c17a882506e6153c1264015801a017c0048b8d16820e340078b7b09e200245c6908b0e22190c5c4885f0029017e0068009171a00645ba806500be00340048b8d0032007c5a0838d16ea13cc2ba869516b608043408b4c80bf00340048b8d00322dd402f8065836a2e2a02fc00d16f600245c68b41071a2dd427987111712006400f85750d2a2d6c2e188250ef6145429d92e5169a055c222401995020036006801900ca00340048b090032239c507400d801a017c06580cd0856034c64d80d9024632a206cc4f7071e1c446539423001d034e1c786d70a2e13c4247944d274a)) (q (ReplayFast.packedGroup 6 0x2d32029c05d0146330c04c809519be1c7c6719293196a014c66b8059158e024c15182a5262231bc609861b08522efa029c0530133016456380a319860e0408e8ce3024639fc71b8e1101da32d404c8c6f11e22efa091c0a31986016456387870ef6471c669894500b9047628d8059158e028c661805d0a4204743c3877b238e334c09185070a81048e3c3877b238e334c23f805c823b01645639125125d00160028f0a80470014011411b800a4afa08bc0050dc90456002907a822300146b9410f800a35da085c0051ab504260028cea820b00146854103800a343207ec0051a5103e60028b5881ef00145b240f5800a2e0a077c00513ed03ae0028d3281c3001462a40db800a2c6a06cc005178d03560028bd481a700145f840d1800a2fca066c00517dd032e0028c88818f00146ab40c1800a359a05ec0051a0d02ee0028d70817300145c240b5800a34da059c005170d02b60028d74815700146bd40a9800a35e2051c00503963362029c059000a126466c89b1158e026c5a6851b0146330c04a838106ba337c392871f19c2014c6718503102a0c443e586910d1e41bc32c93108147001428d8cd913621ca4391872b19c2338c66f836b0a060e3c344931b154a21f4440877b0f161f1a04dc0050386336204ac059000a330c66c809519c61c6c56382a518262efc04d8087054631ba04dccc30caa32d2043c01b010e4d7c2f24099854a304a04ac13f19862b1c15182a518de304c31d8bbe8127330c56384fd0f9502260b786790961006e00d88f121ca157a00dc4290036083c0f5826f242a162c04d8236803723c400d8265041e08cc05b8135282501fe1c18564803710a4478820f048a043405b801b0f86457ca09832d03d648542c5823680fb00140e48d3480f31424392854080eb0e849654073800a34c4027c0050392008c6b9800500be072402781bf19b22e044a38d070d3e0fb40028cd92842359a02fc0050392008c6b981bf00be01860028bec80bf00146ba806100be001401e8d0680c3001495f805d00ca0014a0e80a10a324d3c343885900c2327a032c0051701018628c835d0d921c2c49f906f25a21f6c16580a880bf00145a592931965014e1ae8b4d19c2140c18887ee809f0014029804f039206fc002802300ba017c03080051d22250202fc0050046017402f832100ca2e14002851b0702008c1ad944b0f361f6c0ba90651c6e03b49a68bf080cb0014190908910ee1d3ca258b8080c32e141828d0a80bf0014011805f053e328a02fc0051e16250202ec00519b1013e002804f00a707246b8404f800a013c02981c91ae5014e02c8053039206fc0028321211221dc3a7944b16622e1c4a093451e15015e9f9805680b300140e48cd880af0e04281835d28961e6c0c987da80a7001402781c900a60f346b84053800a0e0c4d58cdb19ba1a2428c931b00e621f4440877b0f1602cc1b5850307061f1c552404f800a07240114049a69a1a12019c0271a7100be03c90d4805700140494027854a316a010c51f09d9007e1c1931a803300146984015800a0782007c005160100360028ca5292a3282005c0050cb5002664f8005801e0014006801506e6007c01083830012426c43e891504f9002600f8021070613dc0138009187a1a5443e81310ae9002600f8027001e00140068245001600541cf8019006600242948d1105ae33f43f980a2804f008427b801f001e00140068245002a0e7c00c8027187a21f43bd9465017e420c93b4027803e00841c1800f09ee1c44002800d048a002c00a839f00320dcc56b8ad50db219b488290ed09de0b74921818505da1382010c01f004213d401383890ded009e0078005001a00cc1228015073e00646764021801e001400680331a76008427b801f001e00140068245002a0e7c00c819b0a2600cc004852905ae21942988823104a41843bd8c3d10c24b94156815706561c446f4857502360b74677861b0d0e0614336829d0d9a43b425582e88043003c002800d001600cc570401f801e144c00285590012360400f84f7001e144c0058005001a00cc004852905ae03646b088bd0ce9007e0078005001a00cc02f401986e61b1c709818708be33dc9614015801e002c002800d00660a2a009c6d902b60072007c013002a13dc28a852f1046418461e8cb5001e00347e58b4d001a0e6412280aa802b004c0048ce28027002c009801500320034004800f048a283c41190610042009c1c9801f149601f2013ca0f104641840108c3d09ee20943bd949102ae41a4007800d0a52009c8fa906f00c2190c56584b3015a0f640e691ed09b6124c0174027941e208c8308021187a3442010ca0f10464184832800f0012008400f8d151c2201f2010c4f7141e20943bd949102ae20b43a7906906c6144c007800d0a5200848378643004e0ab401591ed01f2136c24981cd005f02540a9402b8012015c4288cfe804f002409c8ae6804300246a088511a29007e006836f0b4a283a00cc059001a0e6400a800f048a0dbc28981c109ee0d8c5078823104a41943bd909b102602fc9de88ad119200640558a850d022ddc010807e80330034857836f048a22b41cc826b277a099c24580ed064600242948b91161e0ebc0d7807f05b205d40fc4015802a006400f800d0726003c12284f7141e02ac411882520c21dec61e8813017e) (q (ReplayFast.packedGroup 6 0x19545ba405983862dd202ac1c9018d013e0e4804f00460304088845902f64a6c05e805302ae0184080876100120a7c070404f83920162024c383263621fc40881bd0a32123c34484bf00da1d2c43e8807100a1afc25086bd063e11ac2d183f1109100461c183c28007000c54081c3001d000e00781cb009e2b840088b0900060f345824003801e024c583872500222c24570804f000606ec569400381262c1c0088b09009e012457d80031052164c19c833715522bcc46d82870ef22a5c55d906507c6332a024c00f01262c1c28480111612013c993877920ca4f6c4a1817501da00a40248a96805316a43d985610d4201540144011801e2b841c0804f00222c144a08321060a05ec5838ad315f61c6c1068aa90d0a089c6dc8af28023003c290804f07961c7c56982a926ba1a1c57d871300ea0cdc55d800300221b54583404f81022a5c04b8aa900a6013c5848095160a195c56982b5011e2c1c1ae83331bae1d8455d867902ae1c2c91f8afa812f013c5848095160a195c5698053152e0ccc14f8aba809f003c0e58ae1009e003c0298097012a2c141ba86790dc62bec22c8ad2812f02040078053012e013e0278b06812f14243c9409580a6003c2a3808f160d024e0278ae0811f013c040cae10396003a027c04f07020e94040800f2842250457d8b0501262c242909361128e2b4a027c50306d6014c04d805307020e940078787009e2bec28d81b1036605d4076808f16123e641e58b0525362a5c0ab87610091023e3c383810fba146c0d8817510fa0e9404c844d0e0e029455d868724e22b4a027c51b070206c40ba81b3001e141424c80530102140c1b588c51f320c4404b816f20de1de402781990c8602542a0923516120eac7b194428103140c1b5800f01022c2438f8723160a2b8421a805301421e1c3ee82f115a62a5c28d806b0d0a023c3b0816f15f50286007808116121c7c58285030e462b8421a805306d6026e3bd90690e1e1ba412f917515510206370800f01021cac04cc09315f650840298ae101322aa454b868504aa0ccc569409986e60264267828f0fb61aa455d4099871e14748ba887d0f0e113438393db15760bec1a98ad281272b84281929315a6024c02980950ef21f6c43694912392512a04ac6a91e6e2aea049d29315a60ad409e923b031a372c199868481031bfc583850306d61cbc582808115f6137c32592930c86028c3af8ad281030daca10930300a621b4834906101024cc4569408fa842014c007871f0e462c14570929b07024fcc0ab831f152e1d84569408d811a00640888727017502360468d390e4a34ea046c72b0e5235f2045c1cb1a41016e5768c910546345a028c05122f9013e281849909b61444258831126a1011e070804703862cca023c047186603840e48aa900b6013c611407d81da05d49b8830f0672078c2df405b86ba038470887870ef60ab462292930ca2317a027caa918660e0407083cb18be013c62e85470e4a014c5d0805b0f0e1dec993812f189e164c622405b8a3638dc73f81b101da4ee4602404f955230cc28182a30f9630140eb8ba0808f072c070402f88fe141c41e85c4801b155c8a4400b8a0e493a000c04701620d3c19e80010bea2692002c0dd037e071c045800b0a464d14002800d02ae023c017806500b6013c063405b9c2202f2027c7870ef6026c465402f81ee04240178794801b013c00c4005837e002c9a2805b000a03741b981c70116008c1ae800d10ea21dc3a6874f074e01f40ab809324c207dc0464093a68a03741b98115014207a499c8df304b216dc86a810705360b8c0a282b90b5a119a03ed2d10129003600681bf00b603740e3802300fa41bc3f786430bea1d4c066407d8172043c32a8104801b002c06e81c7018a008c15a839d0f221a8c352807d0019023639b825080fb0dcc83787ef0c8617d417282490e89016e005934501ba0dcc0df81c7004603dc03e80eb01960e2c017878700b60e743c8851b0d4a06c40ba9443011a1b24980906f0ff203f202dc1c701ba00bc3c381bf01ee3844084402f804645d403e400b81ba0dcc16181bf038e008c049800b01de03dc03e80b501d6140c1b5851d005e0424979868b10fa2204552877b20d21e2c98082e6805f0e3c02d400b812603740df80c50046002c05c80ab021e195c082800d856a0dcc011802f01a5002e0df80dd0126046c1b9800b01ea02cc00680f900b70ad46c2887d2635002e06e809306e6031400580a9001a040c15a80d1005f02840f49339042a08f2006c44122ea1f72005c09301ba016c1b9800d056a00bc08a800b02e500be06282b70bb60ad41a48df32672420c3f485b7028a17b4017400d9b0a21f43c3931112860a14006405b81ba0dcc0868141051e045402d80768127008c0888093037e046c05680650116140c1ae80dd009e055c04c870b034e026e05f809a813303741b9808b009e055c04c91410a060b0c08f80d50bea0024086908f0ae6051423340d58a3a1b541ae8e6b0a8a21b4188803920ca074c17e40cd81b6033406c865501a9022e04580dd838e01ca045c0dd0902022c04dc29b00c1022e062816b02ca176c045814881330ae48a1408d811a0284112404f80ba008c87d873b0c8617d408b80610ea6013a04ac3450215024e0e3801880bb008c0884059837e0192029c0530136) (ReplayFast.packedGroup 6 0x3e5a06cc58f01160356329800481a7155c2ad91a1234d02ee0059004811702ec81d800b800a14fc04580050b1a162c05d85910b1e175c0058fcf1ffe40dc16780bf8ea6014a005c00b017e034c00890352016016448f40d38966065c060408b81760014045853f1ffd022e002858b0b1a175406980530116364a069c58d0b2202ec002853f1f9e0b3c81b4035806a369c94740d19e66194c066c0952055032e29f8004818f3f34a59902c818b179c14085ab0c4103068058f29012a407a05fc71b249502ee2eb80bb017b004400c802a8177162c2c7846f0016001205ccf35205a025480e40b58266000a059cf4b289502c6012853f01373ccc815809b208502be3de937e80f723c4122860f06ee056c19640218abe008403d827e8153438c0024017807a04cc0548245009e005c5fc8bc925262c72056c20d0c32430c1b982fe8157147c33f9231228902a644e8bd6814b45d443e40a380960f7c28281a8803311cc00c40a187fa006204fc3fb0031026e1fc801881330fdc00c409787ea006204ac3f30031024e1f88018811f0fbc00c40698a4601a2044c50d0111022e02d94748103151c002407f8a320d5203ec48310f61e7203dc4950ae5018624a806080eb03940024073a4260196283800480c30084002405f973a001202ec51f0009016e2848004804b1054012801880b30f0400c40578a060dac3249303091e21cc43a88090e9a12840d383bf013d006600c8d17007b072c002401d8c5e09fa00cc01900720e9402d4019807200641528002803330fc0278b6f000a00641d085490702007401e87db20ca384467a83cb1a8e35244a08cce803b00ec1b99105003a1e1c84d8d48803b00ec708801d19e900f601e8052803300646a5403d800a21444348d47079633d200cc02b054a30fc00c8d4917be00f401c83a500a60dcc0f4805b07621d0a01ec02b009e00f467a8b6f0546324431d8bde805700e40014019800a00e41d2804f00ae00646a1802b16dd015e02780571a8e00e40028aed16de195c1518cf519221aac3ed93c717be0ccc02940579062001202ac02f0c21004e21086d92116183c1bb9211249e037c2548012809f070c002403983920012015c02b252633d2015cd47009e0b043ed802b00724f1c68b403985821de401c8aa315862b6c548876102ae0d1201cc0f325ad00ae6488d47009e0b043bc803b0732015401c91c7197600ac615403985de2a8c01c8ac280ab351c16087db00aa4f1c56d40559a8e0b043bc812e809f50ec43e94951a8d00e667a8399007600ae882801c80331bfc0e181c916de006400140299c1e4fac71b402389a620d200ac3dd2872005200cc0111a96471c3bc90651cfe32445ef87250a12017c7088cf4802b19a419f400f841e044c2af4009814e11f40c540058056000c0df802300ca0054029801900c2003c004829f0009003e02e800f017a0504070849f039d00560118019001e02f402e807b000b0014070400f804600540e68023001e01ca011c1c70056000a00acfcb037e000c00481c105460062007c0150006071c00c82b5001e01941c080390052008c056851d27b6250c6c8870902ea1a1c93882850011003e00a800e80530054001805d10fa41840144039802a000c01c805c8047005400181c70032017415a81bf00ca0e0401183e702ea383c01cc78720ca00a66c281cf06e60382011c0150006017428181bf00ca146c0e3801907020d7c01182c301761cdc0278499062241bc0308643246a07c412840259dc600940148f268043141c2108020806f0324008400f838606fc007402987ea3caa012c4010ecd00160e4800480274ccc1ef906d0751004606380930392000c01480531a420044009803719f9004e06380030022348402c80c70052014c5f3837d0a8e357c281835d1c22146c0be8787294e1dec834815726fe1c3c62280bf03d20bb43758df4802334846ae80111ac2004c03a80c70052014c0e1839d16ea00941c0851b00ae357a009c0111ac2031c0148053063e33f45f3839d004a0a941518c4500363252008c02900a60d7428c868900220c7c15282a319fa2f9c6228c950026006a014c2c30052022c063402980a6031c0e480c7000600a40e18b75070201f46ae8be700723544993877920ca431471b8c9501da23c4047403990b6031c01c805480fb031c0e18b750702000c1e68941054635846af84c5192900a61d28cfd063600a403a405f841e0e649ed807d128501561528c4500362f9a01bc2a3054a32541a98c44805300dc0148cfc806f031c04981c316ea0154029808126ba3542014c0931a42015402980c7006e357c0e18b750392000c39285090796358402f8d51264e1de483293db054a05d40148c4480bf031c01cc7251052023a01bc0c70396015402980c71a4200e41e58cfd010200dc6a840399a42358402a805307060d941d387dd0fb6419436a8a25018e140c03f8329093a0f2401c81590596017c3db81c30a32000c05782570bd22dd489280f080ab024c02a8d208127072c0634037818e00dc0a78d5f0c864cb462282a50129015606385471abe015400182a50546311464a837303860a3c5ba40819a4202040638093012b0724001408186fa0d74040922481270c6c0298be702de19cc176808f854a3112040d065018e384402c407599fa34846ae80c70386)))) (q (q (ReplayFast.packedGroup 6 0xaa047d1c70055023601c9098810b017416440839e2200aa040d2e1005501e6854802a80eb43140154061855a00aa02cc05d08c5012e01c8db2808f020c0154033854a00aa013c0f30055008e064802a803700e40734019825200aa00ac2a30055003e0118027001e005406580c500ce005e0058175005600441c08e0f0f0e1dec8e340158056003c00a80b901ca03e406c8011238e0a8c3bc849f18f5005602e8079001e005400c801700222fe407e8bf6802f2fe401580171e6e1d1a00ac00f0052006c00a80d50056004428e82a30066262406780e3102a1e0c2fb85f90b4e21dc3b2863520dd00a6427802a803703f406a401980ba00ac03c800f0032006c01480fd054a317a014c02b054a317200dc05d00f2003c00d8d810c764a4c688401b8032003c07e8381009638440148d12803301740158079001e0e040088015048a006c00c80471a261f34071831b0bea1d74029404780ba01e400d80110056147427f824504ee471c06480e3009605fc40a80330f961de42fa85f70bf20e544eb85a71496084c3b283370c66025200cc02b1b0224ec688401580560a94023400f80ba00ac00a80c500f22e2c03280f1171a2c7407b82a50fba2ccc1518b4100c2014c428942116b62dec0c1800f11e1005658e801500ce021200ac02b00220a8c5a091c70ef61f743bf87ff163a018c064801900ea2dec00a8059087e023a03ac7cf0202014c00d885116b501865c5835316b6029461e403387061c2443e941d22ea014a013c02b00462e240198d7f0546329c01380610022027c31d8bf480c335fc1d280d901ba2fd439787db0c760ddc3078d0f1bde21440304027804e00aa019c02b00460e94019803900460e9403a80971af901d60158023074a01d4008886701c618bc5fa85f50852030203ac3a501b202dc38680ee804700f40158d3916ce01d40088501010234f407280f919da322c28d8e11015e1e1c619877b05ee008a040c02b16ce1bfc1c7851d019a016c04080bb00a6022c0978901001501d65b380651a72031406c80f1011a03f469e40158176016c045801500e9023e215808e819b00ac69d8d3d019a2d9a06ac853005503363b880bf8056038c97089fb1a7a2d9c2fb85f90ef21e0c28e838f20c221dc38487070ed641ba047c02b238e1e0c43b877b0fba2c745c5801b20de2d6c3218851017d011601c8045011d03060158039238e1dec3ee886700662e246878245013e21449a3909900a502de01586e10e5e4404433409781f6223a03ac08b001606540504073805a217405b8072804b429c8b480968003031403a80250c2602a401c8001012d009603280c501e203bc021802480eb0304069946700de00e406980eb01de02dc038862f00e900160728004810f034404340b1818a048204bc40d012d028e0338466813703145494099818a4842018c19d0061024e02d84a280db183c3d8406183d2014a025d0650fb61e1c31e92a700a5010658e80630852210a01fcbd30bfe2f42011c023055900d60ca800a800700e4086800280631b74030402386ba0422005c0230126008c01f80310096002c361904f019a08c40208fb901aa451c01a404ba0a2043c8154041832e00c201fc023012e00e4011903b0082019400084dd0161008e018803f032e008c06c80a2807f0314018819700963ee485b83e107be166424c904f006b3f6c01f8fa68063026404d902b014220dc7dc806d1e663dbc018810f20a2002c36194b9209e00d47ed90fd025a3fbc96a8756806b3ccc0968034821f12f47dc410d98be0a9469e410b80721a12084c36b1a750336205854c8157227c8ec4093a056024c80d408fa2be02aa028c08f00a20092060c065018a493a04cd03b1e66026481540a1a0360334799402180ba02c2000c03b011e013c022806501d6493c03886af0b160004010408f81820284792808f1e4d0286060809901424022049c093208502b6207840d014e494204fc381238e1f343bc8d7f27ae343a04bc09f2016402404b9010813f027c80f80932065027e047809f2041001605680048147028c0024107a4920012055c0ab000900860108004803b0074002405780ae001202ac05500090416181800480fb01f4002402380460012081d1450009005600a8004805f00bc0024101a66a001203cc079000903f63bb800481f7131400240f98c8e001207bc411000903d62f7800481e3121c00240ef84fe0012075c611000903961e5800481c31ae400240dd8d56001206dc0fb000903664a2800481a7171400240d18e360012063c7290009031623f800481771c9400240b98e3e0012058c5410009025622d862681171e74002406f81620012033c4830009010602080028017178c00590a08087178c005923280830064008400b8176175c045800b0b22163c2c5858d0082407482a8fdd00864a3c3c787e300ce3e4423080b9205a414c117926b1fe1019e05c902d045e3fc42d88dd48083022c00580050bae163c068806f01b2175400580bb0b2208bc7f78fdb00ce52cc020878f0fc6081c8aa82ef1cfa40c2037c0d90116002c05d800508fe175c2c58591002210ec04a878f0fc621340378461018e08bc0a18f57018a3dca063c5d70016022c2c780d10009025606394b3012a3dec7a881431e3901be00585d70baa3e1c04a8f15045e3df4037915501a6) (q (ReplayFast.packedGroup 5 0x6ac0c78198800f02ec01e8007003603643978009005e017c317810a8013001c05d806722da00340564007807a4efc00380d300120044030877920ca034c01e80130015002600780bb0e5e146c005865500124194019810b007201ac611400b802234ec02e80b8800f02ec407861700ca0364058872e8003000401e800b000e06ac0088d3b01021de43c1906510ee006403a8c8a8033003c69d801104ee02fc05c90890bea014c12280188017002c00b80110046032c01a80cb0126009c8e580a0804f032c7b740178022008c05e8f65008a0142005c05b000e019c06d808b018e004469e800f00b6022c063806701b6002c695851b0046140436b838f05821a2494992d7292a1de4076802710fa220440981a30f16055c7078175002e028c31685bb0b720c5463b401781760ddc00b848d092203fc3dd93091032411c07a842d0862129c80640178176031c044810518ce0c2c074400b801e34f41c792d700fe03b420c8102800f001c005805b01a2022c005800701a2005a00cc08d268d002e003800b070238dc0769347001e002c70883a50052140c21a80b5016e1304029401380ce146c71980ed020d002e8328008800f02ec1d280070e5e0024832801327b6250c0ba80ed00fa002a009c0bb074a001c39780130116135c05980ed00f9004e05d83a5001241943978381001605d470740098ef2023c0084007801e1b64003831f06420044047877900a64184a4a80d500ee344a003c381012a0042000c0d9007a0002002c37309824cdc03b80050471000605d804100ca031406080090002034430780130132067406f80731da234f45fc80b3012200646ce4001817600243978001000e03bc0008065013616b4023809e800f02ec0038421018a037c06b8059005a010c075807100dd002605d800f00da1cbc01f80410012005432a806900ae2fa464d80871a0101a600a801d195100fe034925f116100262108065007e2f64004800f1a5a13f40bd8459198e33c404280770ec2375c64681570c8601d43b6907c807f003c28d80c50856038416f805720ca00fc04b8e11190e347c674406d80ca183c04c80d7084201b484580d10182031407580ed017601045fc80a7016602ac04e40b3801e146c00a80b306421954689805300ee32aa04ec00f1a5e06b40bd8cf31992027429c87608183003c96b80ed01d502ee359800e816b31ec00a8cec801f013c007405d802208ac61940418db61b64397402b808200aa01cc0390169004e02e8012806f00dc01540558072015205cc0e3005500be01c802e816f2274015406380c600aa057c8430055027e02e81e6812f449401540958f9a) (ReplayFast.packedGroup 3 0x194010800316f62d9c27e80050e5e2e340198b332116190c0244005807a003c000804f00062dec5b3803b01b62e2c94d854b0c9250840ab8b5b00f2014c0028b32800700f400080650042013c5b38003002a00745a04003817600f4007800116ce1cbc5c683cd00c6100c02940018002001c0078009007a03ac07692d700aa0314077802501b6000a004c009003600dc7b740098096005a003c001000e002401e801b00ce036c0058003001e020c96b4009807a0024005c0a70071002608580d9000e0154376860300ce036c41080eb001e03b408c92d717f21744018855f07a247bc0548219009a002410782328013))) (q (ReplayFast.packedGroup 2 0x2d9c003800f0012186c00587db20c2007a005c00f000211040158b5a8013003c0008009001600cc00393c70e0a21f43bd8b1d1666014c0f4844106ba018405280af16b600445c58dd900f50026004800b8706001a004c0010fb641843828b8c800f00045c640058d122e32001c017017600f40078001009e) (q (ReplayFast.packedGroup 1 0x36c5c582df00ae2dea003c001000a0044047877b0f061f7443b800716b600545a08b1d0c5e03ec21480c2800f11040074005801e00040028001007a) (ReplayFast.packedGroup 0 0x4f000200f45b3800f0002001400380c50006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36985 : (runProg 6 (evenMask 217) (s36985,get4 s36985 0) p36985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 57] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h14 h20 h24 h43 h44 h56 h64 h76 h80 h92 h99 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u107 := (R u43 Z2189 43)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s36985 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R (R (R Z7713 u44 44) u92 92) u108 108),(R u1 Z3 1)⟩,⟨Z933,(R (R Z4540 u56 56) u120 120),Z933,Z933⟩,⟨Z1837,Z5420,Z1837,Z1837⟩,⟨(R Z2758 u56 56),Z6182,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3885,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u24 Z1155 24),(R (R Z4780 u56 56) u120 120),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 Z2060 103),Z5531,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2996,(R Z6496 u92 92),Z2996,Z2996⟩⟩,⟨⟨Z329,Z4246,Z329,Z329⟩,⟨Z1381,(R (R Z4894 u56 56) u120 120),Z1381,Z1381⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z5689 u56 56) u120 120),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3228,Z6666,Z3228,Z3228⟩⟩,⟨⟨(R u76 Z539 76),Z4394,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1556 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2528 49),(R (R Z5871 u56 56) u120 120),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3456,(R (R Z7130 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R (R (R Z7776 u44 44) u99 99) u108 108),(R u65 Z27 65)⟩,⟨Z983,Z4602,Z983,Z983⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5449,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z6268 u44 44) u108 108),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u76 Z184 76),Z4000,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u24 Z1204 24),Z4802,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2157 u44 44),Z5578,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3034,Z6546,Z3034,Z3034⟩⟩,⟨⟨Z354,(R (R (R Z4298 u20 20) u56 56) u120 120),Z354,Z354⟩,⟨Z1426,(R Z5206 u20 20),Z1426,Z1426⟩,⟨(R u109 Z2411 109),(R (R Z5721 u56 56) u120 120),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3297,(R (R (R Z6832 u44 44) u92 92) u108 108),Z3297,Z3297⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4427,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1594 93),(R (R (R Z5323 u20 20) u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2576 49),Z6006,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3503,(R (R Z7250 u44 44) u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R (R Z7819 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),Z4672,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1950,Z5474,Z1950,Z1950⟩,⟨Z2942,(R (R Z6375 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u14 Z249 14),Z4030,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1304,Z4827,Z1304,Z1304⟩,⟨(R (R u43 Z2211 43) u44 44),Z5603,(R (R u43 Z2211 43) u44 44),(R (R u43 Z2211 43) u44 44)⟩,⟨Z3079,(R Z6582 u99 99),Z3079,Z3079⟩⟩,⟨⟨(R u80 Z390 80),Z4328,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1489 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2482 u108 108),Z5752,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3321,Z6924,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4469,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1723,(R Z5350 u20 20),Z1723,Z1723⟩,⟨(R Z2649 u56 56),(R Z6058 u92 92),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3566,(R (R (R Z7515 u44 44) u92 92) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,(R (R Z4717 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u103 Z2013 103),Z5506,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2976,Z6412,Z2976,Z2976⟩⟩,⟨⟨(R Z294 u78 78),Z4194,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1353,(R (R Z4855 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u109 Z2321 109),(R (R Z5648 u56 56) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,(R (R Z6632 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u14 Z478 14),Z4360,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1505 29),Z5259,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2511 113),(R (R Z5813 u56 56) u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3373,(R (R (R Z7002 u44 44) u99 99) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R Z904 u20 20),Z4506,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1761,(R Z5380 u20 20),Z1761,Z1761⟩,⟨Z2678,(R Z6126 u92 92),Z2678,Z2678⟩,⟨Z3618,(R (R Z7590 u44 44) u108 108),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3710,(R (R (R Z7734 u44 44) u99 99) u108 108),(R u1 Z11 1)⟩,⟨(R Z958 u20 20),Z4550,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1860,Z5430,Z1860,Z1860⟩,⟨Z2777,(R Z6198 u99 99),Z2777,Z2777⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z3958 u56 56) u120 120),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1164,(R Z4784 u20 20),Z1164,Z1164⟩,⟨Z2069,Z5537,Z2069,Z2069⟩,⟨(R u43 Z3005 43),(R (R (R Z6508 u44 44) u92 92) u108 108),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z334,(R Z4254 u20 20),Z334,Z334⟩,⟨Z1402,(R (R Z4900 u56 56) u120 120),Z1402,Z1402⟩,⟨(R u109 Z2358 109),Z5699,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3235 u64 64),Z6690,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4405 u56 56) u120 120),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1566 29),(R (R Z5307 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2532 49),Z5974,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3463,(R (R Z7152 u44 44) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R (R (R Z7780 u44 44) u99 99) u108 108),(R u65 Z31 65)⟩,⟨Z988,(R (R Z4607 u56 56) u120 120),Z988,Z988⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5453,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2830 103),Z6284,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z190,Z4004,Z190,Z190⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R Z4809 u56 56) u120 120),(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨Z2179,(R (R Z5582 u56 56) u120 120),Z2179,Z2179⟩,⟨Z3047,Z6554,Z3047,Z3047⟩⟩,⟨⟨Z360,(R Z4304 u20 20),Z360,Z360⟩,⟨(R (R Z1439 u12 12) u20 20),Z5210,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨Z2435,Z5733,Z2435,Z2435⟩,⟨Z3306,(R (R Z6856 u44 44) u108 108),Z3306,Z3306⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4443,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u80 Z1642 80),(R Z5328 u20 20),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2587 49),Z6016,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3524,(R Z7291 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3813,(R (R (R Z7826 u44 44) u64 64) u108 108),(R u65 Z64 65)⟩,⟨(R u93 Z1077 93),(R (R Z4696 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1964,Z5479,Z1964,Z1964⟩,⟨Z2958,Z6382,Z2958,Z2958⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z4035 u56 56) u120 120),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1316,Z4837,Z1316,Z1316⟩,⟨(R u45 Z2299 45),Z5607,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3099 u108 108),(R Z6594 u99 99),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z402 u88 88),Z4336,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1493 93),Z5236,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2493 49),(R (R Z5784 u56 56) u120 120),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3331,(R Z6950 u99 99),Z3331,Z3331⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4478,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1735,(R (R (R Z5359 u20 20) u56 56) u120 120),Z1735,Z1735⟩,⟨(R (R Z2653 u20 20) u56 56),Z6070,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩,⟨Z3581,(R (R (R Z7532 u44 44) u99 99) u108 108),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1140,Z4723,Z1140,Z1140⟩,⟨(R u103 Z2027 103),Z5512,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2983,Z6420,Z2983,Z2983⟩⟩,⟨⟨(R Z298 u78 78),Z4202,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1357 u92 92),Z4859,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2325 109),Z5656,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3182 u64 64),(R (R Z6640 u44 44) u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z495,Z4366,Z495,Z495⟩,⟨(R u29 Z1509 29),Z5265,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2515 113),(R (R Z5847 u56 56) u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3384,(R (R Z7016 u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z920,Z4511,Z920,Z920⟩,⟨(R u43 Z1774 43),(R (R (R Z5399 u20 20) u56 56) u120 120),(R u43 Z1774 43),(R u43 Z1774 43)⟩,⟨(R u49 Z2688 49),Z6138,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3635,(R (R Z7612 u44 44) u108 108),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R (R Z7748 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z968,Z4564,Z968,Z968⟩,⟨(R Z1867 u99 99),Z5436,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R Z2781 u120 120),Z6218,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u76 Z175 76),(R Z3988 u20 20),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1193,(R Z4789 u20 20),Z1193,Z1193⟩,⟨(R u109 Z2115 109),(R (R Z5547 u56 56) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u43 Z3016 43),(R Z6526 u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4263 u20 20),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1408 u92 92),(R Z5193 u20 20),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2382,(R (R Z5703 u56 56) u120 120),Z2382,Z2382⟩,⟨Z3259,Z6723,Z3259,Z3259⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4410,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1580 93),Z5312,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2552 113),Z5990,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3489,(R Z7166 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3767,(R (R Z7796 u64 64) u99 99),(R u1 Z36 1)⟩,⟨Z1031,Z4618,Z1031,Z1031⟩,⟨Z1930,Z5459,Z1930,Z1930⟩,⟨(R Z2835 u120 120),Z6352,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u1 Z201 1),Z4010,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u29 Z1255 29),Z4813,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2185 u108 108),Z5587,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3051 u107 107),(R Z6566 u64 64),(R Z3051 u107 107),(R Z3051 u107 107)⟩⟩,⟨⟨(R u24 Z369 24),Z4314,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u29 Z1473 29),Z5217,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5743 u56 56) u120 120),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3313,(R (R Z6867 u44 44) u108 108),Z3313,Z3313⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4453 u56 56) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5336 u20 20) u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2591 49),(R Z6028 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3547,(R (R (R Z7363 u44 44) u99 99) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R (R (R Z7832 u44 44) u64 64) u108 108),(R u65 Z68 65)⟩,⟨(R u24 Z1096 24),Z4706,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1971,Z5491,Z1971,Z1971⟩,⟨Z2965,Z6390,Z2965,Z2965⟩⟩,⟨⟨Z270,Z4041,Z270,Z270⟩,⟨Z1323,Z4842,Z1323,Z1323⟩,⟨(R u109 Z2313 109),Z5620,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3104 u92 92) u108 108),(R (R Z6602 u44 44) u108 108),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z446 65),Z4350,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1497 93),Z5246,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2499 49),(R (R Z5798 u56 56) u120 120),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3341,(R Z6958 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4488,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1751,(R Z5364 u20 20),Z1751,Z1751⟩,⟨Z2664,Z6082,Z2664,Z2664⟩,⟨Z3589,(R (R Z7546 u44 44) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1145 u88 88),(R Z4768 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2041,Z5518,Z2041,Z2041⟩,⟨Z2987,Z6428,Z2987,Z2987⟩⟩,⟨⟨Z305,Z4220,Z305,Z305⟩,⟨Z1362,Z4869,Z1362,Z1362⟩,⟨(R u45 Z2330 45),Z5661,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3199,(R (R Z6648 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨Z505,Z4372,Z505,Z505⟩,⟨(R u93 Z1530 93),Z5278,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2519 113),(R (R Z5863 u56 56) u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3413,(R Z7030 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z924,Z4525,Z924,Z924⟩,⟨Z1821,(R Z5410 u20 20),Z1821,Z1821⟩,⟨(R u113 Z2714 113),Z6150,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3644,(R Z7626 u64 64),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R (R Z7752 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z972,Z4584,Z972,Z972⟩,⟨Z1871,Z5442,Z1871,Z1871⟩,⟨(R Z2786 u120 120),Z6244,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z180,Z3994,Z180,Z180⟩,⟨(R Z1198 u88 88),(R Z4796 u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2136,Z5558,Z2136,Z2136⟩,⟨Z3026,Z6538,Z3026,Z3026⟩⟩,⟨⟨(R u103 Z345 103),(R Z4276 u20 20),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1412,(R Z5199 u20 20),Z1412,Z1412⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5715,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3291,(R (R Z6772 u44 44) u108 108),Z3291,Z3291⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4418,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1590 93),(R Z5316 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),(R Z5996 u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3496,(R Z7206 u99 99),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,(R (R Z7801 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R Z1039 u92 92),(R (R Z4660 u56 56) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1940,Z5463,Z1940,Z1940⟩,⟨(R u113 Z2927 113),Z6364,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4014,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1287 93),Z4819,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u43 Z2203 43),Z5597,(R u43 Z2203 43),(R u43 Z2203 43)⟩,⟨Z3061,(R (R (R Z6575 u44 44) u99 99) u108 108),Z3061,Z3061⟩⟩,⟨⟨Z383,Z4321,Z383,Z383⟩,⟨(R u93 Z1485 93),Z5221,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2471 80),(R (R Z5747 u56 56) u120 120),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3317,Z6903,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z757 80),Z4462,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5341 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2612 113),Z6038,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3559,(R (R (R Z7382 u44 44) u64 64) u108 108),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z87,Z3830,Z87,Z87⟩,⟨(R u24 Z1107 24),(R (R Z4712 u56 56) u120 120),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1975,Z5501,Z1975,Z1975⟩,⟨Z2970,Z6396,Z2970,Z2970⟩⟩,⟨⟨Z285,Z4046,Z285,Z285⟩,⟨Z1341,Z4848,Z1341,Z1341⟩,⟨(R u109 Z2317 109),(R (R Z5643 u56 56) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6612,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z4355 u56 56) u120 120),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1501 29),Z5253,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2507 113),Z5808,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3355,(R Z6984 u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4498 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,(R Z5371 u20 20),Z1756,Z1756⟩,⟨Z2674,Z6094,Z2674,Z2674⟩,⟨Z3613,(R (R Z7550 u44 44) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1149 24),Z4773,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R (R Z2053 u39 39) u56 56),Z5523,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2991,Z6440,Z2991,Z2991⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4237 u56 56) u120 120),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1369,Z4875,Z1369,Z1369⟩,⟨(R u45 Z2334 45),Z5671,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3207,Z6654,Z3207,Z3207⟩⟩,⟨⟨(R u43 Z525 43),Z4381,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1552 u78 78),Z5284,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2524 49),Z5867,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,(R (R Z7088 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨Z928,Z4536,Z928,Z928⟩,⟨Z1828,(R (R (R Z5414 u20 20) u56 56) u120 120),Z1828,Z1828⟩,⟨Z2751,(R Z6166 u64 64),Z2751,Z2751⟩,⟨Z3656,(R (R (R Z7690 u44 44) u92 92) u108 108),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,(R (R (R Z7714 u44 44) u92 92) u108 108),(R u1 Z4 1)⟩,⟨Z934,Z4545,Z934,Z934⟩,⟨(R Z1840 u44 44),Z5422,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2768,(R Z6192 u92 92),Z2768,Z2768⟩⟩,⟨⟨(R Z163 u12 12),Z3886,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u24 Z1157 24),Z4781,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u103 Z2061 103),Z5532,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2997,(R (R Z6498 u92 92) u99 99),Z2997,Z2997⟩⟩,⟨⟨(R u103 Z330 103),Z4248,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1382,Z4896,Z1382,Z1382⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5691,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3232 u64 64),Z6668,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u76 Z541 76),Z4396,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1557 29),Z5304,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2529 49),Z5954,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3458,(R Z7136 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3758,(R (R (R Z7777 u44 44) u99 99) u108 108),(R u65 Z28 65)⟩,⟨Z984,Z4604,Z984,Z984⟩,⟨(R u109 Z1905 109),(R (R Z5450 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u103 Z2827 103),Z6270,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u76 Z185 76),Z4001,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u24 Z1209 24),Z4803,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R Z2158 u44 44),Z5579,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3038,Z6548,Z3038,Z3038⟩⟩,⟨⟨(R u24 Z356 24),(R (R (R Z4300 u20 20) u56 56) u120 120),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z5207 u20 20),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5722,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3300,(R Z6835 u92 92),Z3300,Z3300⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4428,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1595 93),(R Z5324 u20 20),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2578 49),Z6008,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3505,(R (R (R Z7258 u44 44) u99 99) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,(R (R (R Z7822 u44 44) u64 64) u108 108),(R u1 Z45 1)⟩,⟨Z1065,(R (R Z4693 u56 56) u120 120),Z1065,Z1065⟩,⟨Z1953,Z5476,Z1953,Z1953⟩,⟨Z2946,(R (R Z6376 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z255 14),Z4032,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1307,Z4828,Z1307,Z1307⟩,⟨(R (R u43 Z2212 43) u44 44),(R (R Z5604 u56 56) u120 120),(R (R u43 Z2212 43) u44 44),(R (R u43 Z2212 43) u44 44)⟩,⟨Z3080,(R Z6586 u99 99),Z3080,Z3080⟩⟩,⟨⟨Z392,Z4330,Z392,Z392⟩,⟨(R u93 Z1490 93),Z5233,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2490 49),(R (R Z5757 u56 56) u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3323,(R (R Z6925 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4470,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1727,(R Z5351 u20 20),Z1727,Z1727⟩,⟨(R (R Z2650 u20 20) u56 56),Z6062,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,⟨Z3569,(R Z7520 u92 92),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3857,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1128,(R (R Z4718 u56 56) u120 120),Z1128,Z1128⟩,⟨(R u103 (R Z2024 u99 99) 103),Z5507,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2978,(R Z6414 u99 99),Z2978,Z2978⟩⟩,⟨⟨(R Z295 u78 78),Z4196,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1354 u92 92),Z4856,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2322 109),(R (R Z5649 u56 56) u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3176,(R (R Z6634 u44 44) u108 108),Z3176,Z3176⟩⟩,⟨⟨(R Z483 u12 12),Z4361,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5261,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2512 113),Z5815,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3375,(R (R Z7008 u64 64) u99 99),Z3375,Z3375⟩⟩,⟨⟨(R Z905 u20 20),Z4507,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1762,(R Z5381 u20 20),Z1762,Z1762⟩,⟨(R Z2679 u120 120),(R Z6128 u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3619,(R (R (R Z7598 u44 44) u99 99) u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3715,(R (R Z7741 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R Z959 u20 20),Z4551,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1863,Z5432,Z1863,Z1863⟩,⟨Z2778,(R (R Z6206 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3982,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1186,(R Z4785 u20 20),Z1186,Z1186⟩,⟨(R Z2082 u120 120),(R (R Z5538 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3006,(R Z6512 u92 92),Z3006,Z3006⟩⟩,⟨⟨(R u103 Z335 103),(R Z4256 u20 20),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1404,Z4901,Z1404,Z1404⟩,⟨(R u109 Z2360 109),Z5700,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3237,Z6694,Z3237,Z3237⟩⟩,⟨⟨Z550,(R (R Z4406 u56 56) u120 120),Z550,Z550⟩,⟨(R u29 Z1567 29),(R (R Z5308 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2549 113),Z5976,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3465,(R (R Z7154 u44 44) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R (R (R (R Z7781 u44 44) u64 64) u99 99) u108 108),(R u65 Z32 65)⟩,⟨Z1018,(R (R Z4608 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1924,Z5454,Z1924,Z1924⟩,⟨Z2831,Z6286,Z2831,Z2831⟩⟩,⟨⟨Z194,Z4005,Z194,Z194⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),Z4810,(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,⟨Z2182,(R (R Z5583 u56 56) u120 120),Z2182,Z2182⟩,⟨(R Z3048 u107 107),Z6558,(R Z3048 u107 107),(R Z3048 u107 107)⟩⟩,⟨⟨(R u24 Z363 24),(R Z4306 u20 20),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u29 Z1468 29),Z5211,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z5734 u56 56) u120 120),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3309,(R (R Z6863 u44 44) u108 108),Z3309,Z3309⟩⟩,⟨⟨Z724,Z4449,Z724,Z724⟩,⟨(R u80 Z1648 80),(R Z5330 u20 20),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2588 49),Z6019,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3525,(R Z7311 u99 99),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3816,(R (R Z7828 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u93 Z1082 93),Z4700,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1965,Z5480,Z1965,Z1965⟩,⟨Z2959,Z6384,Z2959,Z2959⟩⟩,⟨⟨(R u14 Z264 14),(R (R Z4036 u56 56) u120 120),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1317,Z4838,Z1317,Z1317⟩,⟨(R u45 Z2302 45),Z5608,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z6596 u99 99),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u1 Z408 1),Z4342,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1494 93),Z5242,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2494 49),(R (R Z5785 u56 56) u120 120),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3333,(R (R Z6952 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4479,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1736,(R Z5360 u20 20),Z1736,Z1736⟩,⟨(R (R Z2654 u20 20) u56 56),(R (R Z6074 u44 44) u108 108),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩,⟨Z3582,(R Z7534 u99 99),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3868,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1142 u88 88),Z4730,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5514,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2984,(R (R Z6422 u44 44) u108 108),Z2984,Z2984⟩⟩,⟨⟨(R Z299 u78 78),Z4206,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1358,Z4863,Z1358,Z1358⟩,⟨(R u109 Z2326 109),Z5658,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3183,(R (R Z6643 u44 44) u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u76 Z499 76),Z4367,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5266,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2516 113),(R (R Z5848 u56 56) u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3385,(R (R Z7018 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z921,Z4512,Z921,Z921⟩,⟨(R Z1788 u39 39),(R Z5401 u20 20),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2693 49),(R (R Z6142 u44 44) u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3639,(R (R Z7613 u44 44) u108 108),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R (R Z7749 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z969,(R (R Z4574 u56 56) u120 120),Z969,Z969⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z5439 u56 56) u120 120),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R Z2782 u120 120),Z6222,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u76 Z176 76),Z3989,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1195 u88 88),(R Z4790 u20 20),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2116 109),Z5552,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3017,(R Z6528 u92 92),Z3017,Z3017⟩⟩,⟨⟨(R u103 Z342 103),(R Z4266 u20 20),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1409 u92 92),(R Z5196 u20 20),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5704 u56 56) u120 120),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3260,(R Z6730 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u76 Z593 76),Z4411,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1581 93),(R Z5313 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2553 113),Z5992,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3491,Z7168,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,(R (R Z7797 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4656,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1934,(R (R Z5460 u56 56) u120 120),Z1934,Z1934⟩,⟨Z2893,(R Z6358 u92 92),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z206 1),Z4011,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1278,Z4814,Z1278,Z1278⟩,⟨(R Z2186 u108 108),Z5593,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3052,(R Z6568 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u24 Z372 24),Z4316,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u29 Z1476 29),(R (R Z5218 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5744,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R Z3314 u120 120),(R (R (R Z6868 u44 44) u64 64) u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4454 u56 56) u120 120),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5338 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2602 113),Z6030,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3550,(R (R Z7369 u64 64) u99 99),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R Z7845 u64 64),(R u65 Z69 65)⟩,⟨(R u24 Z1098 24),(R (R Z4709 u56 56) u120 120),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1972,Z5493,Z1972,Z1972⟩,⟨Z2967,Z6391,Z2967,Z2967⟩⟩,⟨⟨Z276,Z4042,Z276,Z276⟩,⟨Z1327,(R (R Z4845 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u109 Z2314 109),(R (R Z5621 u56 56) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3105,(R (R Z6604 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z447 65),Z4351,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1498 93),Z5247,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2502 49),Z5800,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3351,Z6963,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4494,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1753,(R Z5366 u20 20),Z1753,Z1753⟩,⟨Z2668,Z6084,Z2668,Z2668⟩,⟨Z3591,(R (R Z7547 u44 44) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3876,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1146,Z4769,Z1146,Z1146⟩,⟨Z2043,Z5519,Z2043,Z2043⟩,⟨Z2988,Z6430,Z2988,Z2988⟩⟩,⟨⟨Z308,Z4226,Z308,Z308⟩,⟨Z1363,(R (R Z4872 u56 56) u120 120),Z1363,Z1363⟩,⟨(R u45 Z2331 45),Z5662,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3201,(R (R (R Z6650 u44 44) u64 64) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R Z510 u78 78),Z4374,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1531 93),Z5280,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2521 113),(R (R Z5864 u56 56) u120 120),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3417,(R Z7033 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z925,Z4526,Z925,Z925⟩,⟨Z1822,(R Z5411 u20 20),Z1822,Z1822⟩,⟨Z2731,Z6154,Z2731,Z2731⟩,⟨Z3645,(R Z7629 u64 64),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,(R (R (R Z7753 u44 44) u64 64) u108 108),(R u65 Z24 65)⟩,⟨Z979,Z4588,Z979,Z979⟩,⟨(R u45 Z1879 45),Z5443,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2787,(R Z6258 u99 99),Z2787,Z2787⟩⟩,⟨⟨(R u76 Z181 76),Z3996,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1199 u88 88),(R Z4798 u20 20),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2146,(R (R Z5568 u56 56) u120 120),Z2146,Z2146⟩,⟨Z3029,Z6540,Z3029,Z3029⟩⟩,⟨⟨(R u103 Z346 103),(R Z4278 u20 20),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1414,(R Z5203 u20 20),Z1414,Z1414⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5716,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3293,(R (R Z6799 u44 44) u108 108),Z3293,Z3293⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4419,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1591 93),(R Z5317 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2557 113),Z5998,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3498,(R (R Z7208 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,(R (R (R Z7802 u44 44) u64 64) u108 108),(R u1 Z41 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4663,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1943,Z5464,Z1943,Z1943⟩,⟨(R u113 Z2928 113),(R Z6366 u99 99),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4016,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),(R (R Z4822 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2205 43),Z5598,(R u43 Z2205 43),(R u43 Z2205 43)⟩,⟨Z3067,(R (R (R Z6576 u44 44) u99 99) u108 108),Z3067,Z3067⟩⟩,⟨⟨(R u80 Z384 80),Z4322,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1486 93),Z5224,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2476 80),(R (R Z5748 u56 56) u120 120),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3318,(R Z6906 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z758 80),Z4466,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5342 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2614 113),Z6046,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3560,(R Z7490 u92 92),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z88,Z3843,Z88,Z88⟩,⟨(R u24 Z1108 24),(R (R Z4714 u56 56) u120 120),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1976,(R (R Z5503 u56 56) u120 120),Z1976,Z1976⟩,⟨Z2972,(R Z6398 u64 64),Z2972,Z2972⟩⟩,⟨⟨Z286,Z4047,Z286,Z286⟩,⟨Z1342,Z4849,Z1342,Z1342⟩,⟨(R u109 Z2318 109),Z5644,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6614,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4356 u56 56) u120 120),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1502 29),(R (R Z5254 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2508 113),Z5809,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3357,(R Z6987 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4500 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1758,(R Z5373 u20 20),Z1758,Z1758⟩,⟨(R Z2675 u120 120),Z6102,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3614,(R (R (R Z7551 u44 44) u64 64) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1151 24),Z4774,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R (R Z2054 u39 39) u56 56),(R (R Z5528 u56 56) u120 120),(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨Z2993,Z6444,Z2993,Z2993⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4238 u56 56) u120 120),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1370,(R (R Z4885 u56 56) u120 120),Z1370,Z1370⟩,⟨(R u45 Z2335 45),Z5675,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3208,Z6658,Z3208,Z3208⟩⟩,⟨⟨(R u43 Z530 43),Z4384,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1553,(R (R Z5294 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u49 Z2525 49),Z5868,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3452,(R Z7094 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z930,(R (R Z4537 u56 56) u120 120),Z930,Z930⟩,⟨Z1830,(R Z5416 u20 20),Z1830,Z1830⟩,⟨Z2752,Z6170,Z2752,Z2752⟩,⟨Z3665,(R (R Z7696 u64 64) u92 92),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3707,(R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108),(R u1 Z7 1)⟩,⟨Z936,Z4547,Z936,Z936⟩,⟨Z1856,(R (R Z5427 u56 56) u120 120),Z1856,Z1856⟩,⟨Z2769,Z6194,Z2769,Z2769⟩⟩,⟨⟨(R Z164 u20 20),Z3894,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u24 Z1158 24),Z4782,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2063 103),Z5533,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2998,(R (R Z6500 u92 92) u99 99),Z2998,Z2998⟩⟩,⟨⟨Z332,Z4250,Z332,Z332⟩,⟨Z1383,(R (R Z4898 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u109 Z2356 109),Z5692,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3233 u64 64),Z6674,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u76 Z543 76),Z4401,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1564 29),Z5305,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2530 49),Z5958,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3460,(R (R (R Z7138 u44 44) u99 99) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,(R (R (R Z7778 u44 44) u99 99) u108 108),(R u65 Z29 65)⟩,⟨Z985,(R (R Z4605 u56 56) u120 120),Z985,Z985⟩,⟨(R u109 Z1906 109),Z5451,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2828,Z6272,Z2828,Z2828⟩⟩,⟨⟨Z186,Z4002,Z186,Z186⟩,⟨(R u24 Z1215 24),Z4804,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R Z2159 u44 44),Z5580,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3043,Z6550,Z3043,Z3043⟩⟩,⟨⟨Z357,(R Z4302 u20 20),Z357,Z357⟩,⟨(R (R Z1437 u12 12) u20 20),Z5208,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5723,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3302,(R (R Z6841 u44 44) u108 108),Z3302,Z3302⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4432,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1606,(R Z5325 u20 20),Z1606,Z1606⟩,⟨(R u49 Z2579 49),Z6010,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3506,(R (R Z7272 u44 44) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3810,(R (R Z7824 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u93 Z1070 93),(R (R Z4694 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1962,(R (R Z5477 u56 56) u120 120),Z1962,Z1962⟩,⟨Z2952,Z6378,Z2952,Z2952⟩⟩,⟨⟨(R u14 Z256 14),(R (R Z4033 u56 56) u120 120),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1310,Z4829,Z1310,Z1310⟩,⟨(R u45 Z2297 45),Z5605,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3083,(R Z6588 u99 99),Z3083,Z3083⟩⟩,⟨⟨(R u80 Z394 80),Z4332,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1491 93),Z5234,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2491 49),(R (R Z5770 u56 56) u120 120),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3325,Z6927,Z3325,Z3325⟩⟩,⟨⟨(R u80 Z813 80),Z4471,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1730,(R Z5353 u20 20),Z1730,Z1730⟩,⟨(R (R Z2651 u20 20) u56 56),Z6064,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3572,(R Z7522 u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3860,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1138,(R (R Z4719 u56 56) u120 120),Z1138,Z1138⟩,⟨(R u103 (R Z2025 u99 99) 103),Z5508,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2979,(R Z6416 u99 99),Z2979,Z2979⟩⟩,⟨⟨Z296,Z4198,Z296,Z296⟩,⟨(R Z1355 u92 92),Z4857,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2323 109),Z5652,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3180 u64 64),(R (R Z6636 u44 44) u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u76 Z488 76),Z4362,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1507 29),Z5263,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2513 113),Z5816,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3378,(R (R Z7009 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R Z906 u20 20),Z4508,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1763,(R Z5385 u20 20),Z1763,Z1763⟩,⟨(R Z2680 u120 120),Z6130,(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3620,(R (R Z7604 u64 64) u99 99),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3716,Z7746,(R u1 Z16 1)⟩,⟨(R Z960 u20 20),Z4553,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1865 u99 99) u108 108),Z5433,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2779,(R (R Z6208 u44 44) u108 108),Z2779,Z2779⟩⟩,⟨⟨(R u76 Z172 76),Z3984,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1187,(R Z4787 u20 20),Z1187,Z1187⟩,⟨Z2083,Z5540,Z2083,Z2083⟩,⟨(R u43 Z3009 43),(R Z6518 u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4258 u20 20),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1406,Z4902,Z1406,Z1406⟩,⟨(R u109 Z2361 109),Z5701,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3242,Z6696,Z3242,Z3242⟩⟩,⟨⟨Z555,(R (R Z4407 u56 56) u120 120),Z555,Z555⟩,⟨(R u29 Z1568 29),(R (R Z5309 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2550 113),Z5980,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3467,(R (R Z7156 u44 44) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R (R Z7790 u64 64) u99 99),(R u65 Z34 65)⟩,⟨Z1019,Z4611,Z1019,Z1019⟩,⟨Z1927,Z5455,Z1927,Z1927⟩,⟨(R u103 Z2832 103),Z6288,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u1 Z195 1),Z4006,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u24 (R Z1227 u20 20) 24) u56 56),Z4811,(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (R u24 (R Z1227 u20 20) 24) u56 56)⟩,⟨(R Z2183 u108 108),Z5585,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3049 u107 107),Z6560,(R Z3049 u107 107),(R Z3049 u107 107)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4307 u20 20),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u29 Z1469 29),Z5213,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5736,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R Z3311 u120 120),(R (R Z6864 u44 44) u108 108),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4450,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5331 u20 20),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2589 49),Z6022,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3545,(R (R Z7313 u44 44) u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,(R (R (R Z7829 u44 44) u64 64) u108 108),(R u65 Z66 65)⟩,⟨(R u93 Z1083 93),Z4702,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1966,Z5489,Z1966,Z1966⟩,⟨Z2962,Z6386,Z2962,Z2962⟩⟩,⟨⟨(R u14 Z265 14),Z4038,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1321,Z4839,Z1321,Z1321⟩,⟨(R u45 Z2303 45),Z5612,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R Z6598 u64 64) u99 99),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u1 Z414 1),Z4344,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1495 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2496 49),Z5787,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3337,Z6954,Z3337,Z3337⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4486,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1737,(R Z5361 u20 20),Z1737,Z1737⟩,⟨Z2662,(R (R Z6076 u44 44) u108 108),Z2662,Z2662⟩,⟨Z3585,(R (R Z7538 u64 64) u99 99),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3873,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1143 u88 88),Z4731,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5516,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2985,(R (R Z6424 u44 44) u108 108),Z2985,Z2985⟩⟩,⟨⟨Z300,Z4210,Z300,Z300⟩,⟨(R Z1359 u92 92),(R (R Z4864 u56 56) u120 120),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2328 109),(R (R Z5659 u56 56) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3195,(R (R Z6644 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u76 Z500 76),Z4368,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1527 93),Z5267,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2517 113),(R (R Z5849 u56 56) u120 120),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3390,(R (R Z7020 u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨Z922,Z4516,Z922,Z922⟩,⟨Z1818,(R (R (R Z5408 u20 20) u56 56) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2708 113),(R (R Z6144 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3641,(R (R Z7615 u44 44) u108 108),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,(R (R Z7750 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z970,(R (R Z4575 u56 56) u120 120),Z970,Z970⟩,⟨(R (R Z1869 u99 99) u108 108),Z5440,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R Z2783 u120 120),Z6224,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u76 Z178 76),Z3990,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1196 u88 88),(R Z4792 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2128 109),(R (R Z5555 u56 56) u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u43 Z3018 43),(R Z6534 u99 99),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z343,(R Z4267 u20 20),Z343,Z343⟩,⟨(R Z1410 u92 92),(R Z5197 u20 20),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2385 45),Z5707,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3261,(R Z6747 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4414,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1582 93),(R Z5314 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2554 113),(R Z5994 u99 99),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3493,(R Z7169 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3771,(R (R Z7798 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z4658 u56 56) u120 120),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1936,Z5461,Z1936,Z1936⟩,⟨(R u49 Z2895 49),(R Z6360 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z207 1),Z4012,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1281 93),Z4815,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2187,(R (R Z5594 u56 56) u120 120),Z2187,Z2187⟩,⟨Z3054,(R Z6570 u99 99),Z3054,Z3054⟩⟩,⟨⟨Z380,Z4318,Z380,Z380⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5219,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5745,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R Z3315 u120 120),(R Z6877 u64 64),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R Z750 u13 13),(R (R Z4456 u56 56) u120 120),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5339 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2603 113),Z6034,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3551,(R (R Z7370 u44 44) u108 108),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,(R Z7847 u64 64),(R u65 Z70 65)⟩,⟨(R u24 Z1099 24),(R (R Z4710 u56 56) u120 120),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1973,(R (R Z5499 u56 56) u120 120),Z1973,Z1973⟩,⟨Z2968,Z6392,Z2968,Z2968⟩⟩,⟨⟨Z277,Z4043,Z277,Z277⟩,⟨Z1329,Z4846,Z1329,Z1329⟩,⟨(R u109 Z2315 109),Z5633,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6606,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z455,Z4352,Z455,Z455⟩,⟨(R u93 Z1499 93),Z5249,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2505 49),Z5801,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3352,Z6966,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4496,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1754,(R Z5368 u20 20),Z1754,Z1754⟩,⟨Z2669,Z6086,Z2669,Z2669⟩,⟨Z3595,(R (R Z7548 u44 44) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1147 u88 88),Z4771,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2045,Z5520,Z2045,Z2045⟩,⟨Z2989,Z6432,Z2989,Z2989⟩⟩,⟨⟨Z314,Z4234,Z314,Z314⟩,⟨Z1365,Z4873,Z1365,Z1365⟩,⟨(R u45 Z2332 45),(R (R Z5668 u56 56) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3205,(R (R (R Z6651 u44 44) u64 64) u108 108),Z3205,Z3205⟩⟩,⟨⟨Z512,Z4376,Z512,Z512⟩,⟨(R u93 Z1533 93),(R (R Z5281 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2522,(R (R Z5865 u56 56) u120 120),Z2522,Z2522⟩,⟨Z3422,(R Z7035 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z926,Z4527,Z926,Z926⟩,⟨Z1824,(R (R (R Z5412 u20 20) u56 56) u120 120),Z1824,Z1824⟩,⟨Z2734,Z6156,Z2734,Z2734⟩,⟨Z3649,Z7630,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R Z7762 u64 64),(R u65 Z25 65)⟩,⟨Z980,Z4594,Z980,Z980⟩,⟨(R u45 Z1880 45),Z5445,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2802,(R Z6260 u99 99),Z2802,Z2802⟩⟩,⟨⟨(R u76 Z182 76),Z3998,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1200,Z4799,Z1200,Z1200⟩,⟨Z2154,Z5570,Z2154,Z2154⟩,⟨Z3030,(R (R Z6542 u44 44) u108 108),Z3030,Z3030⟩⟩,⟨⟨Z347,(R Z4288 u20 20),Z347,Z347⟩,⟨Z1417,(R (R (R Z5204 u20 20) u56 56) u120 120),Z1417,Z1417⟩,⟨(R u45 Z2398 45),Z5718,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3294,(R Z6805 u64 64),Z3294,Z3294⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4422,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1592 93),(R Z5318 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2558 113),(R (R Z6002 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3500,(R (R Z7220 u44 44) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,(R Z7811 u64 64),(R u1 Z42 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4670,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1946,Z5466,Z1946,Z1946⟩,⟨(R u113 Z2934 113),(R Z6368 u99 99),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z244,Z4022,Z244,Z244⟩,⟨(R u93 Z1293 93),Z4823,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2209 43),Z5599,(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z6578 u99 99),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z386,Z4325,Z386,Z386⟩,⟨(R u93 Z1487 93),Z5228,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2477 80),(R (R Z5749 u56 56) u120 120),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3319,Z6909,Z3319,Z3319⟩⟩,⟨⟨Z776,Z4467,Z776,Z776⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5347 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2616 113),Z6048,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3563,(R (R Z7494 u44 44) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3847,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1110 24),(R (R Z4715 u56 56) u120 120),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u103 Z2011 103),(R (R Z5504 u56 56) u120 120),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2973,(R Z6408 u92 92),Z2973,Z2973⟩⟩,⟨⟨Z289,Z4048,Z289,Z289⟩,⟨Z1343,Z4850,Z1343,Z1343⟩,⟨(R u109 Z2319 109),Z5645,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6618,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u14 Z476 14),Z4357,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5256,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2509 113),(R (R Z5811 u56 56) u120 120),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3359,(R (R Z6994 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4503,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1759,(R Z5375 u20 20),Z1759,Z1759⟩,⟨(R Z2676 u120 120),Z6114,(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3615,(R Z7560 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3882,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u24 Z1152 24),Z4775,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u103 Z2057 103),Z5529,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2994,(R Z6446 u64 64),Z2994,Z2994⟩⟩,⟨⟨(R Z324 u39 39),(R (R Z4239 u56 56) u120 120),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1376,Z4887,Z1376,Z1376⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z5676 u56 56) u120 120),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3209,Z6660,Z3209,Z3209⟩⟩,⟨⟨(R u43 Z531 43),Z4386,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u29 Z1554 29),Z5296,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2526 49),(R (R Z5869 u56 56) u120 120),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3454,(R Z7106 u64 64),Z3454,Z3454⟩⟩,⟨⟨Z931,(R (R Z4538 u56 56) u120 120),Z931,Z931⟩,⟨Z1831,(R Z5417 u20 20),Z1831,Z1831⟩,⟨Z2754,Z6178,Z2754,Z2754⟩,⟨Z3668,(R (R (R (R Z7698 u44 44) u92 92) u99 99) u108 108),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3708,(R (R Z7731 u64 64) u92 92),(R u1 Z8 1)⟩,⟨(R Z957 u20 20),Z4549,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1857,Z5429,Z1857,Z1857⟩,⟨Z2770,Z6196,Z2770,Z2770⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3922,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1161,Z4783,Z1161,Z1161⟩,⟨Z2067,Z5535,Z2067,Z2067⟩,⟨Z2999,(R Z6504 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u103 Z333 103),Z4252,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1401,(R (R Z4899 u56 56) u120 120),Z1401,Z1401⟩,⟨(R u109 Z2357 109),(R (R Z5698 u56 56) u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3234 u64 64),Z6676,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 Z544 76),Z4402,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1565 29),Z5306,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2531 49),Z5962,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3462,(R (R Z7144 u64 64) u99 99),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,(R (R (R Z7779 u44 44) u99 99) u108 108),(R u65 Z30 65)⟩,⟨Z986,(R (R Z4606 u56 56) u120 120),Z986,Z986⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5452,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2829 103),Z6280,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u76 Z187 76),Z4003,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u24 (R Z1222 u20 20) 24),Z4806,(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨Z2170,(R (R Z5581 u56 56) u120 120),Z2170,Z2170⟩,⟨(R Z3046 u107 107),Z6552,(R Z3046 u107 107),(R Z3046 u107 107)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4303 u20 20),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R (R Z1438 u12 12) u20 20),Z5209,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u109 Z2424 109),Z5724,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3303,(R (R (R Z6849 u44 44) u99 99) u108 108),Z3303,Z3303⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4435,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5326 u20 20),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2586 49),Z6014,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3519,(R (R (R Z7277 u44 44) u64 64) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3811,(R (R Z7825 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u93 Z1076 93),(R (R Z4695 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1963,Z5478,Z1963,Z1963⟩,⟨Z2953,Z6380,Z2953,Z2953⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4034 u56 56) u120 120),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1311,(R (R Z4834 u56 56) u120 120),Z1311,Z1311⟩,⟨(R u45 Z2298 45),Z5606,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3089,(R Z6590 u99 99),Z3089,Z3089⟩⟩,⟨⟨(R u80 Z397 80),Z4334,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1492 93),Z5235,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2492 49),(R (R Z5783 u56 56) u120 120),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3328,(R Z6931 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4476,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1734,(R Z5358 u20 20),Z1734,Z1734⟩,⟨(R Z2652 u20 20),(R Z6066 u99 99),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3575,(R (R Z7524 u44 44) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1139,(R (R Z4720 u56 56) u120 120),Z1139,Z1139⟩,⟨(R u103 (R Z2026 u99 99) 103),Z5510,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2982,Z6418,Z2982,Z2982⟩⟩,⟨⟨(R Z297 u78 78),Z4200,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1356 u92 92),Z4858,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2324 109),Z5654,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3181 u64 64),(R (R Z6638 u44 44) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u76 Z489 76),Z4364,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5264 u56 56) u120 120),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2514 113),(R (R Z5843 u56 56) u120 120),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3382,(R Z7015 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R Z907 u20 20),Z4510,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u43 Z1773 43),(R (R (R Z5386 u20 20) u56 56) u120 120),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u49 Z2682 49),(R Z6134 u99 99),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3633,(R (R Z7605 u44 44) u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R Z7747 u64 64),(R u1 Z18 1)⟩,⟨Z967,Z4556,Z967,Z967⟩,⟨(R (R Z1866 u99 99) u108 108),Z5434,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2780,Z6210,Z2780,Z2780⟩⟩,⟨⟨Z173,(R Z3986 u20 20),Z173,Z173⟩,⟨Z1191,(R Z4788 u20 20),Z1191,Z1191⟩,⟨(R u45 (R u43 Z2084 43) 45),Z5541,(R u45 (R u43 Z2084 43) 45),(R u45 (R u43 Z2084 43) 45)⟩,⟨(R u43 Z3011 43),(R Z6524 u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z340,(R Z4262 u20 20),Z340,Z340⟩,⟨(R Z1407 u92 92),Z4903,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2363 109),(R (R Z5702 u56 56) u120 120),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3258,(R Z6712 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R Z564 u107 107),(R (R Z4408 u56 56) u120 120),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u29 Z1569 29),Z5311,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2551 113),(R Z5987 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3488,(R (R (R Z7157 u44 44) u64 64) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3765,(R (R Z7795 u64 64) u99 99),Z35⟩,⟨Z1025,Z4616,Z1025,Z1025⟩,⟨Z1928,Z5457,Z1928,Z1928⟩,⟨(R u103 Z2833 103),Z6350,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u1 Z200 1),Z4009,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1254,Z4812,Z1254,Z1254⟩,⟨(R Z2184 u108 108),Z5586,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3050 u107 107),Z6562,(R Z3050 u107 107),(R Z3050 u107 107)⟩⟩,⟨⟨Z366,(R Z4310 u20 20),Z366,Z366⟩,⟨(R u29 Z1472 29),Z5215,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5737,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R Z3312 u120 120),(R (R Z6866 u44 44) u108 108),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4452,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1659,(R Z5335 u20 20),Z1659,Z1659⟩,⟨(R u49 Z2590 49),Z6024,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3546,(R (R Z7355 u44 44) u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3820,(R (R (R Z7831 u44 44) u64 64) u108 108),(R u65 Z67 65)⟩,⟨Z1095,Z4704,Z1095,Z1095⟩,⟨Z1969,(R (R Z5490 u56 56) u120 120),Z1969,Z1969⟩,⟨Z2964,Z6388,Z2964,Z2964⟩⟩,⟨⟨(R u14 Z267 14),Z4039,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1322,Z4840,Z1322,Z1322⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5613 u56 56) u120 120),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R (R Z3103 u92 92) u108 108),(R (R Z6600 u64 64) u99 99),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z440 65),Z4349,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1496 93),Z5245,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2497 49),Z5797,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3339,Z6957,Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4487,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1749,(R Z5362 u20 20),Z1749,Z1749⟩,⟨Z2663,Z6078,Z2663,Z2663⟩,⟨Z3586,(R (R Z7539 u44 44) u108 108),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1144 u88 88),Z4732,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2030,(R (R Z5517 u56 56) u120 120),Z2030,Z2030⟩,⟨Z2986,Z6426,Z2986,Z2986⟩⟩,⟨⟨Z302,Z4216,Z302,Z302⟩,⟨Z1360,Z4867,Z1360,Z1360⟩,⟨Z2329,Z5660,Z2329,Z2329⟩,⟨Z3198,(R (R Z6646 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u76 Z501 76),Z4370,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1528 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2518 113),Z5852,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3412,(R (R (R Z7021 u44 44) u64 64) u108 108),Z3412,Z3412⟩⟩,⟨⟨Z923,Z4519,Z923,Z923⟩,⟨Z1819,(R Z5409 u20 20),Z1819,Z1819⟩,⟨(R u113 Z2713 113),Z6146,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3642,(R (R (R Z7617 u44 44) u64 64) u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R (R Z7751 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z971,(R (R Z4576 u56 56) u120 120),Z971,Z971⟩,⟨(R Z1870 u108 108),Z5441,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2784 u120 120),Z6228,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z179,Z3992,Z179,Z179⟩,⟨(R Z1197 u88 88),(R (R (R Z4795 u20 20) u56 56) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2133 u107 107),Z5556,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨Z3021,(R Z6536 u99 99),Z3021,Z3021⟩⟩,⟨⟨(R u103 Z344 103),(R Z4270 u20 20),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1411 u92 92),(R Z5198 u20 20),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2386 45),(R (R Z5713 u56 56) u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3263,(R (R Z6757 u44 44) u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4415,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1583 93),(R Z5315 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2555 113),(R Z5995 u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3495,(R Z7172 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R (R Z7800 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R Z1038 u88 88),(R (R Z4659 u56 56) u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1937,Z5462,Z1937,Z1937⟩,⟨(R u113 Z2921 113),Z6362,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4013,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),Z4817,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2188 u108 108),Z5596,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3056,(R (R (R Z6574 u44 44) u99 99) u108 108),Z3056,Z3056⟩⟩,⟨⟨(R u80 Z381 80),Z4320,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1484 93),Z5220,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2470 80),Z5746,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3316 u120 120),(R Z6883 u64 64),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u80 Z755 80),Z4459,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5340 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2605 113),Z6035,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3555,(R (R Z7377 u44 44) u108 108),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,Z7849,(R u65 Z71 65)⟩,⟨Z1105,(R (R Z4711 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1974,Z5500,Z1974,Z1974⟩,⟨Z2969,Z6394,Z2969,Z2969⟩⟩,⟨⟨Z283,Z4044,Z283,Z283⟩,⟨Z1330,Z4847,Z1330,Z1330⟩,⟨(R u109 Z2316 109),(R (R Z5634 u56 56) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6610,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z459,(R (R Z4354 u56 56) u120 120),Z459,Z459⟩,⟨Z1500,Z5251,Z1500,Z1500⟩,⟨(R u113 Z2506 113),(R (R Z5807 u56 56) u120 120),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3353,(R Z6970 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4497 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1755,(R (R (R Z5369 u20 20) u56 56) u120 120),Z1755,Z1755⟩,⟨Z2670,Z6090,Z2670,Z2670⟩,⟨Z3596,(R (R Z7549 u44 44) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3879,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,Z4772,Z1148,Z1148⟩,⟨Z2048,Z5521,Z2048,Z2048⟩,⟨Z2990,Z6434,Z2990,Z2990⟩⟩,⟨⟨Z317,Z4236,Z317,Z317⟩,⟨Z1368,Z4874,Z1368,Z1368⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5669,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3206,(R (R (R Z6652 u44 44) u64 64) u108 108),Z3206,Z3206⟩⟩,⟨⟨Z524,Z4378,Z524,Z524⟩,⟨(R u93 Z1535 93),Z5283,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2523 49),Z5866,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3427,Z7082,Z3427,Z3427⟩⟩,⟨⟨Z927,Z4533,Z927,Z927⟩,⟨Z1825,(R (R (R Z5413 u20 20) u56 56) u120 120),Z1825,Z1825⟩,⟨Z2742,Z6158,Z2742,Z2742⟩,⟨Z3651,(R Z7631 u64 64),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R (R (R Z7769 u44 44) u99 99) u108 108),(R u65 Z26 65)⟩,⟨Z981,Z4596,Z981,Z981⟩,⟨(R Z1894 u39 39),Z5447,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2805,(R (R Z6266 u44 44) u108 108),Z2805,Z2805⟩⟩,⟨⟨Z183,Z3999,Z183,Z183⟩,⟨(R u24 Z1203 24),Z4801,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2156,(R (R Z5577 u56 56) u120 120),Z2156,Z2156⟩,⟨Z3032,(R (R Z6544 u44 44) u108 108),Z3032,Z3032⟩⟩,⟨⟨Z353,(R (R (R Z4297 u20 20) u56 56) u120 120),Z353,Z353⟩,⟨Z1420,(R Z5205 u20 20),Z1420,Z1420⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5720,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3296,(R (R Z6811 u44 44) u108 108),Z3296,Z3296⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4423,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1593 93),(R Z5320 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2575,(R (R Z6004 u44 44) u108 108),Z2575,Z2575⟩,⟨Z3501,(R Z7238 u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3795,(R (R Z7818 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z1042,Z4671,Z1042,Z1042⟩,⟨Z1947,(R (R Z5469 u56 56) u120 120),Z1947,Z1947⟩,⟨(R u113 Z2939 113),(R (R Z6374 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z247,Z4024,Z247,Z247⟩,⟨(R u93 Z1299 93),Z4825,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u43 Z2210 43) u44 44),Z5601,(R (R u43 Z2210 43) u44 44),(R (R u43 Z2210 43) u44 44)⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z6580 u99 99),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u80 Z388 80),Z4326,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1488 93),Z5230,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2481 80),Z5750,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3320,Z6912,Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4468,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1712,(R (R (R Z5348 u20 20) u56 56) u120 120),Z1712,Z1712⟩,⟨Z2628,Z6050,Z2628,Z2628⟩,⟨Z3564,(R Z7500 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3852,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1111 24),(R (R Z4716 u56 56) u120 120),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 Z2012 103),(R (R Z5505 u56 56) u120 120),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2975,Z6410,Z2975,Z2975⟩⟩,⟨⟨Z292,(R Z4190 u20 20),Z292,Z292⟩,⟨Z1351,Z4852,Z1351,Z1351⟩,⟨(R u109 Z2320 109),(R (R Z5647 u56 56) u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6630 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u14 Z477 14),Z4358,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1504 29),Z5257,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2510 113),(R (R Z5812 u56 56) u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3372,(R Z7000 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z883,Z4504,Z883,Z883⟩,⟨Z1760,(R (R (R Z5378 u20 20) u56 56) u120 120),Z1760,Z1760⟩,⟨(R Z2677 u120 120),Z6118,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3616,(R (R (R Z7581 u44 44) u92 92) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨(R u24 Z1154 24),Z4777,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 Z2058 103),Z5530,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2995,(R Z6494 u92 92),Z2995,Z2995⟩⟩,⟨⟨(R Z325 u39 39),(R (R Z4240 u56 56) u120 120),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1380,Z4888,Z1380,Z1380⟩,⟨(R u45 Z2337 45),Z5679,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3211,Z6662,Z3211,Z3211⟩⟩,⟨⟨(R Z533 u12 12),Z4388,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1555 29),Z5297,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2527 49),(R (R Z5870 u56 56) u120 120),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3455,(R (R (R Z7121 u44 44) u92 92) u108 108),Z3455,Z3455⟩⟩,⟨⟨Z932,(R (R Z4539 u56 56) u120 120),Z932,Z932⟩,⟨Z1834,Z5418,Z1834,Z1834⟩,⟨(R Z2757 u56 56),Z6180,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3675,(R (R (R Z7705 u44 44) u92 92) u108 108),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36985 ok36985)
