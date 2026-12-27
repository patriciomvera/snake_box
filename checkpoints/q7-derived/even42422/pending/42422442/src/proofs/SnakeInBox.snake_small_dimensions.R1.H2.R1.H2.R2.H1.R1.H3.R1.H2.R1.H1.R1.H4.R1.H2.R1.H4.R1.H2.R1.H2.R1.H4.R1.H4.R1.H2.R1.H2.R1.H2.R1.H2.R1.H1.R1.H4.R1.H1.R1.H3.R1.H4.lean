import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s38578 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 1153055655092715542) (lf 57349)) (node (lf 10847144907794593103878) (lf 107214463991860) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1614019) (lf 864786790262095902) (lf 1614019) (lf 1614019)) (node (lf 843843) (lf 1130494775330652172) (lf 843843) (lf 843843))) (node (node (lf 40133852274697) (lf 3342673) (lf 1098986069003206724) (lf 40133852274697)) (node (lf 11142328842320922066958) (lf 1008923977362178134) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8560262138234951729288) (lf 8855247897879028072492) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047258185) (lf 972886377069330459) (lf 7047258185) (lf 7047258185))) (node (node (lf 44531361882121) (lf 734170311808974864) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973625493) (lf 8855247882485865283600) (lf 101716973625493) (lf 101716973625493)) (node (lf 1089988771729391762) (lf 8855446057362144362542) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248952559) (lf 8560117987306438590472) (lf 17248952559) (lf 17248952559))) (node (node (lf 31337759285257) (lf 107213926793246) (lf 31337759285257) (lf 31337759285257)) (node (lf 499755) (lf 7527055291976643887128) (lf 499755) (lf 499755)) (node (lf 123159866687688) (lf 9371846814931498893376) (lf 123159866687688) (lf 123159866687688)) (node (lf 1693417238545760312) (lf 891790796914212878) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 1335435) (lf 3391789) (lf 1153051257985663012) (lf 1335435)) (node (lf 1515685) (lf 918839888039215168) (lf 1515685) (lf 1515685)) (node (lf 1026932878448541828) (lf 1144013269854748702) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8929278100447367282850) (lf 1130531059751780372) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13490135177) (lf 3375457) (lf 140750776565830) (lf 13490135177)) (node (lf 12953444525) (lf 6715299469142098378768) (lf 12953444525) (lf 12953444525)) (node (lf 59928820162573) (lf 7896107278036934131756) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722712141) (lf 1098997064119549979) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 14161207443) (lf 900809545336029200) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508503) (lf 9371810759746200797200) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 9371810779537410097204) (lf 65426780905495) (lf 65426780905495)) (node (lf 958549) (lf 1062924286098538504) (lf 958549) (lf 958549))) (node (node (lf 972861642219094152) (lf 5637693470) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 2056371) (lf 7379517368183718068248) (lf 2056371) (lf 2056371)) (node (lf 1810635) (lf 7896125307828606435400) (lf 1810635) (lf 1810635)) (node (lf 141304358887647) (lf 1153055654555844622) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 10000343173) (lf 3440955) (lf 1153029269094957112) (lf 10000343173)) (node (lf 11745452171) (lf 1144019866924638272) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852103) (lf 918844280247222302) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443613413) (lf 140754334023716) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731940491) (lf 3285391) (lf 140753326932048) (lf 9731940491)) (node (lf 1974465) (lf 79170474590224) (lf 1974465) (lf 1974465)) (node (lf 8707854107422429315212) (lf 7084360467899201519662) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856929839) (lf 1130538762373087342) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 30238650343447) (lf 1080943082922860560) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968320663) (lf 8265105194513416765456) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 8265105214304626065460) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800663) (lf 9076473701182937939980) (lf 8523800663) (lf 8523800663))) (node (node (lf 2080579601) (lf 783720897659125804) (lf 2080579601) (lf 2080579601)) (node (lf 4362592311) (lf 7896107267041817853976) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 8265105227498765598796) (lf 15101305037) (lf 15101305037)) (node (lf 1157564758318907584) (lf 9076536757075279380502) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 2617434119) (lf 3211591) (lf 9076843020541638803512) (lf 2617434119)) (node (lf 95119232770189) (lf 963882476215304259) (lf 95119232770189) (lf 95119232770189)) (node (lf 99135754527527676485877828) (lf 1144031961552699422) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6912794663) (lf 1130534360702631992) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961376916589078724614) (lf 3219847) (lf 9076870070726705397868) (lf 9961376916589078724614)) (node (lf 64324987412517) (lf 6641611572038928285712) (lf 64324987412517) (lf 64324987412517)) (node (lf 62128917192781) (lf 900815588623450158) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718383) (lf 7969660047360073564168) (lf 17114718383) (lf 17114718383))) (node (node (lf 963853893275631750) (lf 900809545872900120) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825639449) (lf 1080947480969068568) (lf 3825639449) (lf 3825639449)) (node (lf 53332287348761) (lf 8855337975369133785142) (lf 53332287348761) (lf 53332287348761)) (node (lf 9372058511608756486326) (lf 9076897039547911536652) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1351843) (lf 1008913530458210348) (lf 1351843) (lf 1351843)) (node (lf 1144019871287656622) (lf 8855446045267516456984) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1843297) (lf 1130494775062216712) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 1062931982679932950) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548883) (lf 3178789) (lf 9002839860469435924516) (lf 548883)) (node (lf 12282290311) (lf 1008913530995081268) (lf 12282290311) (lf 12282290311)) (node (lf 1613893) (lf 963865983540641822) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 1130531059214909452) (lf 1990885) (lf 1990885))) (node (node (lf 9740205143286557491204) (lf 3473749) (lf 8707908145663846449220) (lf 9740205143286557491204)) (node (lf 11745452175) (lf 1080987066810892384) (lf 11745452175) (lf 11745452175)) (node (lf 5167996939) (lf 7527091331768779194412) (lf 5167996939) (lf 5167996939)) (node (lf 16175145189) (lf 1130534361642156102) (lf 16175145189) (lf 16175145189))) (node (node (lf 79724190736521) (lf 79169333739536) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702859460773) (lf 7527091316375616405520) (lf 134702859460773) (lf 134702859460773)) (node (lf 48933972254741) (lf 7379517383576880857140) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248952553) (lf 7305793433487435923464) (lf 17248952553) (lf 17248952553))) (node (node (lf 5973155865) (lf 98960543219742) (lf 5973155865) (lf 5973155865)) (node (lf 516123) (lf 8855220865286147522584) (lf 516123) (lf 516123)) (node (lf 123159866572952) (lf 8855355995265201438784) (lf 123159866572952) (lf 123159866572952)) (node (lf 208914994790492) (lf 1107963581578215438) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 891803991053746214) (lf 7158066364012550996100)) (node (lf 1908921) (lf 105558753960000) (lf 1908921) (lf 1908921)) (node (lf 98531217821732469624815622) (lf 100061195714590) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 1130512368188047382) (lf 7047258181) (lf 7047258181))) (node (node (lf 9597722763) (lf 3514795) (lf 9003074066341757288518) (lf 9597722763)) (node (lf 1433745) (lf 684626313834856464) (lf 1433745) (lf 1433745)) (node (lf 100344827885064449117683724) (lf 918828887621337132) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315497005) (lf 1130533264412213352) (lf 7315497005) (lf 7315497005))) (node (node (lf 46732801122323) (lf 918813493921603600) (lf 46732801122323) (lf 46732801122323)) (node (lf 93694038668630720082395158) (lf 8265042144118633463824) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215052822) (lf 8265042163909842763828) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7852433461) (lf 8560262102494514708488) (lf 7852433461) (lf 7852433461))) (node (node (lf 253979) (lf 117653516083230) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 8264961083723387158552) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 963880277192114248) (lf 2056415) (lf 2056415)) (node (lf 9445881521099734106334) (lf 738671708118220820) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 972878680488017976) (lf 11074117765)) (node (lf 24741897609229) (lf 963880277192015939) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166964745) (lf 1144024264971190302) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547813) (lf 1130522264866586662) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731940485) (lf 3441009) (lf 9076843038133824847960) (lf 9731940485)) (node (lf 1466419) (lf 1143993478645268496) (lf 1466419) (lf 1466419)) (node (lf 16040681615) (lf 8855247898978539700270) (lf 16040681615) (lf 16040681615)) (node (lf 13503521126143666995246) (lf 140754334679156) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 47830836371463) (lf 1144021517400522768) (lf 47830836371463) (lf 47830836371463)) (node (lf 9076626847213796245654) (lf 9371954874934276915216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8191327264458147414166) (lf 9371954894725486215220) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826975260727) (lf 8560117989505461846028) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 6509813777) (lf 819749694678155308) (lf 6509813777) (lf 6509813777)) (node (lf 4228309039) (lf 918817892505059352) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 9371954907919625748556) (lf 6510338135) (lf 6510338135)) (node (lf 3219847) (lf 1153012774138593302) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3342663) (lf 1153051259327840312) (lf 10134560903)) (node (lf 12684992653) (lf 1080976071694614604) (lf 12684992653) (lf 12684992653)) (node (lf 128106595147973) (lf 7084333445201925619756) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 140754334187576) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956871) (lf 3441021) (lf 1153056760375722092) (lf 9731956871)) (node (lf 64325255864341) (lf 783705505637187600) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750363153) (lf 9371846805035894243374) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946257) (lf 675614716265152520) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 963870385950048390) (lf 83568521404440) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416639157) (lf 7084324427007554584600) (lf 12416639157) (lf 12416639157)) (node (lf 53332287332425) (lf 1008906378532257846) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986815065) (lf 9076473702282449567758) (lf 7986815065) (lf 7986815065))) (node (node (lf 1351717) (lf 1144008874291871788) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 810742494416699422) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 891787497707888648) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375377) (lf 9002983967960930648086) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 1044925280483409956) (lf 1204357)) (node (lf 1368229) (lf 918834384642531382) (lf 1368229) (lf 1368229)) (node (lf 97926681079912863791333380) (lf 819754091852234782) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 1130512367651176462) (lf 1990887) (lf 1990887))) (node (node (lf 10268778631) (lf 3424599) (lf 1153051260133146692) (lf 10268778631)) (node (lf 12819226767) (lf 1144037459110920259) (lf 12819226767) (lf 12819226767)) (node (lf 13758980235) (lf 7527136367765052981292) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 138003205521488) (lf 1925227) (lf 1925227))) (node (node (lf 79724123619464) (lf 878297594512916496) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424759956) (lf 8855256889685120040976) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632852) (lf 8855256909476329340980) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896691) (lf 8707745983091911983112) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094462613) (lf 105564055535646) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564861) (lf 7379508360984463310872) (lf 1564861) (lf 1564861)) (node (lf 761883) (lf 1080969471202066496) (lf 761883) (lf 761883)) (node (lf 1711431637323710524) (lf 8707908115977032499214) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 2483101701) (lf 3522869) (lf 1107976775717748774) (lf 2483101701)) (node (lf 1400875) (lf 963877535526600768) (lf 1400875) (lf 1400875)) (node (lf 15503909063) (lf 1144014369366392862) (lf 15503909063) (lf 15503909063)) (node (lf 7315693605) (lf 1130538756467507222) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 3178857) (lf 1044953867785797712) (lf 13624270987)) (node (lf 16174669969) (lf 9371630615761105649680) (lf 16174669969) (lf 16174669969)) (node (lf 112713566560397) (lf 1008900880974118956) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994218402152652) (lf 140754334580840) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 99516071190675) (lf 107212048072720) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669491) (lf 7896125277042280857616) (lf 135802102669491) (lf 135802102669491)) (node (lf 122610110881991) (lf 7896125296833490157620) (lf 122610110881991) (lf 122610110881991)) (node (lf 134706416615604) (lf 9003056017858387312648) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 12617678988) (lf 123158389325854) (lf 12617678988) (lf 12617678988)) (node (lf 499757) (lf 7527136356769936703512) (lf 499757) (lf 499757)) (node (lf 1126021967398977738) (lf 8855401035659521736776) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 141304358904033) (lf 8560181044298291658772) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13221798021) (lf 3473729) (lf 1098979471933440056) (lf 13221798021)) (node (lf 11068316684945203691532) (lf 1080973872671359048) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535120437257) (lf 1080976068271767582) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 140754334040102) (lf 7449944167) (lf 7449944167))) (node (node (lf 11610988677) (lf 3424627) (lf 9076897081329353392216) (lf 11610988677)) (node (lf 16308936883) (lf 7084324422609508073488) (lf 16308936883) (lf 16308936883)) (node (lf 122059348295822) (lf 8264961095818015064110) (lf 122059348295822) (lf 122059348295822)) (node (lf 16175194343) (lf 1152998479547695112) (lf 16175194343) (lf 16175194343))) (node (node (lf 100615582834835) (lf 774708756306296856) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558581) (lf 810731499300306968) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 864791189650931766) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805995245751) (lf 1098955282677628940) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 6510092313) (lf 900814488306475052) (lf 6510092313) (lf 6510092313)) (node (lf 8523341871) (lf 9371864807339775852568) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 1080987063388209236) (lf 6376054815) (lf 6376054815)) (node (lf 3449251) (lf 882787995705966614) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 1153055657374416952) (lf 11208351879)) (node (lf 1433647) (lf 1144026468625399884) (lf 1433647) (lf 1433647)) (node (lf 128106595147913) (lf 8264925065921484406828) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781959) (lf 138001863278660) (lf 16577781959) (lf 16577781959))) (node (node (lf 783705509597364358) (lf 3359103) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337364) (lf 9371729694952907980816) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396716465226405969936) (lf 8855355985369596788782) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1657386792662171752) (lf 1153003977105915912) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 31337759301653) (lf 1008913529116033048) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416639129) (lf 7895981166252251250712) (lf 12416639129) (lf 12416639129)) (node (lf 5973385241) (lf 8855446061760190873654) (lf 5973385241) (lf 5973385241)) (node (lf 7852597305) (lf 8707610878401625505806) (lf 7852597305) (lf 7852597305))) (node (node (lf 10773348927598900822020) (lf 1008913530592428078) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953559225) (lf 918828887084204062) (lf 12953559225) (lf 12953559225)) (node (lf 123709958095064) (lf 1130522262853320712) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195157) (lf 8781695096670051434518) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204359) (lf 3260711) (lf 1107975676206120996) (lf 1204359)) (node (lf 1368201) (lf 1080963977066709046) (lf 1368201) (lf 1368201)) (node (lf 1026932878649893058) (lf 98961684070430) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925315) (lf 1130494775867523092) (lf 1925315) (lf 1925315))) (node (node (lf 110511187370117) (lf 3440987) (lf 1062958370958999622) (lf 110511187370117)) (node (lf 131403384971431) (lf 684626310210977808) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388921925) (lf 8855301941074556616748) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726091) (lf 138005219033168) (lf 15906726091) (lf 15906726091))) (node (node (lf 10134659219) (lf 819744752043212816) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 864770298930003984) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 864790090139303988) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 8560181037701221892104) (lf 16577880243) (lf 16577880243))) (node (node (lf 119307280490633) (lf 112161125400606) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564851) (lf 8264952076524132401176) (lf 1564851) (lf 1564851)) (node (lf 680011) (lf 9371909865326282195008) (lf 680011) (lf 680011)) (node (lf 1720444884026638398) (lf 9076861011850404134926) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 2483200005) (lf 3522871) (lf 1153052357631524902) (lf 2483200005)) (node (lf 3154468875) (lf 1080969474624847936) (lf 3154468875) (lf 3154468875)) (node (lf 44535120453701) (lf 963875879145439262) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 1130522264732368932) (lf 15906709733) (lf 15906709733))) (node (node (lf 42332338626571) (lf 3342697) (lf 1062977062656868432) (lf 42332338626571)) (node (lf 12953428113) (lf 819734300642754576) (lf 12953428113) (lf 12953428113)) (node (lf 1062970472097464516) (lf 8855401020266358947884) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1067481769849749676) (lf 1130538762238869612) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516071190661) (lf 1008895936393117712) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669463) (lf 963849490866536464) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 963869282075836468) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800691) (lf 1153051256106614792) (lf 8523800691) (lf 8523800691))) (node (node (lf 120958896734348) (lf 139648916504606) (lf 120958896734348) (lf 120958896734348)) (node (lf 12685058221) (lf 8855301930079440338968) (lf 12685058221) (lf 12685058221)) (node (lf 794717) (lf 963882476215369804) (lf 794717) (lf 794717)) (node (lf 141304291786976) (lf 9076861015148939018260) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 9002983986652628320312) (lf 2617319431)) (node (lf 90673421238057828838834188) (lf 1144024264971190339) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57730333810761) (lf 131948912214046) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927751) (lf 138001057972280) (lf 7449927751) (lf 7449927751))) (node (node (lf 1171471) (lf 3424633) (lf 9076861061328427384936) (lf 1171471)) (node (lf 1482805) (lf 7895981161854204739600) (lf 1482805) (lf 1482805)) (node (lf 1071978770662473870) (lf 864786791604420654) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114718443) (lf 9076437670186895654920) (lf 17114718443) (lf 17114718443))) (node (node (lf 118209782161559) (lf 819738699561877528) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543159) (lf 918817891967811608) (lf 4362543159) (lf 4362543159)) (node (lf 5973401685) (lf 9371810780636921724982) (lf 5973401685) (lf 5973401685)) (node (lf 1144050111280365750) (lf 9003056020057410568204) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1297089473536000016) (lf 94563637682220) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 17114341567) (lf 1143997876692221976) (lf 17114341567) (lf 17114341567)) (node (lf 17114603743) (lf 9371954913417183887446) (lf 17114603743) (lf 17114603743)) (node (lf 3178761) (lf 891795194960723990) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3457357) (lf 9002902928456405270596) (lf 13356032135)) (node (lf 61027123585063) (lf 131952334995540) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107668906121) (lf 7379508371979579588652) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 1130537660042870852) (lf 1908841) (lf 1908841))) (node (node (lf 1140973577) (lf 3473791) (lf 1140973577) (lf 1140973577)) (node (lf 99517816152213) (lf 7527082309176361648144) (lf 99517816152213) (lf 99517816152213)) (node (lf 7718215763) (lf 1144009971320127534) (lf 7718215763) (lf 7718215763)) (node (lf 141303419363565) (lf 747672310303211528) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 48929945346057) (lf 1143997876692082712) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953526425) (lf 6641611576436974796824) (lf 12953526425) (lf 12953526425)) (node (lf 123709622509769) (lf 900825484228100160) (lf 123709622509769) (lf 123709622509769)) (node (lf 1693418338862825528) (lf 8707691943194918322190) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 15369412773) (lf 878307492533633076) (lf 15369412773) (lf 15369412773)) (node (lf 565315) (lf 1080958476085461022) (lf 565315) (lf 565315)) (node (lf 140752589652184) (lf 1098953083653939208) (lf 140752589652184) (lf 140752589652184)) (node (lf 3424537) (lf 9076861016248450646038) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 90117) (lf 3211553) (lf 1153056754604359702) (lf 90117)) (node (lf 10847144912192639614982) (lf 963869282075697204) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630403) (lf 900815587817930782) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 1130504670935449612) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9739988966106397196292) (lf 3375445) (lf 1107993268392165444) (lf 9739988966106397196292)) (node (lf 11142328850567594852366) (lf 1080981569252753494) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1044953874296258696) (lf 9371756731943835041836) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7584161865) (lf 1130522267014070342) (lf 7584161865) (lf 7584161865))) (node (node (lf 5435957261) (lf 684626312694005776) (lf 5435957261) (lf 5435957261)) (node (lf 134702591025317) (lf 9371756716550672252944) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972369477) (lf 9371954891426951331886) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303419347177) (lf 8707691939896383438856) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 48929945329673) (lf 95668450738206) (lf 48929945329673) (lf 48929945329673)) (node (lf 499739) (lf 783709903683698712) (lf 499739) (lf 499739)) (node (lf 1008925627905540248) (lf 918839882737614912) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2089211) (lf 1044913185855504398) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597579) (lf 3457325) (lf 828753596270444582) (lf 1597579)) (node (lf 1351817) (lf 918839882200670272) (lf 1351817) (lf 1351817)) (node (lf 1630279) (lf 864791188308672542) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1130538756333289492) (lf 1876069) (lf 1876069))) (node (node (lf 7379382255801213173892) (lf 3408225) (lf 8560262136579375169606) (lf 7379382255801213173892)) (node (lf 11745468561) (lf 7084234350616960499728) (lf 11745468561) (lf 11745468561)) (node (lf 59928551661581) (lf 8265042159511796252716) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194637) (lf 1130537661385048152) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161436819) (lf 900799095143686160) (lf 14161436819) (lf 14161436819)) (node (lf 30239992635415) (lf 7527172381168909221904) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151174) (lf 7527172400960118521908) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958517) (lf 1098953083654373384) (lf 958517) (lf 958517))) (node (node (lf 972878684850667668) (lf 13086916638) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1126004373065187498) (lf 7527091320773662916632) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2056413) (lf 8265060189303468556360) (lf 2056413) (lf 2056413)) (node (lf 141304358887615) (lf 675621313334919188) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11074084997) (lf 3473723) (lf 891813886658396216) (lf 11074084997)) (node (lf 15772016811) (lf 1144021520621748288) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874311) (lf 109956800512030) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 1130504672680280102) (lf 15906676933) (lf 15906676933))) (node (node (lf 112709673787531) (lf 3342703) (lf 1108019656671526992) (lf 112709673787531)) (node (lf 1974417) (lf 963849490866094096) (lf 1974417) (lf 1974417)) (node (lf 1062970472097415308) (lf 7527082325669036064814) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 69826572574823) (lf 140754334629998) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 47830836387863) (lf 1080971122617221136) (lf 47830836387863) (lf 47830836387863)) (node (lf 7010591510958326464662) (lf 8855401004873196158992) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976533143) (lf 8855401024664405458996) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800631) (lf 738667310071709708) (lf 8523800631) (lf 8523800631))) (node (node (lf 4362330137) (lf 810742501865848876) (lf 4362330137) (lf 4362330137)) (node (lf 4362592303) (lf 8265042148516679974936) (lf 4362592303) (lf 4362592303)) (node (lf 1843421) (lf 8855401037858544992332) (lf 1843421) (lf 1843421)) (node (lf 141303352131776) (lf 1153011674626949142) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 4764917767) (lf 3227975) (lf 1153049060304551992) (lf 4764917767)) (node (lf 12684992677) (lf 1008918477656555596) (lf 12684992677) (lf 12684992677)) (node (lf 99135164195684672269221896) (lf 1080987063388209182) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927463) (lf 1098979471933243419) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961448974183116652550) (lf 3375485) (lf 1153052362329145452) (lf 9961448974183116652550)) (node (lf 33538930286629) (lf 7084333429808762830864) (lf 33538930286629) (lf 33538930286629)) (node (lf 53331750395921) (lf 7896107279136445759534) (lf 53331750395921) (lf 53331750395921)) (node (lf 9372026984762366017710) (lf 1153002877594271752) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 963870386017198226) (lf 900827138058944536) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4362543129) (lf 1143997876691779608) (lf 4362543129) (lf 4362543129)) (node (lf 5973401673) (lf 918834385179476022) (lf 5973401673) (lf 5973401673)) (node (lf 7986913385) (lf 6124994650483552600078) (lf 7986913385) (lf 7986913385))) (node (node (lf 1368227) (lf 1080958479508570156) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 9371954879332323426328) (lf 1581121) (lf 1581121)) (node (lf 6510338137) (lf 1130504670667014152) (lf 6510338137) (lf 6510338137)) (node (lf 3326217) (lf 1098960780235767830) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 882795692287361060) (lf 77978150488493595035746308)) (node (lf 15503515783) (lf 1080962877555081268) (lf 15503515783) (lf 15503515783)) (node (lf 46734412161093) (lf 1008901980485435422) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 1130537656284774412) (lf 1876163) (lf 1876163))) (node (node (lf 9740205143287027277830) (lf 3539285) (lf 8781713136357328388164) (lf 9740205143287027277830)) (node (lf 12819226791) (lf 1080987063388209219) (lf 12819226791) (lf 12819226791)) (node (lf 12175328511995280900106) (lf 8264961094718503436332) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15638241481) (lf 1130537660177088582) (lf 15638241481) (lf 15638241481))) (node (node (lf 9731956877) (lf 107212047630352) (lf 9731956877) (lf 9731956877)) (node (lf 134702322458773) (lf 819734302656217104) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 819754093865517108) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731837160) (lf 882780299124572168) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 48932092846089) (lf 107214463729694) (lf 48932092846089) (lf 48932092846089)) (node (lf 417835) (lf 9371729699350954491928) (lf 417835) (lf 417835)) (node (lf 778333) (lf 9371864829330008408128) (lf 778333) (lf 778333)) (node (lf 208914994790460) (lf 140747018469390) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 1089541) (lf 3375413) (lf 1044926379995037734) (lf 1089541)) (node (lf 1908873) (lf 107215269298240) (lf 1908873) (lf 1908873)) (node (lf 12027736550504384708614) (lf 963870381587218462) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258149) (lf 1130522263792844822) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476770955) (lf 3162467) (lf 9076861042636729712710) (lf 11476770955)) (node (lf 1974447) (lf 7895891089861657165840) (lf 1974447) (lf 1974447)) (node (lf 100344827939109294114947084) (lf 7896125292435443646508) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873101) (lf 1130534363923857512) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 46732801155093) (lf 918841536031588368) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 8855337954478412857360) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 8855337974269622157364) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443654372) (lf 9002983960264349253640) (lf 16443654372) (lf 16443654372))) (node (node (lf 221203) (lf 117660831105054) (lf 221203) (lf 221203)) (node (lf 532541) (lf 8855256894083166552088) (lf 532541) (lf 532541)) (node (lf 1728715) (lf 1008916274136907848) (lf 1728715) (lf 1728715)) (node (lf 9445881521099733975230) (lf 828743700665794580) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 1044936275599687736) (lf 13221601413)) (node (lf 59926403964965) (lf 1008916278633300040) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259986953) (lf 112155823800350) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 1130531060959739942) (lf 15369543845) (lf 15369543845))) (node (node (lf 112709673787525) (lf 3457393) (lf 9003074076237361938520) (lf 112709673787525)) (node (lf 3691421747) (lf 6420241635954756255760) (lf 3691421747) (lf 3691421747)) (node (lf 14966907023) (lf 9371756733043346669614) (lf 14966907023) (lf 14966907023)) (node (lf 13503584176538450182190) (lf 140754334695542) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 47832447049751) (lf 89620398456856) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 9372026932528314974224) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571222) (lf 9372026952319524274228) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975031351) (lf 8707691942095406694412) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6510092319) (lf 864785697394393132) (lf 6510092319) (lf 6510092319)) (node (lf 4228309023) (lf 7896125281440327368728) (lf 4228309023) (lf 4228309023)) (node (lf 8523620447) (lf 9372026965513663807564) (lf 8523620447) (lf 8523620447)) (node (lf 3293443) (lf 828744800177422358) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3408201) (lf 9003083065844430651448) (lf 11208302727)) (node (lf 15906218125) (lf 1080976068271767619) (lf 15906218125) (lf 15906218125)) (node (lf 110514274869385) (lf 7379481350381815316524) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 891820483057057819) (lf 16577847527) (lf 16577847527))) (node (node (lf 11745239183) (lf 3473789) (lf 1153056760912593012) (lf 11745239183)) (node (lf 33538661720085) (lf 7895990169053459496976) (lf 33538661720085) (lf 33538661720085)) (node (lf 62127843385361) (lf 918829987132964910) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856913489) (lf 7969669054559328321544) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1253401) (lf 963853888912908312) (lf 1253401) (lf 1253401)) (node (lf 101717107974297) (lf 7379472332187444281368) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510288981) (lf 1080963973643927606) (lf 6510288981) (lf 6510288981)) (node (lf 7986815033) (lf 738668409583337486) (lf 7986815033) (lf 7986815033))) (node (node (lf 55528894341157) (lf 864786796906020910) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575609) (lf 819749693805658142) (lf 12953575609) (lf 12953575609)) (node (lf 141302345490649) (lf 1130512367248523272) (lf 141302345490649) (lf 141302345490649)) (node (lf 3408145) (lf 9076770944255903072278) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 1062939679261327396) (lf 1335429)) (node (lf 12416508069) (lf 1008906383028650038) (lf 12416508069) (lf 12416508069)) (node (lf 97926681115941660810297348) (lf 864790088797028382) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 1130531059349127182) (lf 1892547) (lf 1892547))) (node (node (lf 110511187370119) (lf 3490135) (lf 1153055658179723332) (lf 110511187370119)) (node (lf 16040583343) (lf 1144037463741677664) (lf 16040583343) (lf 16040583343)) (node (lf 1925323) (lf 864785692092792876) (lf 1925323) (lf 1925323)) (node (lf 7449976939) (lf 138004279394384) (lf 7449976939) (lf 7449976939))) (node (node (lf 1204243) (lf 810737552788455440) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 9371765723749927010320) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974708232082422267924) (lf 9371765743541136310324) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443662547) (lf 9002893888271801679880) (lf 16443662547) (lf 16443662547))) (node (node (lf 119307280507029) (lf 105557613084702) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548467) (lf 7527082313574408159256) (lf 1548467) (lf 1548467)) (node (lf 778323) (lf 1144019866924777536) (lf 778323) (lf 778323)) (node (lf 2089087) (lf 8781695092272004923406) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 9003074048749571244070) (lf 4630585349)) (node (lf 3154485291) (lf 1008911880586788928) (lf 3154485291) (lf 3154485291)) (node (lf 14430036103) (lf 900825483422728222) (lf 14430036103) (lf 14430036103)) (node (lf 7852564549) (lf 140754333909014) (lf 7852564549) (lf 7852564549))) (node (node (lf 909820592747806859) (lf 3211625) (lf 1062968266563715152) (lf 909820592747806859)) (node (lf 1581229) (lf 774698303697960976) (lf 1581229) (lf 1581229)) (node (lf 130305886871693) (lf 1080958476085788716) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080994218402152620) (lf 1130534364192292972) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12147925139) (lf 963849490866135056) (lf 12147925139) (lf 12147925139)) (node (lf 135802505339063) (lf 8265060158517142978576) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610110881943) (lf 8265060178308352278580) (lf 122610110881943) (lf 122610110881943)) (node (lf 134706416615604) (lf 1153049057083326472) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14765162636) (lf 131952334995486) (lf 14765162636) (lf 14765162636)) (node (lf 12953559221) (lf 864774696976515096) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 9371909869724328706120) (lf 1810525) (lf 1810525)) (node (lf 141304358904001) (lf 1044916484390387732) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1105927) (lf 3522881) (lf 140749837041720) (lf 1105927)) (node (lf 11068532865973856059428) (lf 1080973869248479299) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57730333745221) (lf 1144026463994478622) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274567) (lf 1130511270958104632) (lf 7047274567) (lf 7047274567))) (node (node (lf 13758472325) (lf 3252619) (lf 1153055659521900632) (lf 13758472325)) (node (lf 12282388627) (lf 7379472327789397770256) (lf 12282388627) (lf 12282388627)) (node (lf 130855441318030) (lf 8855256906177794457646) (lf 130855441318030) (lf 130855441318030)) (node (lf 17114734831) (lf 5534662808028219293704) (lf 17114734831) (lf 17114734831))) (node (node (lf 118207768879251) (lf 774702703288090648) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772813337) (lf 819738698689265688) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777753) (lf 7896071254737473241142) (lf 1777753) (lf 1777753)) (node (lf 140204310323383) (lf 140746884251660) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 6510092305) (lf 918828892922937388) (lf 6510092305) (lf 6510092305)) (node (lf 8523341855) (lf 963853888913047576) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 1144037459110920276) (lf 8523603999) (lf 8523603999)) (node (lf 3482023) (lf 8560172038198548529174) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355835527) (lf 3375437) (lf 891820483728162884) (lf 13355835527)) (node (lf 25841409253391) (lf 117653516222531) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668906181) (lf 8855220876281263800364) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 972885277557686299) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (node (lf 93091568025196665124454420) (lf 6715425569931664982032) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12396716473473078722576) (lf 9371864819434403758126) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1657386792662171728) (lf 738665111048454152) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1677910025) (lf 1080953530968047640) (lf 1677910025) (lf 1677910025)) (node (lf 12953526453) (lf 8264916047727113371672) (lf 12953526453) (lf 12953526453)) (node (lf 6510288969) (lf 9371954895824997842998) (lf 6510288969) (lf 6510288969)) (node (lf 7852466233) (lf 9076545759876487626766) (lf 7852466233) (lf 7852466233))) (node (node (lf 12148121765) (lf 819754099167117364) (lf 12148121765) (lf 12148121765)) (node (lf 17248559293) (lf 94563637493790) (lf 17248559293) (lf 17248559293)) (node (lf 1153045214564942040) (lf 1130531058946473992) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277077) (lf 9076843001849941131286) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 140748494864420) (lf 1335431)) (node (lf 1908903) (lf 900825489529700416) (lf 1908903) (lf 1908903)) (node (lf 918844288368394372) (lf 963869282075574302) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925283) (lf 1130504671472320532) (lf 1925283) (lf 1925283))) (node (node (lf 10268844169) (lf 3473755) (lf 1071965570347958342) (lf 10268844169)) (node (lf 131403384971407) (lf 6346364587667236257808) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551710789) (lf 9371810775139363586092) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 17181925456) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013707411) (lf 864780748316999696) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 7896071233846752313360) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254343) (lf 7896071253637961613364) (lf 65426915254343) (lf 65426915254343)) (node (lf 16309182643) (lf 9002902895471056437256) (lf 16309182643) (lf 16309182643))) (node (node (lf 119309428007061) (lf 112155286855710) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564843) (lf 8855247886883911794712) (lf 1564843) (lf 1564843)) (node (lf 12765570287955020955674) (lf 8855446067257749012544) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 14093884494345342271550) (lf 1153051256509267982) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630683653) (lf 3277113) (lf 882806687403638840) (lf 4630683653)) (node (lf 11745468587) (lf 1080969471201927232) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964805) (lf 1008911876090232862) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 1130531060825522212) (lf 16443580645) (lf 16443580645))) (node (node (lf 42334217707533) (lf 3359083) (lf 1099005860212703312) (lf 42334217707533)) (node (lf 16174817453) (lf 864770297587548176) (lf 16174817453) (lf 16174817453)) (node (lf 990904631520952460) (lf 8855446056262632734764) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1080994217999302828) (lf 140753326931995) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 12147925125) (lf 1008885487811190800) (lf 12147925125) (lf 12147925125)) (node (lf 135801968418983) (lf 1008885487811330064) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 1008905279020630068) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986896983) (lf 9076897037348888281096) (lf 7986896983) (lf 7986896983))) (node (node (lf 2080563215) (lf 139646432993310) (lf 2080563215) (lf 2080563215)) (node (lf 1548469) (lf 9371810764144247308312) (lf 1548469) (lf 1548469)) (node (lf 6241820749) (lf 1008918473160163404) (lf 6241820749) (lf 6241820749)) (node (lf 141304291786944) (lf 1153051256911921172) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 4764803079) (lf 3293509) (lf 9076770962947600744504) (lf 4764803079)) (node (lf 11068532865973856010252) (lf 1144024269602144328) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 48933703852041) (lf 139646433132574) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927719) (lf 1130522266074546232) (lf 7449927719) (lf 7449927719))) (node (node (lf 25840603766799) (lf 3449251) (lf 9076897090125446414440) (lf 25840603766799)) (node (lf 31339638579237) (lf 8264916043329066860560) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395977) (lf 7896071250339426730030) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943791) (lf 1152999579059339272) (lf 16040943791) (lf 16040943791))) (node (node (lf 118209782145171) (lf 864780748853870616) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655833) (lf 83568521101336) (lf 3825655833) (lf 3825655833)) (node (lf 48934106603545) (lf 900819986669961270) (lf 48934106603545) (lf 48934106603545)) (node (lf 1144050111280234678) (lf 9003074034455920082956) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 303139) (lf 963864884029186092) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 8265105198911463276568) (lf 12819292335) (lf 12819292335)) (node (lf 1827031) (lf 9372026971011221946454) (lf 1827031) (lf 1827031)) (node (lf 3211529) (lf 9076689879462610255894) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3490125) (lf 972885277557784644) (lf 7305658333200028598407)) (node (lf 61026049777679) (lf 131948912214083) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044953874296258756) (lf 7527082324569524437036) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7584161895) (lf 1130538759554515012) (lf 7584161895) (lf 7584161895))) (node (node (lf 44531361898505) (lf 3506559) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322573477) (lf 810727103401459728) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309215443) (lf 8265105211006091182126) (lf 16309215443) (lf 16309215443)) (node (lf 16175194349) (lf 8560036922513145774088) (lf 16175194349) (lf 16175194349))) (node (node (lf 1677893641) (lf 1144021517937393688) (lf 1677893641) (lf 1677893641)) (node (lf 864792845495992472) (lf 6715398552731947221016) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709622509721) (lf 7896107289032050409536) (lf 123709622509721) (lf 123709622509721)) (node (lf 1693418338862694456) (lf 9002839848374808018958) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 8412526040113556504708) (lf 918833285130903604) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 1144008871808172062) (lf 581699) (lf 581699)) (node (lf 843877) (lf 1130537656016338952) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 1153051257046138902) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155653) (lf 3244321) (lf 747687703466000420) (lf 155653)) (node (lf 12282355879) (lf 1008905283517022260) (lf 12282355879) (lf 12282355879)) (node (lf 1663171) (lf 918829986595848222) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 891789696731144204) (lf 1892581) (lf 1892581))) (node (node (lf 79791760533807327459983364) (lf 3391829) (lf 140750642348100) (lf 79791760533807327459983364)) (node (lf 11142328850567594819598) (lf 1144031961552699459) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1663051) (lf 7084369473998944649260) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040712) (lf 1130531063107223622) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5435957257) (lf 878285499884830736) (lf 5435957257) (lf 5435957257)) (node (lf 134702591025301) (lf 7084369458605781860368) (lf 134702591025301) (lf 134702591025301)) (node (lf 46734814781461) (lf 9372026949020989390894) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175177961) (lf 9002839845076273135624) (lf 16175177961) (lf 16175177961))) (node (node (lf 3825410057) (lf 107214061027358) (lf 3825410057) (lf 3825410057)) (node (lf 516147) (lf 7895990173451506008088) (lf 516147) (lf 516147)) (node (lf 123159866687640) (lf 7896125303430559924288) (lf 123159866687640) (lf 123159866687640)) (node (lf 2056435) (lf 1062927584633421838) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1335443) (lf 3359023) (lf 1153022670817132582) (lf 1335443)) (node (lf 1908901) (lf 918841539252813888) (lf 1908901) (lf 1908901)) (node (lf 12027664485213765386246) (lf 900819985864507422) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315726437) (lf 1130494776001740822) (lf 7315726437) (lf 7315726437))) (node (node (lf 1138699) (lf 3473761) (lf 9003056051943247773766) (lf 1138699)) (node (lf 16174669997) (lf 7379382255796850196496) (lf 16174669997) (lf 16174669997)) (node (lf 100344827939109294114947140) (lf 8855337969871575646252) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194605) (lf 1130538760896692312) (lf 7584194605) (lf 7584194605))) (node (node (lf 945853788350218387) (lf 900827137522073616) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 65424633258023) (lf 900799095949033488) (lf 65424633258023) (lf 65424633258023)) (node (lf 103366625961301253300994070) (lf 900818887158333492) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852564565) (lf 1107960283043332104) (lf 7852564565) (lf 7852564565))) (node (node (lf 972878684850667656) (lf 117653515821086) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548349) (lf 819738700702728216) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 8855355999663247949896) (lf 1827027) (lf 1827027)) (node (lf 140204310388959) (lf 8559964871516177481748) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 13221568645) (lf 3506491) (lf 9002902921859335503928) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 918844280247222339) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453641) (lf 1008916274136809502) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 1130511269750145062) (lf 15906676901) (lf 15906676901))) (node (node (lf 11610988683) (lf 3375473) (lf 140753863868496) (lf 11610988683)) (node (lf 16174817425) (lf 1008885487810887696) (lf 16174817425) (lf 16174817425)) (node (lf 16040681671) (lf 810743596075876398) (lf 16040681671) (lf 16040681671)) (node (lf 69826572574767) (lf 1130538762775740532) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 47832447000599) (lf 1144003925214478352) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 9371909838938003128336) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 9371909858729212428340) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798679) (lf 7231952416195958210572) (lf 7986798679) (lf 7986798679))) (node (node (lf 6509813785) (lf 810742495423397932) (lf 6509813785) (lf 6509813785)) (node (lf 4362592287) (lf 8855337958876459368472) (lf 4362592287) (lf 4362592287)) (node (lf 1810637) (lf 9371909871923351961676) (lf 1810637) (lf 1810637)) (node (lf 3187075) (lf 7305658333195195957270) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3260743) (lf 9003074058645175894072) (lf 4765048839)) (node (lf 11611185293) (lf 1008918473160097859) (lf 11611185293) (lf 11611185293)) (node (lf 99135754527527676485861384) (lf 1144037459110920222) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577798375) (lf 1130537659237564472) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731956875) (lf 3391869) (lf 9076897092324469669996) (lf 9731956875)) (node (lf 31339638464533) (lf 7379481334988652527632) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843418129) (lf 8265042160611307880494) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 6124994647185017716744) (lf 1974385) (lf 1974385))) (node (node (lf 7896026202252887867526) (lf 918823944382414872) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11511056563710617616408) (lf 6641602569237720039448) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 48934106505241) (lf 8265060179407863906358) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986913369) (lf 6789077437138304417806) (lf 7986913369) (lf 7986913369))) (node (node (lf 1400995) (lf 1080958476085649452) (lf 1400995) (lf 1400995)) (node (lf 4362592313) (lf 9372026936926361485336) (lf 4362592313) (lf 4362592313)) (node (lf 6510338129) (lf 882780298318929928) (lf 6510338129) (lf 6510338129)) (node (lf 3195149) (lf 1107967979624726550) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3260709) (lf 891802891542118436) (lf 1106053)) (node (lf 100617059360903) (lf 1144013272338382900) (lf 100617059360903) (lf 100617059360903)) (node (lf 55531042086981) (lf 1080959575597105182) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876131) (lf 1130538755796418572) (lf 1876131) (lf 1876131))) (node (node (lf 9740205143287027277828) (lf 3359063) (lf 9003074065242245660740) (lf 9740205143287027277828)) (node (lf 11745419407) (lf 1080987068958376032) (lf 11745419407) (lf 11745419407)) (node (lf 1679563) (lf 8855256905078282829868) (lf 1679563) (lf 1679563)) (node (lf 16175145161) (lf 1130538759688732742) (lf 16175145161) (lf 16175145161))) (node (node (lf 9731956873) (lf 774708755769425936) (lf 9731956873) (lf 9731956873)) (node (lf 6936804533563976614036) (lf 7896026197850478526480) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632900) (lf 7896026217641687826484) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1990771) (lf 7969876220142187741192) (lf 1990771) (lf 1990771))) (node (node (lf 84628054252196339615170568) (lf 100066497314846) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 352283) (lf 6715425574329711493144) (lf 352283) (lf 352283)) (node (lf 761939) (lf 963875879145603136) (lf 761939) (lf 761939)) (node (lf 208914994659388) (lf 8560262105793049591822) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 872488965) (lf 3391797) (lf 1062940778772955174) (lf 872488965)) (node (lf 15637880969) (lf 963875884313002048) (lf 15637880969) (lf 15637880969)) (node (lf 14430052551) (lf 1008906378532012062) (lf 14430052551) (lf 14430052551)) (node (lf 7852630117) (lf 1130531059885998102) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624254603) (lf 3195235) (lf 1153051260267364422) (lf 13624254603)) (node (lf 12953444497) (lf 8264825971336519286800) (lf 12953444497) (lf 12953444497)) (node (lf 100344827939107644646129676) (lf 8265060173910305767468) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057823949) (lf 1130537662458789992) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10182836929063844724740) (lf 89619862028304) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104703966975552176150) (lf 9371846788543219826704) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415315) (lf 9371846808334429126708) (lf 135804250415315) (lf 135804250415315)) (node (lf 134706416615604) (lf 8707908112678497615880) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 12684796045) (lf 123156241842206) (lf 12684796045) (lf 12684796045)) (node (lf 4094074925) (lf 9371765728147973521432) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 1080973869248577608) (lf 2056403) (lf 2056403)) (node (lf 9445881521099197104318) (lf 7969822183543728963604) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 1062950674377605176) (lf 11074183301)) (node (lf 33538124849165) (lf 1008916274136809539) (lf 33538124849165) (lf 33538124849165)) (node (lf 48933703852101) (lf 963882476215304222) (lf 48933703852101) (lf 48933703852101)) (node (lf 9003074085041038983332) (lf 1130537658029604902) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11611021453) (lf 3482023) (lf 9076861052532334362712) (lf 11611021453)) (node (lf 12282405043) (lf 6641602564839673528336) (lf 12282405043) (lf 12282405043)) (node (lf 16040648847) (lf 7379517380278345973806) (lf 16040648847) (lf 16040648847)) (node (lf 140203907735787) (lf 6789032397843495747592) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 84022336846697872777953286) (lf 83567380250648) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 774702701744472088) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076770979996205891734) (lf 7379562420672666271798) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310421719) (lf 9002839847275296391180) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 4362280977) (lf 864785690951942188) (lf 4362280977) (lf 4362280977)) (node (lf 8523341879) (lf 8265060162915189489688) (lf 8523341879) (lf 8523341879)) (node (lf 6510338079) (lf 1008923970718318676) (lf 6510338079) (lf 6510338079)) (node (lf 3350935) (lf 8560117995003019984918) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3424585) (lf 1153052358839484472) (lf 13355786375)) (node (lf 130303739076749) (lf 1080976073842098252) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906183) (lf 7527055302971760164908) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911047) (lf 1130512371275055172) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745222795) (lf 3506557) (lf 11745222795) (lf 11745222795)) (node (lf 64324987297813) (lf 8264925050528321617936) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192721) (lf 7896125293534955274286) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695761) (lf 9002686722688942260232) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1677910037) (lf 1008889885857439768) (lf 1677910037) (lf 1677910037)) (node (lf 12953526455) (lf 7527046284777389129752) (lf 12953526455) (lf 12953526455)) (node (lf 53332287332377) (lf 8265105215404137693238) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986683961) (lf 1153011674090078222) (lf 7986683961) (lf 7986683961))) (node (node (lf 10773132750418740527108) (lf 918829992434565166) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 141300197744825) (lf 864785690750451742) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345474265) (lf 137997836746760) (lf 141302345474265) (lf 141302345474265)) (node (lf 3457297) (lf 1153040261929697302) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1071946878650286116) (lf 1597573)) (node (lf 11208532105) (lf 1008906378532118582) (lf 11208532105) (lf 11208532105)) (node (lf 125907840344261) (lf 900818886352863262) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 1130534357884059662) (lf 1892515) (lf 1892515))) (node (node (lf 13490004103) (lf 3359067) (lf 972886377069412422) (lf 13490004103)) (node (lf 16040452239) (lf 1144046257687216240) (lf 16040452239) (lf 16040452239)) (node (lf 1663115) (lf 7896071249239915102252) (lf 1663115) (lf 1663115)) (node (lf 13355938164705535279146) (lf 138004547862608) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1543675923) (lf 810727102260609040) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 7379562399781945344016) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726246480931749908) (lf 7379562419573154644020) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662515) (lf 891787498379329544) (lf 16443662515) (lf 16443662515))) (node (node (lf 119307280507017) (lf 107215269134366) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548459) (lf 810731501447970840) (lf 1548459) (lf 1548459)) (node (lf 778315) (lf 8265105220901695832128) (lf 778315) (lf 778315)) (node (lf 1720444884563640382) (lf 9003056021156922195982) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 2483134469) (lf 3408183) (lf 9076861025044543668262) (lf 2483134469)) (node (lf 3020251147) (lf 1008911876090257472) (lf 3020251147) (lf 3020251147)) (node (lf 8486466154191170060422) (lf 918839882200645662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 1130504672546062372) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3228009) (lf 1098997064119550032) (lf 1155085)) (node (lf 1417361) (lf 783705503086919696) (lf 1417361) (lf 1417361)) (node (lf 121509793800333) (lf 1144008871808499756) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855504637150434525356) (lf 1130537662727225452) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10268876933) (lf 963849490866397200) (lf 10268876933) (lf 10268876933)) (node (lf 101717107859607) (lf 8855355968876922372112) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 8855355988668131672116) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443539636) (lf 9003074032256896827400) (lf 16443539636) (lf 16443539636))) (node (node (lf 14765490324) (lf 131948912074782) (lf 14765490324) (lf 14765490324)) (node (lf 12953559213) (lf 7896071238244798824472) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 8855446071655795523656) (lf 6510321749) (lf 6510321749)) (node (lf 141304358772929) (lf 1098959680724140052) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 8560262128882793775160) (lf 1006706695)) (node (lf 11068532857727317475340) (lf 1080973874818842696) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933166948361) (lf 117653516222494) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274535) (lf 1130512370469748792) (lf 7047274535) (lf 7047274535))) (node (node (lf 13758734477) (lf 3375481) (lf 1153056759033544792) (lf 13758734477)) (node (lf 16308953267) (lf 7527046280379342618640) (lf 16308953267) (lf 16308953267)) (node (lf 130856783528078) (lf 7379562416274619760686) (lf 130856783528078) (lf 130856783528078)) (node (lf 140203907735727) (lf 8559928836122088685576) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 100615582834823) (lf 783715955561054232) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655861) (lf 864774695634059288) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348821) (lf 8265006136212335362102) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310192311) (lf 8560262104693537964044) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1297071879068254224) (lf 918841537910636588) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 12953575607) (lf 1008889885857841176) (lf 12953575607) (lf 12953575607)) (node (lf 15101321431) (lf 1144046255204073556) (lf 15101321431) (lf 15101321431)) (node (lf 3547567) (lf 9076680872263355498518) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 3391821) (lf 7969885260326791331908) (lf 11208417415)) (node (lf 61026049810471) (lf 123151745450051) (lf 61026049810471) (lf 61026049810471)) (node (lf 119310502109321) (lf 9371729710346070769708) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 1130522266879852612) (lf 15503777959) (lf 15503777959))) (node (node (lf 9346855575561) (lf 3408255) (lf 9346855575561) (lf 9346855575561)) (node (lf 93091568025198314593222676) (lf 7084360451406527102992) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 1008901980485746734) (lf 1728595) (lf 1728595)) (node (lf 1657386792662138960) (lf 1153011673687425032) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 3825410071) (lf 1080947480969371672) (lf 3825410071) (lf 3825410071)) (node (lf 106115288703129) (lf 8855211858086892765208) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510288921) (lf 9372026953419035902006) (lf 6510288921) (lf 6510288921)) (node (lf 7047159865) (lf 7969822180245194080270) (lf 7047159865) (lf 7047159865))) (node (node (lf 15369347237) (lf 864790095440904244) (lf 15369347237) (lf 15369347237)) (node (lf 17248559289) (lf 963864884028997662) (lf 17248559289) (lf 17248559289)) (node (lf 140752589668572) (lf 1130533257969762312) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162391) (lf 1153049058022850582) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 9003074047650059616292) (lf 1597575)) (node (lf 12416508041) (lf 900825483422752832) (lf 12416508041) (lf 12416508041)) (node (lf 8412634141899923931268) (lf 1008905279020367902) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 1130512368053829652) (lf 1990851) (lf 1990851))) (node (node (lf 110511187435657) (lf 3490139) (lf 1098987168514834502) (lf 110511187435657)) (node (lf 8781505959233624260750) (lf 6420151563962208682000) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162629) (lf 7527172396562072010796) (lf 59928820162629) (lf 59928820162629)) (node (lf 15772246187) (lf 1130531064315183192) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161191059) (lf 864770297789153296) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 8265006115321614434320) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 8265006135112823734324) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056519836713138) (lf 972852292208951304) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119309428007049) (lf 112163272884254) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056383) (lf 9371756720948718764056) (lf 2056383) (lf 2056383)) (node (lf 1827037) (lf 9371954901322555981888) (lf 1827037) (lf 1827037)) (node (lf 141304358953199) (lf 1153052356020912142) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 8707746009480191049784) (lf 4630814725)) (node (lf 11611234443) (lf 1080971125838446656) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 1080969471201902622) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 1130537657895387172) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887652990688889487364) (lf 3211631) (lf 1099008059235991632) (lf 9887652990688889487364)) (node (lf 16174653585) (lf 900799095143383056) (lf 16174653585) (lf 16174653585)) (node (lf 1062962225558880396) (lf 9371954890327439704108) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 140754334613612) (lf 1957999) (lf 1957999))) (node (node (lf 810731505810817156) (lf 1008913528579162128) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135801968418967) (lf 1080943082922999824) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 1080962874132299828) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986896951) (lf 1153055654153191432) (lf 7986896951) (lf 7986896951))) (node (node (lf 6375596055) (lf 139651063988254) (lf 6375596055) (lf 6375596055)) (node (lf 1548461) (lf 7527172385566955733016) (lf 1548461) (lf 1548461)) (node (lf 761941) (lf 1080976068271833164) (lf 761941) (lf 761941)) (node (lf 141304291655872) (lf 1153055654958497812) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 2617368583) (lf 3342661) (lf 8707908139066776682552) (lf 2617368583)) (node (lf 11611234469) (lf 112155823800387) (lf 11611234469) (lf 11611234469)) (node (lf 57729796874249) (lf 1008923970718318622) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798663) (lf 1130531062167699512) (lf 7986798663) (lf 7986798663))) (node (node (lf 25840603750411) (lf 3539321) (lf 1153055660595642472) (lf 25840603750411)) (node (lf 64325255864371) (lf 8855211853688846254096) (lf 64325255864371) (lf 64325255864371)) (node (lf 62127843418185) (lf 8265006131814288850990) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718439) (lf 6789068426640514777096) (lf 17114718439) (lf 17114718439))) (node (node (lf 118209782145159) (lf 864774695835664408) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953542169) (lf 963853888912605208) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287348809) (lf 7896107283534492270646) (lf 53332287348809) (lf 53332287348809)) (node (lf 1112522164304265398) (lf 9076861010750892507148) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 319523) (lf 1008900885470511148) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 8855401009271242670104) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 9372026976508780085344) (lf 17114587351) (lf 17114587351)) (node (lf 3227913) (lf 1153030366324899862) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122313) (lf 3178833) (lf 1044942872669454404) (lf 1122313)) (node (lf 11142112669538808283150) (lf 139646433132611) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 972888033719779464) (lf 810742496564248620) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7047274569) (lf 140754334285892) (lf 7047274569) (lf 7047274569))) (node (node (lf 5435957263) (lf 3539327) (lf 5435957263) (lf 5435957263)) (node (lf 134702322573461) (lf 7896017190651223769104) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134419) (lf 8855401021365870575662) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363561) (lf 828737103596027912) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3825410069) (lf 94568939094046) (lf 3825410069) (lf 3825410069)) (node (lf 516157) (lf 7084333434206809341976) (lf 516157) (lf 516157)) (node (lf 119311441666201) (lf 8265042170506912530496) (lf 119311441666201) (lf 119311441666201)) (node (lf 13872483031964266987576) (lf 9076626824669780443150) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 1368103) (lf 98966985932852) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 810743593928343582) (lf 614467) (lf 614467)) (node (lf 827459) (lf 1130538755527983112) (lf 827459) (lf 827459)) (node (lf 3408159) (lf 9076870023447705403414) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 286739) (lf 3277089) (lf 828752496758816804) (lf 286739)) (node (lf 11745419399) (lf 1008905279020490804) (lf 11745419399) (lf 11745419399)) (node (lf 1728707) (lf 95663149137950) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 1130512367516958732) (lf 1925349) (lf 1925349))) (node (node (lf 9740205138888510980100) (lf 3424597) (lf 8560262135479863541828) (lf 9740205138888510980100)) (node (lf 11745452199) (lf 1080987063388209187) (lf 11745452199) (lf 11745452199)) (node (lf 7181279307) (lf 7379517379178834346028) (lf 7181279307) (lf 7181279307)) (node (lf 15638257865) (lf 1130533262130511942) (lf 15638257865) (lf 15638257865))) (node (node (lf 10035389073414974177288) (lf 89619861585936) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 103915996881045) (lf 7379517363785671557136) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610181) (lf 7084369478396991160372) (lf 64327403610181) (lf 64327403610181)) (node (lf 17248952557) (lf 1153022668803866632) (lf 17248952557) (lf 17248952557))) (node (node (lf 5972893705) (lf 98966985670686) (lf 5972893705) (lf 5972893705)) (node (lf 516139) (lf 8264925054926368129048) (lf 516139) (lf 516139)) (node (lf 119311374549144) (lf 8265060184905422045248) (lf 119311374549144) (lf 119311374549144)) (node (lf 2056427) (lf 1098956382189256718) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1597587) (lf 3408175) (lf 882796791798988838) (lf 1597587)) (node (lf 1515657) (lf 105564055699520) (lf 1515657) (lf 1515657)) (node (lf 12027736542807803314182) (lf 918834384642424862) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852597349) (lf 1130504671606538262) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739467) (lf 3490145) (lf 1153049061244076102) (lf 1006739467)) (node (lf 1581231) (lf 7526956208386795044880) (lf 1581231) (lf 1581231)) (node (lf 100344237589254090412032012) (lf 9371846803936382615596) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722466349) (lf 140754334449752) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1220629) (lf 918823943845543952) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 7896107262643771342864) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 7896107282434980642868) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852433461) (lf 140746615816200) (lf 7852433461) (lf 7852433461))) (node (node (lf 972878684850651272) (lf 117658683621406) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362575925) (lf 7896026202248525037592) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 9371864833728054919240) (lf 1827019) (lf 1827019)) (node (lf 140204310388927) (lf 9076473705580984451092) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 10000375941) (lf 3522875) (lf 1153030368606601272) (lf 10000375941)) (node (lf 1417261) (lf 109956800512067) (lf 1417261) (lf 1417261)) (node (lf 57730333745223) (lf 1080973869248479262) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547845) (lf 1130512369261789222) (lf 16443547845) (lf 16443547845))) (node (node (lf 13758472331) (lf 3408241) (lf 9003056061838852423768) (lf 13758472331)) (node (lf 1080969475363537040) (lf 1080943082922557456) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 13624729743) (lf 8264952088618760306734) (lf 13624729743) (lf 13624729743)) (node (lf 13503584177088541573222) (lf 140753863868443) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 47830836371475) (lf 1143993478645571600) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651925142) (lf 8855446040869469945872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571270) (lf 8855446060660679245876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 828739302619283468) (lf 7986667575) (lf 7986667575))) (node (node (lf 4362330129) (lf 878300894926897196) (lf 4362330129) (lf 4362330129)) (node (lf 8523358271) (lf 9371846792941266337816) (lf 8523358271) (lf 8523358271)) (node (lf 1826911) (lf 8855446073854818779212) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 9076545764274534137878) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3293511) (lf 9076861034940148318264) (lf 9597689991)) (node (lf 15906218149) (lf 1008918479804039244) (lf 15906218149) (lf 15906218149)) (node (lf 119310502125765) (lf 1144046255204073502) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257863) (lf 1130538758749208632) (lf 15638257863) (lf 15638257863))) (node (node (lf 96216999387271) (lf 3416479) (lf 1153055660864077932) (lf 96216999387271)) (node (lf 64325255864357) (lf 7527055287578597376016) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192777) (lf 8855337970971087274030) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946281) (lf 7305586267904576503816) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963870386017198214) (lf 918817891968114712) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 106115288719541) (lf 6715389545532692463640) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973401625) (lf 8855355989767643299894) (lf 5973401625) (lf 5973401625)) (node (lf 7986913337) (lf 675618014800035854) (lf 7986913337) (lf 7986913337))) (node (node (lf 1466531) (lf 1080971124496269356) (lf 1466531) (lf 1466531)) (node (lf 4362575929) (lf 783720896249823262) (lf 4362575929) (lf 4362575929)) (node (lf 6510288977) (lf 1130511267736879112) (lf 6510288977) (lf 6510288977)) (node (lf 3244303) (lf 140747555340310) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 972867685371740196) (lf 1138821)) (node (lf 8486322024707295297670) (lf 900819991971561526) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412128261) (lf 1144009971319816222) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925351) (lf 1130504671069667342) (lf 1925351) (lf 1925351))) (node (node (lf 84122371432583) (lf 3408215) (lf 9076861041537218084932) (lf 84122371432583)) (node (lf 16040452263) (lf 1144037461594194016) (lf 16040452263) (lf 16040452263)) (node (lf 15772262603) (lf 7379562415175108132908) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461640) (lf 140754334302278) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731940489) (lf 783715955024183312) (lf 9731940489) (lf 9731940489)) (node (lf 9002857885867424759972) (lf 8264961079325340647440) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762089264516544363790356) (lf 8264961099116549947444) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13651122103080490516530) (lf 8560172030501967134728) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 84122774184073) (lf 100060054863902) (lf 84122774184073) (lf 84122774184073)) (node (lf 11584834534455200006170) (lf 7084360455804573614104) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761931) (lf 1008911876090396736) (lf 761931) (lf 761931)) (node (lf 208914457788476) (lf 9002983963562884136974) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 1409359877) (lf 3424565) (lf 1098969576328790054) (lf 1409359877)) (node (lf 1044936279761125512) (lf 963875879145463872) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13490512007) (lf 1080963973643681822) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 1130537656955863062) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 3309923) (lf 1153055658313941062) (lf 11476787339)) (node (lf 16174817455) (lf 8855121781696298680336) (lf 16174817455) (lf 16174817455)) (node (lf 100344827939109294114897932) (lf 9371864818334892130348) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057627309) (lf 1130538761970434152) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10268876947) (lf 79170474893328) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407757334) (lf 918813494458548240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 918833285667848244) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443654324) (lf 8781695088973470040072) (lf 16443654324) (lf 16443654324))) (node (node (lf 14832279693) (lf 123151745310750) (lf 14832279693) (lf 14832279693)) (node (lf 499765) (lf 7379562404179991855128) (lf 499765) (lf 499765)) (node (lf 2056395) (lf 1144024264971288648) (lf 2056395) (lf 2056395)) (node (lf 9408965512754617893054) (lf 891794095449096212) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 1071957873766563896) (lf 13221666949)) (node (lf 59926403915789) (lf 1008916280780783688) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 1008918473160097822) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 1130538757541249062) (lf 1892455) (lf 1892455))) (node (node (lf 13758505101) (lf 3359091) (lf 1153051261475323992) (lf 13758505101)) (node (lf 12148170899) (lf 6715389541134645952528) (lf 12148170899) (lf 12148170899)) (node (lf 130856783528134) (lf 819750795330633774) (lf 130856783528134) (lf 130856783528134)) (node (lf 16175194347) (lf 8707493781512778776584) (lf 16175194347) (lf 16175194347))) (node (node (lf 84023517546404981246148614) (lf 107212584501272) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 783709901133430808) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 7527136373262611120182) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310421687) (lf 1062926485121794060) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 6509764625) (lf 878307491996762156) (lf 6509764625) (lf 6509764625)) (node (lf 4228243487) (lf 8855355973274968883224) (lf 4228243487) (lf 4228243487)) (node (lf 8523604055) (lf 1080981565829988436) (lf 8523604055) (lf 8523604055)) (node (lf 3416479) (lf 9076626829067826954262) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10134610055) (lf 3457353) (lf 9076897063737167347768) (lf 10134610055)) (node (lf 8707709974640019669132) (lf 1144026463994478659) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502125705) (lf 783720898799976492) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911015) (lf 107757508788251) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745222791) (lf 3539325) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593337380) (lf 8855220860888101011472) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12396644407632368042000) (lf 8265060175009817395246) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13577312605488510992464) (lf 9076473698983914684424) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13745439023113) (lf 1008889885857701912) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719513) (lf 774702704428941336) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973385289) (lf 8855401025763917086774) (lf 5973385289) (lf 5973385289)) (node (lf 7852597337) (lf 6789149494732342476814) (lf 7852597337) (lf 7852597337))) (node (node (lf 10773348923200854310916) (lf 1008901984982138926) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17248559295) (lf 900814488306286622) (lf 17248559295) (lf 17248559295)) (node (lf 1153045214564942040) (lf 972852292208517128) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3424531) (lf 8707908120375079010326) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 1098968476817162276) (lf 1138823)) (node (lf 1515687) (lf 1008913531129298998) (lf 1515687) (lf 1515687)) (node (lf 112713432342661) (lf 918833285130780702) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 140754333843470) (lf 1990891) (lf 1990891))) (node (node (lf 10268778629) (lf 3391835) (lf 1044943972181082182) (lf 10268778629)) (node (lf 96218744414351) (lf 1144046255204073539) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 8265006130714777223212) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 138005084799056) (lf 16040960235) (lf 16040960235))) (node (node (lf 82814444134824463330082835) (lf 878300893047848976) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002857885867424645268) (lf 7527136352371890192400) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400518164) (lf 7527136372163099492404) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880275) (lf 7969885227341442498568) (lf 16577880275) (lf 16577880275))) (node (node (lf 119309428007063) (lf 109955995164702) (lf 119309428007063) (lf 119309428007063)) (node (lf 2056381) (lf 7896017195049270280216) (lf 2056381) (lf 2056381)) (node (lf 778267) (lf 8855401031261475225664) (lf 778267) (lf 778267)) (node (lf 1720444884563509310) (lf 9003074035555431710734) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 1153051258119880742) (lf 4630618117)) (node (lf 7181017131) (lf 1008913531800387648) (lf 7181017131) (lf 7181017131)) (node (lf 1646665) (lf 105558753935390) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 137999715794980) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740152582155) (lf 3309929) (lf 140751984590928) (lf 24740152582155)) (node (lf 1974445) (lf 810727101253795856) (lf 1974445) (lf 1974445)) (node (lf 130305886822541) (lf 8265105209906579554348) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994218401956012) (lf 1108015258624950299) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 12147957909) (lf 963877532305375248) (lf 12147957909) (lf 12147957909)) (node (lf 135802102669479) (lf 9371864802941729341456) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 9371864822732938641460) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 9076861008551869251592) (lf 2023543) (lf 2023543))) (node (node (lf 14765490316) (lf 131954482479134) (lf 14765490316) (lf 14765490316)) (node (lf 1581245) (lf 8265006119719660945432) (lf 1581245) (lf 1581245)) (node (lf 6510321741) (lf 9372026963314640552008) (lf 6510321741) (lf 6510321741)) (node (lf 141303419248833) (lf 9003074038853966594068) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1543577607) (lf 3178821) (lf 8707836081472738623544) (lf 1543577607)) (node (lf 11068532865973856059404) (lf 1144024267454660680) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729259970569) (lf 123151745450014) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986864231) (lf 101160438923291) (lf 7986864231) (lf 7986864231))) (node (node (lf 7527046280383705464964) (lf 3408249) (lf 9003074085033454960744) (lf 7527046280383705464964)) (node (lf 8929043885775664726162) (lf 774698306382430224) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130856783495310) (lf 7527136368864564609070) (lf 130856783495310) (lf 130856783495310)) (node (lf 16175194287) (lf 8707502788712033533960) (lf 16175194287) (lf 16175194287))) (node (node (lf 118207768879239) (lf 810731500307120152) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953558553) (lf 900803493189894168) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106603593) (lf 8855301946572114755638) (lf 48934106603593) (lf 48934106603593)) (node (lf 1144050111280365782) (lf 9002983962463372509196) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1297089471254298640) (lf 94568939421740) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 12953575599) (lf 1080947480969510936) (lf 12953575599) (lf 12953575599)) (node (lf 1843423) (lf 8855446079352376918102) (lf 1843423) (lf 1843423)) (node (lf 3383707) (lf 1153029266813255702) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355901063) (lf 3440973) (lf 8560181070686570725444) (lf 13355901063)) (node (lf 34637770711055) (lf 123158389325908) (lf 34637770711055) (lf 34637770711055)) (node (lf 128106595131529) (lf 7084360466799689891884) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 1130531062973005892) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1140973581) (lf 3441023) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740181) (lf 7379508356586416799760) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167571) (lf 1080959575597416494) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792527921232) (lf 7305658325498614562824) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 31337759301641) (lf 1144003925751349272) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416622745) (lf 9371720692151699734552) (lf 12416622745) (lf 12416622745)) (node (lf 5973286937) (lf 7527172407557188288576) (lf 5973286937) (lf 5973286937)) (node (lf 1693418338862825560) (lf 8560117990604973473806) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 12148056197) (lf 864790088998453300) (lf 12148056197) (lf 12148056197)) (node (lf 1153027620231151800) (lf 1008900880973791262) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668568) (lf 1130534357481406472) (lf 140752589668568) (lf 140752589668568)) (node (lf 3277079) (lf 9003074039953478221846) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204363) (lf 3375405) (lf 9076861023945032040484) (lf 1204363)) (node (lf 15637880999) (lf 900827140743299136) (lf 15637880999) (lf 15637880999)) (node (lf 1026930679425286276) (lf 1080962874132037662) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990819) (lf 1130522263658627092) (lf 1990819) (lf 1990819))) (node (node (lf 13490069641) (lf 3318163) (lf 1107994367903793222) (lf 13490069641)) (node (lf 1433773) (lf 6641512492847125954576) (lf 1433773) (lf 1433773)) (node (lf 44535388872717) (lf 900814489111822380) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 1130533263338471512) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 878307490117713936) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508519) (lf 8855301925681393827856) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254295) (lf 8855301945472603127860) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007157) (lf 1044909887320621064) (lf 2007157) (lf 2007157))) (node (node (lf 828746454143238280) (lf 10939432990) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466539) (lf 7084369463003828371480) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 9372026958916594040896) (lf 1810643) (lf 1810643)) (node (lf 141304358953151) (lf 9076897040647423164430) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 9002893914660080746552) (lf 9463472261)) (node (lf 15772000427) (lf 1144019869408149568) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 1144019866924613662) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 1130538757407031332) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797105876965343236) (lf 3244399) (lf 1108015258624950352) (lf 9887797105876965343236)) (node (lf 1581201) (lf 918813493921300496) (lf 1581201) (lf 1581201)) (node (lf 1062970472097464460) (lf 9372026947921477763116) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826572574827) (lf 1130537662861443182) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1237015) (lf 1080953530431176720) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 1143993478645710864) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164759) (lf 1144013269855010868) (lf 135804116164759) (lf 135804116164759)) (node (lf 8523800679) (lf 1152999579327774732) (lf 8523800679) (lf 8523800679))) (node (node (lf 86441664369572064459407374) (lf 783720904101576748) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 900803493995544600) (lf 1564735) (lf 1564735)) (node (lf 761933) (lf 1144026463994544204) (lf 761933) (lf 761933)) (node (lf 1157564758318907584) (lf 738672807629848598) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 4764852231) (lf 3162439) (lf 9003056044246666379320) (lf 4764852231)) (node (lf 11611234445) (lf 112163272949836) (lf 11611234445) (lf 11611234445)) (node (lf 57730333745161) (lf 1080981565829988382) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798631) (lf 1130533261190987832) (lf 7986798631) (lf 7986798631))) (node (node (lf 25840603750407) (lf 3187075) (lf 1153056760107286632) (lf 25840603750407)) (node (lf 29140480991253) (lf 9371720687753653223440) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535388905489) (lf 9371810776238875213870) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040911023) (lf 666607517010395144) (lf 16040911023) (lf 16040911023))) (node (node (lf 819738705199775878) (lf 878307490654584856) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4362543157) (lf 1008889885857398808) (lf 4362543157) (lf 4362543157)) (node (lf 6510288983) (lf 8265042165009354391606) (lf 6510288983) (lf 6510288983)) (node (lf 1144050110474928310) (lf 1153051256375050252) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 352291) (lf 1008900880973979692) (lf 352291) (lf 352291)) (node (lf 17114325167) (lf 9371909843336049639448) (lf 17114325167) (lf 17114325167)) (node (lf 2089183) (lf 1130485978969063432) (lf 2089183) (lf 2089183)) (node (lf 3260681) (lf 1044917583902015510) (lf 3260681) (lf 3260681)))) (node (node (node (lf 40133315338245) (lf 3244369) (lf 1062957271447371844) (lf 40133315338245)) (node (lf 11142328850567594852390) (lf 1008923970718318659) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1044945627757707400) (lf 8264952087519248678956) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584161893) (lf 138001997496390) (lf 7584161893) (lf 7584161893))) (node (node (lf 1140957193) (lf 684626310546522128) (lf 1140957193) (lf 1140957193)) (node (lf 103916265447573) (lf 8264952072126085890064) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309182611) (lf 9371909855430677545006) (lf 16309182611) (lf 16309182611)) (node (lf 16175194345) (lf 7969822176946659196936) (lf 16175194345) (lf 16175194345))) (node (node (lf 5972893717) (lf 94562496643102) (lf 5972893717) (lf 5972893717)) (node (lf 499763) (lf 7379481339386699038744) (lf 499763) (lf 499763)) (node (lf 123709622395033) (lf 8855337980866691924032) (lf 123709622395033) (lf 123709622395033)) (node (lf 1693418338057388088) (lf 1153022669206519822) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10846928735012479320070) (lf 98961684193332) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 680003) (lf 819750793317302302) (lf 680003) (lf 680003)) (node (lf 827427) (lf 140754333794312) (lf 827427) (lf 827427)) (node (lf 3440927) (lf 9076897045045469675542) (lf 3440927) (lf 3440927)))))))
set_option maxRecDepth 524288 in
private def p38578 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x471a931c4012229498602b814f000a022292fc173011149761939248a4b71dd43b79007060a405a92cc031005a3d0a92bc65d0a4210a292ac8b70112494e44f87e0869719c4036843486930d241cc834aa4a300fc084921aa33f076c8cf524983ba4922927c8170fcf234c3f3524d8a6e10d2925c1dd0402478c04452498caa0184101524783ba04540b8831d0406053c922c819062f23043fb4313862e0e4c18952438bb610b42a352418baa17c291fc5d70be948f62ef86d30f5145be1ef916ea4770eac1d88c7682cf168c2ce83dd0f55058e0b3801902c51cd624684d08e5f1cd4304872e8d77007c063911a8d6f1aec30386b6a47316fc05d858f0d5248de12b923591d6208e46688228163135c26780b101e12396391878b11ca23ac47388cd118e208c379810304ad48ce45888df10be47ba918c233050548be32581faa45b08cc362828311ca239c413522b8b8617c27cacf951772071c5b052298802192c0fd81330052031c2105227a44e256c0e3894aa44f07040e689909f2b07040e68c3c9f1b0f6c1a14f75a44603f47c68f749f1f04640b04f7b8c0a181c3714f759eea3ddc3b78f7a9f1b3e343ba87711f1d3e367c687731f2944160e48b4e9eb344141414f57909222e2405c1dd084e218443388e1113e202c40d81f106aa080a7aac1031eb23d5c3b88f549eb31dd43b98f588f8b1f144585223a44642ec85887732095489632986552051488e91190b50ee24122911c7750ede4142910c1190279487e05480f0a43b176c2d8521b8152035a90cc7830f791d7e38887308eb71d6c308875ea42f2dcc0e08bf6a42b0b2c8dfc38f237e238a909d21317c207245b052138382073c631420f8ce6083a908c5c1234117e62ce85a1099d17de2fc859d0bed483e2e191a0a41b23f4423c38f10aa211a905c32b11ee20de46d8836a4131d1c903c74117594816335879d0eb1480e900920303a607245aa5203a4022d7c0e38bb6a40307040e781cd187547fe3ac8757068215228fec3d70dc547ee0f2823d00511f063ce87c0a3f3109c8e9808aa3ab016c8ea51f7863e080a8fac7d90f8b1f148f9c85f084d47c600d8620a3df1984213c3fb084d43462008418a0df0a4c3d186e2a0b741bc3b8876f20b541be837877521a147b61fd8065085147ae16683a2a0ab1d9c3b29054a3d3078c3378620a3cf07740b983270106479610191e3a2221f628f0c44523a1477e3ec87c510be109a8eec7230e422bea8edc08723b3202c8ebc8e10fb547468e191d1010d21f68d9887ca3ab0fec213808723a7217c8e8c8df0fb123c647888f31105473e22e84431bd5473628691cb91d2221e46d8886a3931b8407884d0a38f100423a8045083d471631087850e2e16c28e1c3fb03ba204c42f82030e8e10a28e0c04f083d46fe479883ca37b0f0c1f451bb91d223663bd87d18fa223628dcc3ab0f1546de2dc8788a36b0fe420851b391be217a8d8cd7f188e070c5e241ef83b607ba8d7c069014546b632086f90d6243cc35951ab95562a840a58a98a3530ebc3c551a783862b1a389c7850e2546961fc8629089e10428d1c6410e5546862eb85f08e271c4c2d8519f85ca18ac01c81f0a33b08ec05780f0a32f1e0c2ee87550f55163e1d886a90f1d12be2ec9196895312a42c784aea33716d42b485e8a33316fc35190fca32f1e0c3da919587b21eb23ffd1630ffd1f26027841a8f8f002c3e487c6a32743d445047f991b61fe28c8c3df0f5d463e31e8418a31b18ac0f7518b8a6a10d214bc0af052e03c28c4c6710e220ce43ae518785aa0e8a8c2c2cd0689460e027813c85d30ba480b5181823205923d7c7830f5d20ee460883aa2ff10040f080510051216e44f885a9023238440547cd8e221d72145c7cd10210a1e1458287074545f62e0917b891a12ea8bcc783041e19bc33987aea2ef078c1075175823e057a8b9c11902bd43c62e190f0a2e3185c396516f8f06177c37087aca2db078c33a820e8fe723043f9516b8e221caa418c5c109751f563ea8830a2d3238442c488d91e62232410c8e71041459e87c88a2a2cb223447988e2912722a444951638fa222428b0c5c522bf0edc0db515d90b6227c40750f38b8a43ca8adc85911c222ca8acc723075e1e328abc6970d65455646586f2a2a7199434751518c0a1d628a7c66b0eb11f3e47286a50f9e231c37b48cb91e223cc46247d38fa6232a8a6d0f511c5452e1cf829ca293034c0db514783ca079c1d1514581b20a728a1c35f1a591f5e3eb8833065545061e09118a27f44a41f4513d909a20b6473882ca277101420385b0a27324944908028a26f0b2c17851358ab213dc288513389ee149a898d0fb0ded44be3528256a25b0b3411d83b9074544ae1af872307d21e2c894d0f91099449e28085b0a24b0d8c1af8b90a2472d5c60a91218776447e09b81b4a23b2cac0e38c46a23706dc0d983bb02794466165832aa22f0dc40d251158c8e107a889c8092223237c409510f90960fa2886c8fd22170fa4429c7d510a522ae3e288ab0c0544168828798a2130244883c1550349441647c8829919a20a2881c3df07ae1eea880c283118a20964798824a1ff046401450fd8de61e3c87dc8c721f3239c47247fb91e61fea87bc8fb100322a440050f591e623c2879c0d521e30ef40db50ef8142069a876c493099d) (ReplayFast.packedGroup 6 0x1640c5929f011118be31e92b28a9f02240178fa8800b086c80280590452401c919862f201e062c04480050a9e0a447df454f8316016418e851d029e1fdc460854e8c5f086c8028059246608a48039289030a02222ffc4030cca11b48c5421f8cb2109a003d011000e17fc2fd862f23a2406410f900500b24a942fec7e1113e206c334421fa3a2406431185fd0c5e197410f900ea3a317f495486230c5e199c3478469201618cc957433f86760cfc1d1465d8cce11b4955462f8bf640343178665252e49c2317d00d0cba18bc938465da01a17f4317900f0cba402c200805b0c464744045808702f200ac92c8fbf096e49cc20e51d18bf647d232ec05b006618cc0439287202d18be2fd92968bfb188c2ff85fb202618b43179017201610042fe866708d210d432e900f22d640648e88059043e40128e8d2a50fc2227c40d821f200a19a6101831f254d087e10f876d200d197628c84690802495429b8535083e463c7d48fbf2032012c2468057251605bc08a84bf0fb2170446f872f0b121fd41bb814f0642401a2fec5fb201a016c2fe86690cca401480c9271251247422fec05b202618bc805862d202e188c2fe85fb2576403c94d87e3109221a432e9019250f1c44943529b830e022a943c5fd0bf61f8c3f08849113e21a440d8429250e146428e929b20094aee02d8401251211cc92a8087083e463c3f1804b109221a421485190b0217040d952b991c222b430152b7815606b41d152b59f524ac61828730a55b1c2480d51f7860a10960bd8fa8801321848f74007a022001c2128009254d1d7e0ee8059011b197c8fb4009a55a403c004876d2031022e045800101190026956900f0cce18e4004900500b24a943ed88e110b24ac4803875f201611a4382868ea56711a4347400980124ab480792b18c721dcc957d16b202d4ab6333846d0c724aaa8c0c19123014aae954868ea4ab100492a486590ca1ac2954c70320354a6e3ae83411f7d001e8089013084a4a6c8028007254f08a4803475f87f21d7a952c403010e4a8e0158033201611a431e841e8ebf00cc20985070a121d7c80b83051f51001e003900f00b2062c045929f8fb6238442c87e1113e206c02c876d0ee6406c80c90170e2218ec9508319063a4a7c2a28fbea543077433382030cb6405437e879d0d1e10b43ab529b80124a6c809529f8cce100c21a875d08d21c44805929d202d475e8eb8858a53b00cc283475f8066141c80b863b0ebd4a6e003900f0eda1dcc80c901725331c44949c63b0e55001e333840308da10d429b85351f7e406402b928b0fb61f8c3f087d911c2212444f88df115a230c40d87f5000e4014363c1dd0cbe0c9c10140078cce100c23684350a6a406429b8fbf000e0c8400440078cce100c23684350a6a406429b8fbf0a32001c004c21f200d001e02b81770ece053c80b901b0012001c31d868f0dca1bf480a86930cae1b1c39c8602884b404480684252526404294bd28923a949560279254a52b07743308202a527016c94480870fc62124434821b23de4012948c21b20094a3e80a928d8f3a406a945c087251300ac019900b080218f492ac473083d47960ee8177063a47940454425a01a403c212900724aa087c8025255a01e4954806442580b60fec0c5876d0ee6022c80d9019202e1f8c3f086650e22212444f886910364a1c8029289068210947df528987f61d749028519202a1964214528787f60774330820308520c6428c875ca4ab016c0c39254a4e34034807805b2032197442f88df0fb249c293dc86724fe080292ac08b24671f8c912c84910d247ba212c51d084919761fd865d0a3610a2035d23300d64894779806d201a111c943522581f2112c7b58073201901ae919805324f63bcc036806900d6019c8068fbf200a48947b59255250f403c93290170ee24a0a93dd01300a603e47b5807100e601bc8029225201a3efc8f988df11621a1437286e7202a406c2d2927aa4ab07741fd851d0852219c44f881b116e0804342827b0dca4952942c00d003a445292ad01524f6406a919d01300a6402c9198ef30066115c07c8f6b00e201cc0379005244a40347df927d02e64952134c65502f2022480d87e30fc2212444f88b910361a1437286e724f6405212fc26904be0e8a922c7cd202d48ce029806d00d201ac03392251f7e40147b59233000a06ec9229283844e401a2d2c5a510394a06182813ca48b07740ba831d029a49141015233a01601b4806806b200a01a47df92252026014c919527f913e206a919c43d246649f60ee843d07f21a1437286e7202a406c93d8815103a238442488ad10b221a4208842924ae1a8428c90190c0619ac3ce870d0ead49ee0ee820324ba080418c901904e219ac3ce920524f3185c371527784d6035c24b84b7201600cc20851f9801a005c31290130c5209ac80584b701ad14ce03a900500ee403433080691de611240378f6b00a6061c07c91f88a5f14cc29785b0a4eb46cc45852738066402c239900f086e0a44938c18701150a46079802f1f520464019900b080249640158e3701f23dac054802903ce07940d683a30522487a937c1dd0caa180a936c6b310cb185c395450787f218cc28384128b4b212443484268a9f0fec43284248a9b15342d2854ea4d71c443238620a4d3142420952678b1210b42c252658c8e)) (q (ReplayFast.packedGroup 6 0x1aa2a7cef3000a153c02c805700aa40147df8f6b051a083c938454f852200143f0889f1036153c9388671000a4914962831906824054802865123470774101454f8522153c7df47f183ba1954939454f8fc2227c40d87e3109222e420180050ee21dac80b90190ce21c4492292c5063240549248651200a01e421a8467201618a434286e72346404a148cef3201a016c95780050ca60fec3f885190852217c46f87d90a9e219c44f881b10c2238442c91c30a720a4480c8763202e406c1fa8217200a0774101831923ee0dea8e1d2771f7d153e0b5819b0a9d1fc680692af24ee3efc0cb87f120323bcc02d80050ca619e43b19017042e40148e188df0fb2215c148817b1f520c1408c8587230611fa93bc7f1203240349578ef300b6462c8f9c21720091fc680691f30fe24aba212d1810849087e0ee821f04f649ea8f9d00d1f7e3bcc0b992b1255e3bcc02d80050ca60fec045808901e600ac019802f24b2402c7d49247202e189c80d83f501f23dac8f980a911be215c45892770d0a404c37286e70f761e7480a42919de6016c1fd82910116022400692c124b14b160028771202e406c38892bf8f3a1d5a957c0050cf208bc8038ef300b64afc03a92af10921f8c0c28290a58703d4043429180b60a42107c07503c60d0410752bf800a401c779805b1f7e05dc95880890066402c95f9270a58303cc7798005002e47e493b806aa48b00143b89244a57f00143b89017257b1c4495dc6470e554ace320916aa5633bcc02d87e310924abe4348005255b194c21352a9a55200120c1c02f03060222955c0ed00510a4604582910111147628e8428a5531dd480351278b8210d400c848d0bae449a948c771202d4a3e29188918b36224446d8898a513119c80552718ed6406292ac7632031491e38891d18c8e4ac2808cfa9005e3d5e0bd808891871f8c7ab86848833001471b87632036405c2f686470b62123420c483d8dc24642382c19b0b0d001646180048d9301dc8e844cb899616c2316c40300ee151421a42e980c2491a002d011045620f48028ef300b20ba4808925500ee01cc7df8f6b0d9218f48058033000a406432f80f923cd001600290110c7a402c22a900f0c72404c30490071f7e20f4802831d1ed6016417486670a6a1d5c3c9928f03ba196c13d8693040618b436546c9a00e3bcc174925500ee3efc41e9005063a01cc7b5805903ba40443338005086e1a3c37286ff0e0a4054809865b04f61a4c3648202a4ab401c779901105d2001492a90170ece40642ff900f08aa402c956862ea4ab0ba400284372022199c31d92ad0d1d0ba694882e9000a403421f900b202210dc31e801d001a107a26bc48d0b61134e26985a709ad0ba617488c38452404245fc8d3117d1fc60cb927085d34034002901105d2403c22487f085d3404417487f184563bca174d00d107a40140329007000a10dc808843f2512402c31e85411f520ba40c08f6b0fe21a3c3329019011a204c46f87d901f2020a3f8c66100ca077437286ff0e0a4054809827b0d260804364c6c90c5b207442488c28a8318f492a42e9a01a20f48029011000a10fc805863d200e4a2403284371f52060417486652032023440988df0fb2020c2a084010096107a174d00d107a40141748fbf2022001421f900b0c7a401c9448065086e1a3c16182ab0dfe1c1480a90130d2618b4041921f0a8118b6330806503ba0fec3ed87e111c2227c456881b011a4a5480c83190a721d7438687110c0618b480b42e9a022001421f900b0c7a401c944866100ca4a9c0bb881511c21fc492a8fa9248e0454290901925320ba409652a18f624a1e2ec85f4a4af177c89d483d843640420eac8f3107a0e3a002d011000a0754114807700da01e4779805300e63dac80290071f7e05dc18e92570cbe196c80c90150dfe4a1c807862f201600cc04487db0fc2238444f88591036141c80b901b0c761c44950462f8cce18ba943c66708da14d43478609251a1d5a92bc0f923c948ce8e3900a83ab40440ea80048f831c443ab4533a02a4a343ad41d5845208ac803900d00a63bcc0ea900f043640143e08fbf0a66403a3e0c51d250d0756803805303aa01d48029289030a48ca0ead289200e014c7df87c103aa40123e0c177255107568038fbf02ee4a241fd805300e23dac07c81bb010a1f8c3ee884911a621a44029257043e406480a81d503ae0f8c2f0901b0dfe1f02943c3fb250d4aa604491e3254d4a1e3309287254f0c7494a52a583324a8e02080a2a44b01949129294a53f05d45d0529780ca0234912d2251039001600292919de608ac808528b8802107a943c669085149fe2d585a70a8d1fd61db81b08013216447080650011001e46f87f4800b40440028006a4e70c74101465d8802012c32e52718a720ce40b142ff85fe0bdc1d15233a4660222199c48d09a902360ee808c86630cc4199825e8bfb14643ad4005800a0164948454181fe3d0a002c005201a49c42a090190436401432f81dd24e63efc8e8900f030e17f404452738cbe077419382031026237c3ec925ea3a3199c20191d0a4e3100c95151d188da49328c5c3fb064e495c94a8669a4fe219a32ec4b70839150610d9005000a40342a0865d254d150620186651c6e00ac0199259201618f42348435083a14ec2a084b5096216c232ec5ff201e) (q (ReplayFast.packedGroup 6 0x21d2387c8f30e1d1a564798694908323cc420483391e620ca403c8c1100d2166469887e900b234c40247e591c21f92245c8df09151c3e467870e908b2344387469591761a52301c8af0c05166e44c859a9087226c2cd4841912a166a41fc89d0b3520f644b859a891721c4245438f908a0e3a40ec841071d1fbe421838e8f9720fc1c741178fde045a005c7cb0015204e320926c8fef185c35947e180ca4a523e6c1e1245d1f263c1923c8f5b01948f747ab88021f223d4c78323291cf6200918e852f01c414b471d8f0a1c72122c1e5048919f63c187a88c5b1e0c3d545018f061eb20fdc1e103f5106e200841a884310042104435880610d216bc1e705ad107e2038500883b100420e439b8bbe20f210ec6710c59080e1ee9196829f01e48b6406b873e0e6c1a24005800a40341018065083e4012002c06b043a19f4002900f032a053a33ec06b08de403c002c21d000a1dd43b4876f200e406480b85452311087610e900700d63efc002873d00c619f480647c58b42135239ec20300d6087480380050cfb19f439e900e8cfb087495445a58aa6049c0d1421d80d6087433e8005200e16947df9005200e0014030820300d61cf6938834b88de100c29a834a8d831674350c5a109a1104e1ed912c84070014101900f0eea19f480342038826403403580051c6e06641018437087a402c20092650f92405c2c385890b821d8c2ea90190a5a135a101c41300d6403420f900504064a0a28ec8491039080e35080050ca60fec3b8876b202e406480d87112566404c1018fbf0fe220744248869117210a434285190dce1a0480a42038d4201ac0cc80050ca601a408c853904061a0446f901511621472101c1dd07f6204c42f820308520c6428c81648d77046401480cf0b8a124425f46a180d60014311862924651a4624684be882719f420946818cd64afa33ec22700d5197634b90ec8a9f194c3e244138826153a2d2c775201d104e8038005201a01ac209843d201649949484413a00e0014806865308263efc20f900503ba1dac80c85a504060c640028771202e1c4429c92450a671814395441f843201aa209cfa9200e403403584130432401220cd2750d09104e002865300d6462c3f887712032207480b884924ca22e48058629007649f49599012852316ac2a84269891a133a107c5c50d7501ae7798005041e10dc22b844b08be402c806900f080201ac029805900ae40147df8675249901ae7798005041e115c805840108be403c225900d086e38dc134806b0336013c3e4841f0c1218143239017052214d492a4291a24e160a035c2691de60014107845f201e112c806843700d6065c0a7c5370b0d01ae7798fa9005e09a4002820f08be403c225900d1f7e04540b7806b0a3214d480c8291029e1fdc4608819249247ca035cef3041e001422b900b0802117c807844b201a10dc340867d00d640643b190170c8e4a142c0841f086a175c00886110a021062035c401000a19c421a807300f23dac80284131026237c3ec808300d603d4321865d1e85104e0ee820304020c6413d853284d3083c21b8ef3000a115c805844b201a117c8078269200d0ce6451833791ce2212134c401000a1dc43b5901720324a1429a86710869083e77986a1200a0164350900506721a4419b820f201e3bcc00287690ede406480b85450e223efc2098fa924b6491c8058629006609a480986410e591a8610b86908827001401781830fb6238442c8413257a402a28ec6e70d09104e1fc862924d10ce634883370a32083c8078ef3000a40341fd865300b610a4430885f11c2237c42c87d90ede405c0c18fa9000a1da480c9247201618a401980890ae2104a19bc691041e403c77980050ed21dbc80c901720361c4419b90050caa016428e8fbf06721f349028671202a403410f83fb1ed601bc8c08fa923be060a28ec0050ed240643b79017066e401402c81790a3a060c0448fa90066491c805451d800a0cdc80286550fc61f84424889f10d2206c92483190f9a19c480683fb0a390cde33983370f991a46107854fa552403a208c11d0b610a4619391f2841f0014779820f0a320a4429a90190a6e3efc3b59007042e401492e83271026206446f88c10fb21fdc0b99260841f3bcc107841100b247ca212c1dd04f60802208c411041e3bcc002842520321d8c80b9011060a1cba212c41105221b047df8077041e3bcc3388339084a470a208c2910d823efc03b820f032e3bcc00287db0fc61f842a788e11092227c80288ad10b222e440d81dd0caa080c18c918102ca3ea4008802f23f2406420180050e7a1d8c80b84112016119c88a4411800a0fe431484110c061a1424b86910dca1a8480986410d6147e603b91811f520014338862d0f9a119c80b900b0c4e47de285870d87f2104a360c70d20323bcc10786c1000a1d8c80b81730112470c01786110c0a4ad2386cef30d820a44338817323851b061488403000a1f6c3f187e111c2212444f88ad1172206c2a7900503ba195492e82012492406418c86710f9a1d6c3ae90170e1a189c342928d202a09ec3608f6b24de01cc1fc92890869153e10b820f800a401c9388ef30a9e016402b8055200a3efc7b5828d041d153e14886710a9e3bcc0c291c38522100c7798005011602240798033005e49648058fa908ce1f2421a84b723f2) (ReplayFast.packedGroup 6 0xb493990e10202021c3ed9169200e49f484750078c6e401a93ec4692156196632c927b805a04048ea5277859a0d1a93ac6c9034d49ce01b8f3700b249c610d9034a4df061c86648ad806e3cdc85f88ad086e1144847804b201522b6870821b206a196c01b8f3700b2089480f80310452419c85f92691f32042c05488ad24da02243ec911124723fe403780f0a4db00dc0c28f36915b00dc79b8271030a22b2935c105010d49a632d805901f609ec04391e30401496e36490cca3ef47dc8725259806e3cdc22290bea35f06548d744198832109a92ad1b522b61a12926c1f105b21cba91ec03b05ca07c291cc061063a468a919c8870b3546962ce854aa02b054c092485d807a18dc80882e50517217414581f0a02314243864f438cc64052174d20d0f2900de01b92388173011420d40a58e0243a201cc3f521d100de01b9011219900de05c80371f3201740ee82e91f7200e423a846f08f2423c85590bf21b20fe401d86290f5a21848b48811234a38dc38684971eba00fc0878f4301ae02943e381290446406e0f8901e9e87091c132851d83b6407a01cd23305d23ee401c810f017205f4111809b203e0b940d883bb172100e61139067017200dc7cc805d05d23ee4115822321b2407c32a919f0c5600e4404880f1022444442d88b324aa1fc48d18685211e3fe41ad91b5032a2a9427290be817342fc28e90cd08b202e235dc5db06651476115822721b2419c2279255211d0ba601b8f9900824044866851d2156100c036846f254a043c1158219044e088c85f8f5d21b240d4833901f00ba18ac01a82e9089e423c93190e5238e106c173860d0d7607c480d8ff885d31474855806d20224334237822720ce086481a822b21b24a9485f82c3055200dc7cc8f4321c23dac29b8ff902ea0ba228ec51d2471202e2a0908e8a3b198401b8f990a3a42fc0878f5d00be08ac113822321b2419c80f84430c5600d4405522f90220d540f8451da02243340cc8219206a1474952822700d208ac83383491ff243649178443217d48be18e929e8a3b40448668475211e11e486c80371f32017c3298437084e2184434851d102218a4113822320ce1f8480f8355007a07c28c4c21b21b1444e2ed8546a02308ac113922921b10ba609f8219044e026c04f90350692419c18e8ba0806f08ac86c9011211e00dc22790be80870ba47fc4037a022423c11590d9006e010c85f501ba2261fc2808c22720ce08ac86c9255247900de01b80b98456436201bd24d07f2406c3148f5d006e48bc8668199033a06547dc90671ff2045410c90350692077403087f1102a45a43e391b501724624808524d821a019c051822b0432436481a901b1eba48f48c4c46f217e462485552458eea433280dc10d007e42fc80d8219044e088c81a901f0caa4934847844f24894936833924d08b2433492ad2650ee24392926c62b0caa419c0338685116622c44089181233e42ac7dc846b24c64a9482d524b826e0eec923c5c50369491601e862b0d0a22cc8b48811236a07bc24b824724a148e610c9034a037042401f80670dd6438410c9035099a42ac22192390146089c9179067219a406c0ca8ff8a47348e48478475247b48bc86652398dd6438410c9035099a42ac22190bf0c521bac87082270446419c80f84cd007a42ac912918106aa20240f840438086010401f901f1f723d7471b885d0516467c919c22720cd48be11392298eea419a8ffc43708ce423c85f86eb1f510cd619a91ff029d130e3ed87d9102244440f881ef0402468c1d682df04660f243e588350655060e02c8182897b12f42d084c2a3ff08140b15005a00a38da0a6c11502e205328fcc119230547ce166830c8487090c31051ef8d36479e0558244a3c3126442051df8b8a41528e1c49d234947063d6887d09dd46b61ee83a2a32f12d4210519580c21fc28c7c7170d0146362ba855f1555462e21386eb083146260048e36a30346cc3d651798c4a1bb43424e37806e38da8b6c7110d014526319870c8cd3468c3348428a2830744622512f87220d32896c2cd061d449e30291c6a22b06ec5a9506f83962c5482ac3b70369406e18e9224a0332c1c0a58b26a02f0b3c09250158dfa1a3a3e0c6650f81404e2e281b2a0230c7404d8b06a01f190c3484ef3808a01b4779500d80da2332805c63d2515401e24f91b4a00b456c7d44fbf8caa08027d4c6290d093dae33684349e871bac13d8ce69de710d4302928a9c6f127c8d248f3818200a2473c5c311c30eec0db48df8b8606ca46dc5c10be9234e13d80e3249e0802468c5d70e69233e33a8434919b199c21a40dd81ba1f1a350d1a10bae1a82460c65f23c122ee20091c0917319cc8ff48af80ae479a456c059249522a60f09228843f196410f48a7876248e244fc697235922760f1917891370ec4897489983364a0244bc40124d52256032918a910b0194953487f8ec6415243dc70120dd076e0ed918c90f317148a441ed83b607b20f8c1db03e121561a89140837f06a40df41ff83ba07fa214c3fb085108060ee820088570fec215483990aa20e241fc8a9107d21d645488a6909322a443d47e390921f8a005c89f0015219e44f886690e3233443c486f919a21ba3f6c8cd0fd9211646d8844822f236c08b486d91b621b2417c8db105d20f6473883c8f97239c3e5485f91ce)))) (q (q (ReplayFast.packedGroup 6 0x6042789035005e3e6402a800101f6020c92988b709861b9437f90d90caa117434244c38986436401b8f371f7200bc278903505d6419c7cc8055030203ec04187d922221f6c408853104e208040ff831d1ff21a54330845b24b642aa34ac2eb20ce13c481a80371e6e3ee40178f9900aa060407d80830fb244443ed881109864364298827103fe0c747fc91b322d21eb485586c9219a40448478469162a08941a8901a8a630b1c112824703de407a261c0371e6e3ee401784f1206a0bac8338f9900aa060407d80830fb244443ed88110caa467c7df91a3203e09c4163835506b207cc57a42eb806e3cdc7dc802f04524364278903505d6433422f81830fb620447cc80550fb2444432a91a306320d3c75b80390442407c31581f109860b6409f81a106f514761638221048e1472191d27b1f310bae01b8f371f3203e41754009801246d2175c5530452436427890350caa00dc79b834f005e07747cc805500021af429880870fb61f648b4881122223efc8d1827304ee45fc85590bf1ed60c8c34a908f08ce0bac387c62b24b10bae1a782eb0e1e0bb492c470f806e3cdc01781f10a86407a175c553006e3cdc0178eb721ca1dec32388d525160754028901f05d607c234ac3f90c521c348da850b0a0a12643bd88d50d2a1c3c4554f6b9f3208a486c80371e6e00bc02a84f1206a14c4043834f0caa45fc85580011d6e3fe403b85371ed6119c847862909864962089c113010d49f63d690aaa4f700dc07c8f36a4e74044847526fa3b207c238ac71505ad49a631b908f249f1a3c01b8f3700aa11a421b924ea4bf47dc91e901ea3ef188c325864923ee423a922c88f0a4547fe025841aa31749148c4c467251545fe01791d4a1c3192c02884209eaf09141d148c38d360912278d1891f3200dc79b84f1022600dc79b80550422407c018918a8a5700cc04444f189e2084480f44f1806e3cdc31580310fb620440f882d9042e419c29e872f21c9010e08e841e8003438402190d90a5613c480f80010c5619447ab400191863fe429580011eba438402190d90ca200dc79b88b724a6465c7cc806f24d200dc79b80011eba14ac45b925322fd465e0168055258513c6870804321b213c48cb90cd24be494c45b852b00023d74870804321b2194401b8f371f521a148478623217e014493d91ff2155465e021919721b1497e4618ff90a5600047ae90e10086436432880371e6e497c029926980b203fc02d9035011642ac85f86eb200a423c937853708ce233a92fc52b006e3cdc0008f5d22ff00b407f8086918714ac01b8f3700023d74016805724be45fc80f80371e6e015c29580011eba438402190d90ca21f6c9299169116e42fc93d88c31c6e42ac311908f00a249a48338775219a47fe8ff928aa4d345fc92cc221203d465e3ba9196a49f109c855517f806e3cdc02b852b00023d74870804321b218ac85f88c3805a194408086eb1186021a2a1c64b00a24a2a298c03702263cda295c0371e6e010c08990d8866b14c429585b08003010c86c80371e6e0004089c45d217d000601b8f37000201547cc80a900b240d4029810b051a03c2000c33500864364089901f0c5600048708651006e3cdc8bf8088866b010c86c8113203e18ac8708651066a150c8bfd253116e3d5e34284f18dd642fa19ac16b09e242ac01b8f3700ae01647fc9035030e061486690670a6e0cd22a1c001006e3cdc7ab80868227000401b8f370a863ee40898f9900aa45fc0448181232f0884833517f822645fc7cc41138216012427890ab0806078403980a90052044c2a18fb9000200dc79b8eb9098e099490d85c50972132c3e6812105b23fe402b816f011204b43f9c7f30fbd150e02484f12156100c0f091971f3201cc0548029023a13c42a190aa9eaf3d5c85f5197806e3cdc02a800122fe462e07c8086a2ff00dc79b80550086436487087d92222084481a80e384f63efa000c4f12156010c86c90e1006e3cdc75c80010056000c0188033005e407c8478fb9217e3d5c8bf8f99042240d413d80e3249e3efa8bfc64b015201cc8bf811d232e132a7abc037020a3cda278d0e10086436432880371e6e016c7ab80f3084e4754431802b006200cc42c901f211e192c85f86eb09e13d5e01b8f3700b6438402190d90ca2462c015804b0092011c847901f1f7218a47ab8418a3cb05bc0444f57806e3cdc02d91e524a63d5a8f2c04321b243a437286291036203c91e81db20ce091c1fa82c7042e09c47df9034a31742fc01b8f3700b6438402190d90ca21bac45d8105084e188c3148863211e2164278c4f1092e1082469c22124da419a45dc651231522b60279262901711a49454635806e3cdc22d8451101643322a1ceb9035e132e26384ca8a7b0b9c940424d8c761a3a021d0e1006e3cdc93988ad1eba08a410d9067206a196c12680431f32029c07a88d2808710dc01b8f3724b242ac03988cd0a3242fc228845b211e43342a086c900863ee2126c24d217d09e631b91b4849b438410d90350cb608a48338225203e00dc79b88ad1eba00b49398eb71d72040493e926924f6021c8f28f9921561f6c3ec8ff900e645a44089111119a401c10091a30a8614f4263908f04ea09e418d85b10c7a16cc45d8fb905ca07b40f8824d0c6a211c4778790a50318d40f8527d886e00dc79b88ad1eba) (ReplayFast.packedGroup 6 0x444440884f1206a000475c87e103fe1dd4855827121b2100c03b86ff0a62044408ac047035a451c47940f5a0ce029401b8f371f320154001908f00660c8c04387d9222213c481a8ff9110a0c743f890ab21b203d483384f1206a3fe418e80371e6e05dc88a8f9881bb419c01b8f371f3213c481a80dd030a04540af8ff9063a44520afc0dd0226045601b8f3701ba02947cc80550006423c0198323010e1f64888800709e240d4000831906920f6c1ee91a30fc2046432786552156436403b86ff02c21b8c21686070d1d037683380a5006e3cdc7cc80550006423c0198323010e1f6488884f1206a03747fc8349110a0c743f890ab21b203d60dd81a508da309206ec0e120ce029401b8f371f320154001908f00660c8c04387d922221f6c8b4800709e240d40008193219a141c87280f521d20a4c38080dd0f460c648d187750c9e4364371863b22e1037600090e905260372089c0070232029401b8f371f320154001908f00660c8c04387d9236613c481a815f02c601dc28c90ab0cc210a207ac14d014a00dc79b8f9900aa000c84780330646021c3ed881101ea001a070c0371e6e419c0c283e3014a3e6402a8003211e00cc19180870fba201415f80e10bc2076207ac2d90225038601b8f3720ce06140528f9900aa000c84780330646021c3ec91b3000e13c481a80e1023203d455287ad215610bc216816081eb001c19180e1006e3cdc83380a51f320154001908f0066021c3ed9169032643340a6870d022a03d20a6c003211e18dc314901f044a436208bc81d022e1f1a08ac0371e6e000c8478033014a3e6402a8323010e1f6c8b4850721ca2044003856b06aa2bfc089c1f10616407a07ac56b0ab22c3c0ac8b4081c3419c27890351f323fe41a4831d03762ae205ec177063a0d92052c0371e6e000c8478451217d000e00384f1206a00dc79b8f9900aa3adc05280bd219a150486c8003203e00c4070927b0225038631580310caa01543ed87d9102244440ed81f11f7e468c16583ad04e609dc05fc1d5103e095a001c4f1206a001c02780bd219a150486c8655006e3cdc7cc80550c9643848c4928b092e42ac21b90bf0f5a03ec431886923aa47043f387e3000603840e2808a817b001c7cc80371e6e02fc86c90bf01f618d405e40bf806e3cdc7cc845f01f202f605e803725363cda05ec0bf21b202f43879228817f1f648d98007009e13c481a863d217e18d43d6880b215502f692988b70fb244440528f5d000e013c2789035006e3cdc7cc80550002195422f8fbf0d0a09c43ba876f0dca419c87290e90c8e474421086110c2e12d425886e30f421c4a052c0a521b2001c02780bd006e3cdc7cc80f5014e00b402a841b092e02fc3ed8112817f00dc79b802d0fca02fa05ec4f1206a00dc79b8f99086e465c3ec91b3017a4334233927c817b029486c84370eea419c2789035006e3cdc7cc8055014a436432a91970fb24444100827124a622dc3ed8811005a02d438786850dca43a41fa81110a3902967cc80371e6e03d4016800709e240d42a090cd014a42ac330844923a90296003863d009e202a003c4f1206a00dc79b8f9900aa00047dc802f05d6419c0c080a501e6020c3ed800722d23fe405e85fb0cc2195485590d90d92433408a908f0dfe18ba08ac02f08aa404205ecf99006e3cdc02a84f1206a3ee401782eb20ce060405280f30106001c7fc87d9236602f486c8115211e42fc22887ad21561b2411290cd10ba407a08acfb9006e3cdc0178f9905d6419c0528055030203cc04180bd21b2000437f863d0002198c3ec91b3249d02f6278903505d6419c01b8f371f3201547dc802f0302029407980830fb246cc3ed8811233e407c05e908f00a2192c85f845d0f5a462c85540bda17e0bac83380371e6e3ee401784f1206a3e6402a8181014a03cc04184570c5243a43ed91690e1a142c87287d92222468c408919f203e47dc18c820104e2000475c8e37017a3d7402491ef1ed607ec17d8309074603763d183e0814b3ee401b8f3705d6419c0c084f1005e3e6402a81ed098642fc07d80830fb645a406e80a521b208bc8bf908f1c6e3dac7ae40a5806e3cdc0178055030203ec04180a50fb246cc3ed88110002198c112901f05ca07c4311926881bb3e6401b8f3700aa13c481a8fb9005e0bac8338181217e03ec04180071ff21f6c8b485fb0cc2195485590d90d92433422d925924e5001e3ec800722221f6c0ee9239063a045430081ff01ba053292cd17f21b200dc79b8fb9005e13c481a82eb20ce3e6402a8181217e03ec04187d923661eb48558469154a49d483390351ff20d2418e8b06a2ff00dc79b8fb9005e13c481a82eb20ce3e6402a8181217e03ec04187d923661f6c408845d233e1eb480f90ab0c9601448c54f6b8fb620448b480371e6e00bc7b586230c7e497c22b90d89ed701243ed80011d7207ec1d982a7044a47bc86c82fb21d21a561f783a285f720448b480371e6e00bc22b862924be1c340fd850b05f64392261c2b303db3ee401b8f3705d6419c0c084f1206a00bc7cc8055098617ec85f80fb01061f6c3ec88112222080413880a5058e091c05e81ed203d02960528000817b00dc79b8fb9005e0bac8338f9900aa060407d80830fb61f9412382651eba029c05e41ed85ca07b2261d0bf1f7200dc79b82eb20ce)) (q (ReplayFast.packedGroup 6 0x1ca42dd85590a22221c474885ca4b313dc92c4fbf82ae3efa92cc5590e8214444788796a49f026c0cf52298b8217c28fbc6c50f31474e07280b2a31317dc2f885d90f754426420888721d3126428650ab8e6e42aa445c4bf09761f56321928a8efb20fc47642f5838e3cdc1de90f3231220742e186ff1242249459181b523a643a40938b25074e16ec39382f5160e0b2c1a891f705e204fc0ab882b164e20cc3a3885485eb071c79b9189103a1bfc8e983bd0b8606d4592872721e62c8c2dd8921124a43a41d3812702aa44242a9857b03322c9c27b835f0a22222c19b87d511ae0bd40f48209069208bc39b86790ef9442688486fea3ef3efc1d385530af62c9c27b872706be144417887d5111546260e381cb056a2ca286cc3ab227e1e3280fc20906853cde387834f203e43640e581c723123cdc5e183bd036e06c46d585b3024e04dc69491f585961ca48085189a1b2462440e86fea31343640e3901f23120b2c8e951d58ba60c2217dc5bd0ef60bec3c651d3877a20742e181b5026e2bda8c4c377231147462e1911ea3831a8c8c5c3e922521e3a8c4c81d21b2071c1a78af7164a1c9c57b83bd21e6170c0da8b23164a049c2dd9010a2ff0b8c25250d9856643643878baf1af21c9c1bb8d14a2ab0ee46be8137039206c40668b14a293170c87451158f6217da87fc5530af635ec6bc85d102961d1c89950e9a1e206d402380c5025e00a2872c19b0be54366159870f175e407c1a783bd21e635dc6bc85bb21b235f40e48b15019a06c409381371a2a0b2c808c3af20214366159870f175e0ef42e181b5219b066c8d050358b8606d280fc2b30e1e40d480f8baea06b40d437f81c706e22c1a40ec3bd103942fe1d586a3225540d61de9034a15705642a5503585661c3c40e9034a11f214c46e50678e821e5a81ad035175e072c5e15035a06a0dc46af50358396407e1b88d4ca037287c0e58a4ea0230bc4417900d91d21e327fcc1571f8b0de47dfc09103493ee689887889f3304dc18847e789ca1f9a7b5c1f3061d3d76393877a9e6f03345944ef7824e06d2773c57b23413b9636287e49d7315ec21981570a993ade20f80369c6f13948cc48d38e421c8c69248938b861c4a434c8ed10ea17a23f8c3090e4223d487c91b68e1f05ac0e181c50fe20ae4387486386b61d0c18487210ae2141a42ec5bd22b120762e181fe8e1f1c3c2e18d7c901701dc8b947f1838607041598b148fcf1a8c3f2d1550f311f1e42f84aa8e271edc91f470f877a07fc37f8baf1866070458a46ff8dfe071c0e18aa48dff2d5c0e68abc8cd3311c3518c408c6b48d4129460787a20f4c601460191ea17ee87c91588a6316f4390878c8a3b45343c645078ef613c63e888f68987453418444b5910e1432238c4f70a4511a609383e18b8641521b2c74b0f2d0c8e0a2832a86130f343a1879685f71f4447442eb912623ea171c84911d90a4e47487d10f0109de39090ca840323ac43884aa83ff03340db41ed87a606fc3cb813f0e6e0d1a0eec5c322bd076e2e181b683230f541b783f680c706440ed806500c63b920edc1911dee0184773419180ae016402d8fc482bf016422486610112474c21440f588e24032053c63b0c7a4232052c181247a47640454037835e16c2015c8290505000e03790fe800303d405380371e6e000401580310066407c847863f251500060af80010006133485580371e6e42fc22280a524d5057e0008003099a42ac01b8f37217e11140c880a681eb029c21b80f508d242ac0af81918fb246cc3d6927082bf42fc21b80a5006e3cdc93580a7006e3cdc0188225203d05363308200822f2104441851481eb10dc01b8f37211e00cc053822920ce000c10d9035014a000401b8f37099a42ac3d688690fc649b404440a58002000c01b80a51e6d029e0018001006e3cdc05380a580b60292053c0030002029401b8f3701ea00ac019908f005e3ee40168f5d014e407c32581170602044c8704117814e407c32590d920ce1dc4872830b04ca07ea089c0d503f503d601b8f3721b2112c32980a7203e47d401b8f3711a60222053c0371e6e436407a90ab0896194c01880a681eb000c266800081c303fc04540dd850620a43f740a7814e42fa004c4e50011029e08291d4814b133485540398a164522003c519063219a2001c0371e6e000c8478033014a3e6402a8323010e1f6c8b480a7000e00e40cd90cd029a1c340c88ff9037605ac3ee88050ad6075a01cc0a7014a00dc79b8f9900aa000c84780330646021c3ec911109e240d406e91a30632038486c862901ea00e41bd40f5814e029401b8f371f320154001908f00660c8c04387db1022001c16c83012035038611480a681bb029c27890350caa08a486c40a7814a00dc79b8f9900aa000c84780330646021c3ec91110fb620448b483f9000e049c278903503ba000475b8eb920ce038406e80f506320d241a282d323461f840ff815f027e0b2416685fb0caa42ac138827304ee1c3486c840300ee1b2437f8531027a433408a804d0a063d7480f80a703e20b8c08b40f581ea044c00380f520ce05ac0c990cd02be0c8c05280371e6e3e6402a8003211e00cc04387dd100a1f6c8b4814d0e1a15ac1ac81d882bf001c05280371e6e3e6402a8003211e00cc19180870fb6064c866814d0232037407090670fb2) (q (ReplayFast.packedGroup 6 0xedc2e181dd036a04dc6968daf016a0eb4352853111d6208c33482a719d1130e17a802b0e2631ac1e985d309860dbc1db85c303ba06d405a813707621a94469878b11c623ac87a88230f2e19a439b8741234215ec0c98349040a338a666c2050691130e01582f50e2631ac26183b70b8607740da8d5b016a04dc68483ad0d4a16f43c788eb104619a41538ccc89870bd4015871318d61a9426183b10056174c389830911ea43e4298878b0e460edc0da81371a49130e1d885d30b66130c3c74c6b876e170c0da8c9f026e31e48728c6b194d1e6e2e983d30e961e6a635c85d11c643d496486c5054e31aa872c5c3076e06d41ec87b50bb243941fb51d187660dd41fb4fef876647427c8cfef03763e428e9d1d311d14b3636292c8a59705641a352c987a6174c3cc52c18bb217ca95ac2db03a94ac62e684e1256102ce24a80b2a27304dc0d84da78d4613843f2471380560bd438992b50382369c89c92a90d4a1a8c64e51398d4a2b4a6d3c2f500561c4c95a81c1038a4b040ee83b70b8606d402380b51b4e174c1e982bf15a64b2406383b12596238c47587fb21ea208c3cc87970cd21af43a08ae50bae12348d08b2709aa133c06c80ef066a2c940df80a322721c840b981330e5e37ea965c53116494b2656980b516460ec42df878f11d6208c33482a715c949e63089278a58f16fc3c752c19b4e1e4c3728ca316524aa46d186a70f721adc6d585890ae2433a05fc233017d4af63a182cb241a1e5a6d3d2bd1b4e4b0c6518b290d4e4aa46d14da7965a329c95486a71b4d4af695e85c325824a1c59652c58e2e107a960c5c303ba4aa496052c38b864a1a960c0b5055a4a1c6748ca71b4e08cc1d885bf257f226c91a878ea57b0afc59452b596d64ad45e181c90b9a2a949548bbd0d4e13842db83b10f1e23b443a85e90ad62efa95acb6b03ba02d41d886a5256a23ac4118669054e2dfa95ac531177d4abe1d983f69ff706ec7fd525f8ef613c43cb479b82961e6c87b81be8e2700ac92f85c3255e1c4c5e252af85ea00ac92f85c303824abc3898b2aa55f077406092a90b86224c6528da50d6e1aa42df92af1b6e4a1e3da9286a55f0ec45288a5503ba0edc2e181b5008e0f4c2e9878f11c643d418487971ac21cdc1ea92af06ce0b340998347068a01d401452af9b5a1c84695872f06c20db4832525fa4be36d45e181c1058a2ca292fc1c9038a2a941628bc4988302d4620513783aa207c12951238bbe1ea22fdc5c1247d00ae2fd8c3300560b046234c258b8648fa5abc5c1254100ae17a8bef0bf630cc015925f069e1a941d887230f1623a4417837906da2d5c61291370256310a624c4ab0b2a17a2620c1270361181e165835505dd00ae2fd8c33054e0afc6018abd0c0e3054620802b189131062fd8c3307b20bd45f782330d4a3104622c3b707ed310617a8bef114e31041d885fb18661ed462285b922b223ac8b08823016a095a303c2f517de300c11985fb18660b641d992b5114e31040158c490f6a311495785c5224500ae17a8bef180608cc35283b10d8a181c015858b0f1e43f447180fd104a0a0a95ac2f517de08cc35285fb18660fdc1df83d91892229c620802b0b8e172c46d8c4480571b143cc87e511f203f401552b38b6a4ac62b585e8a55f17ec61981cf157a4aa60679160a54f02d4334529f8ae21dea94dc3d506da0fda94ac56b0a2119a611982568bf70bd42fd86ff157a05ac0e98c450b86448c1af8668a51b1aa42df8790a4b716fc2c7466997de496c2e1928d0cd14a4624684b8a51b0ea43528c47254231241e383e9109a43e42988c428cd319a48d445fb988617ec0b582f517de0ea429888eb11de208c429928d182a448c09b83bb0b8a06c462080b50d520ea412d825703d20e1c1f4834f06b20c341668c24a51b0bd45f783a9188614c4477885306be46f41548c02a5130ea444d838722554a0e1f4838505e14a0636b80eb09a949f61bb81a6a4f71564390877aa4eb13dc2ac8526a4e71cbc83852718baa17d292dc727188545062fa85f70baa161a2fdcb5703a2311417a8bef2282496c62483c7075249c41dd8c1506ba0fa42fd884ca4e3496c62483c70752076c0678c410b1e23bc429836307d1496e2e183a9250e1ec462383630d4a19a43c791418b7a310a334c3a911d223ac477882f1046214c1f48387070a095c05a81db11be0eec0938c150e460bc217ac2f524b619a437f8b57103a45028e9c8870a211c3e24a91d2841b08347c6466985ea496c938816b07561c3c1de90f30b8631043348c43224606d42df872106be44ac093838520211c3e92d83ab05ea49c462383e3188a1f0c0e985b9157a0ef487980cd188219a462181b109c21e3c390856b024e04dc387872f21a549c617a816b24b60eac15e8abd03a631141de90f30b8631046219123036a16fc390835f22b2049c477901110a60e141f4526d8b9e419a935c74124d30f1c3cb525f86e6305292dc2f5056630ca8aac3af0e521e323e3c7e50de616543e388c69f7f1b148cc4f378b960c22387c55311d223b444388750a22164c2f442f58e1e0acc79b82f5175e43cc6bb8fbf1afa45540e485cd162a34546bc8729075e16ec2b5878d11da21d42f484e1057a35fa7dfcd7921e60ef450f8a1b0b8645240da8127026e345492d8d7b0af63efa92dcd7709ee) (ReplayFast.packedGroup 6 0xac2818baf03822c5450f8a1b05ea323c58387130b8636043d886b723620ec42df86a90b1e23a447588871046037c1dd81db036a35e405a80c10192049c0998721165215c433480291af6432c66a80e71f2e06ec7fb85390735037e3548baf1a2a1c8c1b0906506f60c641ee91a10d5241942df858f11d6208c47487d111c620941d885d90aa61dec3c090bd0e6e19ec37587af0dc2089c10b8cd51e6a40cc1e782330506037c334919723c6468a6c0c02b071e140c5838c250e25327e397838f05ea00ac2818b070e26170c5d781c1162a0eec0da8d7903b6030417e80cf1aee286c50f80c9026600a45d785bb024e1c7c64783b1251a238c47490f5110e2ca46bd85d5228203a421984d109a616bc24986bd2592360437087a31ead2ca627b855b0a2108062df820125192c1e0e281cb175d1c4e6be81c31785140e1c7802b05ea1c4c28145a7909a0fa2281c5030396071c5948ca3193e368c2d38db507520f145834dad8bbe18b26d1cca31b6a033c6d186a7016a0ea42df878f11d6208c69182a919c934b609b8312993f072c0e38c9e9a470ea43344c9f85862ca22d3cc9d1a51140e80d8c8f1afa072458a83b10a0635dc2e280cf036604d40978137193e169c1618d7d03922c5406785c50366327c2dc8d79026a049c1d88d7f0d4a1e3c47488871a4634ae3ea917a9a4735f42dc84bd0812145c2f390bc8b4f16e42e681a924c6348c3c888e30b4e12f4693c64122e21aca2d3cd79143612ec25e84850b56169c24886ad108200a439984f7011e1c446bd811102ae349603985509a471a7c25e4503991e1aa42814ca78c9207ea569c5db08661362281cd7d0b6e072458a85cd191e06a456982c31afe13842c788e311d6210443884a51af2140c4454c9f826e35e43948d14993b0eec89c4ad39af216646be85b7191e2b4c2c788e9110e1c842b5850c95a735f42e68c8f093215ac445c5b710d2163a389c713071e00ac17a888b191e329468a83ad15a636042e983d30b863b9c6bd87410f2e23d487c8c9c98f3082420f871706912b4e5698c8e965b1ec4593c6d51ab52b4e6528d150e4617641d685c31dce4a842f88d7b1afe154c3528d79235216f427b88e311d223ac44688870fa2208c87f85111a9a049c1ee81b503660e4c05a825b0cd20b9466a927b040a234e39b834491170bd40158ca50b860f140e38b2711162bdc5698b2d074e4a84583911c91170bd40158b2711a6329465383a911160f1469682c31b6d234e17a802b164e1c4c0e3888b0b863b9c1e28ca502d6176495085f10aa6026c469872f075631e46968c9f227e14c263ccdad1b621c8c2de84f70a623c14474808b110e1f44929850d24f61e0445b87451f51234e1d58c791a5a34aa445c5c31dce32940d483e72286176495085f10aa61cbc1af8c791a56349c69286a50ba2234c2de84f70a62238c4748841110e1214286888b1a461adc24c90bc9ebb1d549654d2386be348a445c5c3019e222c46f4da981b20442650c15703492c9e593920e990f170c7734b27964e0bd401583c50ba6419c2a9857b09e21d04650802b074e0d7c1e28ca51a5a321c1f444f18f2e13c47ae4b2785ea00ac1e285d320ce0d7c3c9920f0aa615ec5938da911ee1d043e887230ef5222e09a888aa0cf32946928ca518f20ea42e191a1194a15ec69387410f2e23d480cd0f90a613d761af8f5c9fdf0f743ae4dab8e8249d26adc3df0a011c4e1bb8712994b170c890471386e21c4a64ec5311af1321e42690f90a62212c87a802b078a45642c58dad0b864a847738b279b5e419c6d44713871e00ac17a8713164e0f140e383ab194a321c57b8b0715a5321e2e191a10756170c1a7857b0336065c39781b3019e1adc1e28d2d190e31e464f8ca1193a1c9c0a586a31fed34b635283e9109a43e4469878a994b0bd4015838f0e262c9c1d583c50b8644746528d2b14aa369406791890336237a684c0b5024e237a674c0cf03652c9e3898c8f1a2a35346bf86a50b861c8c8d488e3111a43fc8c44b078d4a44aa389c5c305861c4c5ab8ee723421d6c0cb872f160e071c68a8d4d1b0235ec391874302963ffa583c72f0eb62c1c596901923ba1d0c7ff47138586170c9508713078a071c1d58af715a62c8c52ac6a922551c4e6478d151a9a36046bb83b10e46174c184914d2519130e2e09240871f00ac17a871309860e3a528c0b503611fbe2dc9158871f0e3c1608ca4871f0e3c16087ee924308cc45347ef8fde36d40e48b268fdf0b047f78d2a871f24841c787b70f6a36dc2e983d314a229541d6837903520afc1f783f3054e2cac6738233257a229c2e181dd1ac236946d681b510f2031c42e812f0052238c0aa820903aa0b241a1438f92420eb40d482bf05820a9c5958ce701b60f3c11983b70b8643940c88dad036a36dc6b081270ba60b2c0ea838f0fde20ac4008829037e09f418e872905e1248649081c905822c9e15f8b2a924b13f40924921858236d2261c71300560bd415f84c3124207246518dab0d4a0ec429888eb10460a9c67282330cd2229c05a91611b4524861db8b2915a624844928b250b721a941d8856b0a621c8447488eb11da221c411887525622c8c43c85c522c241bc05a80c7024e04bc33480290a222b9407784f7164e31ae2ed84330e69130e38990e505ea00ac3898c6b0986))))) (q (q (q (ReplayFast.packedGroup 6 0xf4436287c6a6f30994186420d82aa08329bbc7430ef519be33786e29edf177c280862d0db24b5a7b1cf6f06423d8a14ec6e105394dd621e8f14a6e70b341a1537189ca12aa9b7c3b9027603440d8536da3961e229b5c6650f5d0ba618d82e8a6d310b49b3c5db099d4d9601f80a2a5e7176c97953638cca1d629b0c00f01e14d7e27586830de94d7620f85b0a6b70f4493642f985f20e8a174c3c9063e09cc174416580d205929acc66b24f21d629abc35b176d0cb641b832ca6ab0f641fb519d80de46729a9c5cf22650cae0a0832aa68b176c1ee875526894d462df84a10f1d4d3e06a934d8b8a1a429a5c2cf02320c329a4c3ab0f194d1e3aa87aea68b1b4c3d752f3a5e615229a1c6830f014d06216847ca67f07dc186533d8e6e0e6a99dc6d3265104e609c830ca673177c3699124a66f10b4269533589be102c25453338daa4c6a998c4a320754cbe2d99120847f1e1c11f83a2864b0c9413f532d8d4a08cc1295313a626340297cc0d525f14cae02480d6a653177c2805327a496361a955c0ef25550bee390857105f54c960f4830ca647487c006921aa6431cac187531f8e560c4298ec133027600a298dc5df091a171429d84cea6330d8c1ac8ba8a62f1924395531587860f14605531381b6318a988c0b51a454bc69638cad25b24bc2987c35918594c365ed814b16bd4c2e103829ca6132ea46b6814318594c1e2de878ea60b27744f08620a6072a245468620a6031a9465652ff98c64b1c62752fd859e00a294fc721253d4bee2469124a5f317140dc52d78ea64b5a97bc13300514bd627a8526a5e716ac26752f19b76496c6584491891e124412252ef8ce21d7229dc783232216c433887170a761d72974c1b525d206da121d14704860e8a976c3c5078230b2971c3c325c54bae0a28526a5d3011c06b52e7836e06d4023921aa5cb1c7c3c552e387823342970c2d107454b7e2df8a62a5bb1824302875c977f10145df470b8da61c2a96dc0af04894b662de86a50f1d4b5e3a78620a59f1aa496752d59046348a969c7211ba544c635184e522624b1e35192c6a5a310bc26952cf8176095a965c6cf0da21882958c3bb03694a562ed84d49dcb0f44772400989d60022089c04702254a263529288a3ef10e42a750d188864342647c655191d2dae2248b6a917716d494a47f18b961fc2454c4431175083e007820e809f013c454513387a247da807c48d201d401e2e491329b03016c6c04f5d87ba3d725dec3af17793e661dd8f989ed70ee47b5418388be060a071c05901c500d601a900689170ff424551f18ba647c21b2c3cd06c94a762eb83328b2f175c2cb528d8b821a4213cc03d04f10536032814c814f18e4053527b88aa4a7201cc03b0071498e1d8928c83ff0ef40ff512b875644aa91ed13f2351416e82d87630ed61da482c426d8c8a09b238ac2fd0e29233e03c88ce8f9b01443e651f187a61e5a8f1c2051f190d962e78364a3b717641ee862ca36319c429d8434a01f403c25d5149877a45228cbc0cd193945c63e1916e8b2f17042f74325a1ea1e643ca8597064a07528aac7b70be944ce2aa9132a2870eac2985125a24a13528a0c04f0fa944e62e281b6a24b487c03984ce84db012413681fa865f01e42338535119d0cb61978385065944761c188428e2b046c38a50ff807a18dc38648658c822192868c065117541be227802aa0cf0d1c0a7421f80ca087a0f7c03d0c6e07ba819c01d23e1029631b80a4a03718dc91e50058c86012c25b84209fef120c0154db78c8643426dac1c5038628da457c65f115d368e22b802a9b0310fc2134d77887e00aa66ad1db03dd329e2279004991f18943424bc79046214232cc4450cb12f06229802a977f100c2674bbd8256323a5c8c18105ca2e42185c6390d6a183c347404d809a0c2a49bc9370aaa24c25d0c6170d712dfe216802a96d7016c0c58088960f10e401549638c1e1ae2389c18701c110ae433842a8dff116c01546ab8946115c8da467b813e1a3423f4503864a09fa26cc6ab0d5a1882185c30b194d096e063802884ab096c1c082548523176c14884d8871f172c2e68c3e85eb41f478f843f212d037e0e5894e8057037c28182f50056070c5b583a90dfe0e3c58387130b862efc33d88df036a02d406783bb177a1aa45c88729251a23ac4118d2316fe4a2415891b08cf7140c01580df03860e3c37f867b177a033c5df85bd160e1c4c0ed83bb17224554477885305ea2dac1d483c5224a0fa233dc02b0a0619ec28c838f160e1c4c2e18587234119ee6c0867b0056037c0e18503177e16ec09382f516d60ea44b189610dfe0f141c78b070e26170c5e085d52342154c390853111c623a447790f5110e214c28884f5174246c49508bc725921af464f8cd51aee00a4060911a99ab04ec66a4d77875204cc66ad12b1721327e074843309a52e861d4896312c21b943dd912b07d21e0c5c8834f06b216c409d813317421254014875502ba08241a4467b8a060bd401580df03861aa45b540df871e140c0158b070e262ebc0e08b1501be19ea647c5bd0e521e448e58b288cf735dc06781db0776345446f8127074a2ebc3918d790b7a15c429888e9110e145c204917c81bf0e3c0158503160e1c4c2e1923f00560e3c2818baf03822c54161838f01be1eea2c7c33509a1037e24b8c9f071e) (ReplayFast.packedGroup 6 0x6c2891d12304d94c3613692ff876e4d527dfd4251f7e1882812d025244a411a978c06726c2028a972c9b1038e28da969d3d72619478e068813503610cf69da8a8d287628da08fc33d023d4676a0293fca253007c00c80f09f7f40cc01180f09f330e7c8ce83429deb307406d8cc69ab717746ad411f823e239638c82d6864b04fc0df428384661a941d888e484db09b41418d9d038e3192141c2b304da377465e86a51ba616f4969828304660a9c6814283a7464e6c9d2426d84da0d3c1419203064a071c1e383ab18c60fa442690f925fe43cc77a43258506480c1368c3b06e20ddc6aa8d1d283a509a136cf99050609b4879829f0649349e2059084864b0c940e383ab189e3efc605432599ba30ec6c393f70d8a0c92136c2831f3244a4972826d038e0f1c5fb86a51dea1adc6938c4e9deb2fdc925943f18393b8e2e2813528793b460a891e284db325c352826d0d6e361c693c4e5218109b664b8a33146e492c68e924b0d4a3c1c69384eb01fa040c082802b01423b4479c8edb01a6031c13680ef00523bd409782e51dc5349e92592f10e46349c86252f18d4a4302783d05309d6041401580a11e0d4b9614180f3058d48b68868364a2530a0c9014f99850635ce6cd81c718c52ea61d5835110ba20ae89491bc85070acc14147e7826e4de464e43258ba61f9a141cba906f22ea4415832517ee0f4c2e983b707ee32c41eb8c710d8a036c89988f511f243e4414885d050631fc1c0924b1c6e4bc2192cba9105651146b9832507ae3112192c6a507620edc1fb8399245a0c946638137193a3e6418680b525ca07a4a20522d9a1e33446b4924b277e35926b9d44510560ec41538d73245a0c946058cf5283a2172916cc2d19a2505406d922ca88b2ea4a21c3b70321510691a8254975320ac5d49216a417052c905542b983a07045cc4ba9a8560ec41b68ba9064a0a9c989542b87620edc1fb83d507ae2ea41929313981607045c34ba9985a07045d452af86e64aba192c6c50d4a08cc192881f118a19a408186f290570acc65d83b724260de415381911ba234049898d711ae6318c2de82330ba620ac6a38c9d1f32492c05a871f26024e92415c1a904660ec439482cb259e07543e58dc710561ff441385c5037e09f40da831d285550b642e8dd2a5f30ef497c4285875a092417382db05090bc6352942c846b0e9c17840b7846a02dc12b543f8d4a44aaa1ec0d3036550ee1d58e36a8732174658543787561e3aa1ac4fb0b6150ce00b9364824b13f409283a10b61471633891c4a8631cdc3bd542f82562ca23e5c233075a1f2aa16c7230f150cae165835306551e461d78790a857049c1785429801e007c09e542790ba363a9ecd0f90f160b8641087cb05c2094a8abd1570d2e5032980d3d90d464c029ecd3d919755096010801b01e1508e3a385590ef54ef61c582c9277a09f2a10c7211a75507e38d84fd05ad50768a691d4a7f750749fd8d1ca83b0d7c1aa8d54a8370b541a242ef85960bbaa0cc59d0f89505e39485bd02564042a0ac85d1ad1504e2168482a8230ebc96353f587160b249fa540f8d461f1aa06c6050dc5502e1698346a81343d493654078eaa0e6aa02c35f06c22edaa01c35f18754d1e1ee9346a803199c31053ff89ee143a9fecd1d06c62e629fdc3591a1d4fe687a9132a7ef0f0c1e88d9c9ae735cc66883cd1a050a661cf8298a3c70b4c8f148c3852a0b1a14dc29b11852366474836111b14fd61a293f383fa09fa905c3cd0e96482c1b24285908e23bc3c54281850a0e1c14053f1a29a49b29f7c7370a954fb630091d4a7d71cdc93453e98c761cb27dfc4e51f7d1f9635e87e4a7cf05a40cf53e58752094a283c7430a0d4f7631581f083ef0ea412b4017802e003406b413983ee04e29abd35727b94f8e21b8278a6af4c649ab53e18d52137c20593df89520b8c92d531b8dc24c6a9eed3191aa94bc69788dc6a7b71b5c19953d98d52371a293c58d0a4d092e125878aa7af05140a08c5ca7ab185c307875ca7a71a949d253d18c821aca41cc83911b94f3e339875c85331e7414c40b3848202ca9e6c7d30de14f2e1d886a511364f2691a878a8dbf17743d746458c8a1aca14cc29906891b6e36d86df0c414b863c292e08627011c0248312a78f177c9d791250b42125497448c3815e230a9e2c71122a21caa191c74706454f0e1758522a78313f42d8533f877604ec99f53bf81761a9c2dd87c6a77b07f41a152f7877617149258879041e4bda9ddc72127494bde97b92b0a7731a94759c6c51d654ede5318a6700514ed689d85c514cd4ece4718530a7630c343248310a75f177c36992faa75b1cd497453ab892a035a9d4c85f066e129c9d3c5990a194e961d88257246a1e429d1d2cf1b914c9e9679326a7430c3c1d181e90462094a9cfc211061d4e761d88530a73702d48b051d181761aa412a4f999f320e648e853998b7a1e229cbc50d0b3212929cac49107454e369c6878e864b0f444128324a6ff0f649bf539387b21ecc8e8539187a21b14141538f8d061bda9c6c58b0f314b3e1d89263246a4b3a9c5c6710eb135ce1e483d11ae50c6e18d81d4a7131d1c27b85590296149a9c3c3d926754e163398758a7070b347ae5381879e0f44632537f8f664cea9bec593066e14429b5c66326d54dee43888870956166428847c789ca)) (q (ReplayFast.packedGroup 6 0x3a32a37c537032a058aa36c7870f0a0784200864b0c4151ae32487671d5951a63b88e4ca8cf1dd43b48e66a8cb1d8c73254638ed63a92a30ce851cee10fc6f94e798c52189c73c545f8d4a1aa459a545d85ca0b9c7de44bd819e12f2a2dc067014547b633091ec91570bb47d546c390ae1b0c4554da599661aa46de4b2b9b4a2cac26d8b349b4b13a42718da49647139c2768b22a47b0e9c352923ca8b3170c0dc5457a3764d22a2ac56b0e4216fc27b85c925662284451833721f214343c687890706126c420545386a20fa2a28c5df099d3db61af8f6ca89f0f4c936520d8466483489951d390ba1ca48e9538987a606fa294c7410a513dfe2e8938896d700c45b54ed187963dfa076c3711da102ce07680b2a89b00c40024a55876229520f6c5d303d9163e2ed858ea4b3173c92c52bd879a4af2460c065118113c61e384f0a8970f444c254498a6e5052a23c1c51329511618788ad061951061d8878ca87b07444a5495b8396256a80acc2306ca30fa098c131202950ee2e585cd0b92318276cc10501fa3b62a15c5cb0b9a2b227c4cf2501f23e22a13c0751f1d509692d8ad0a84316a42d784d4a837176c2a4541580ee10d2a02c6750c4149a62e59268a80702ec10053fd803e004406b53f988fe100420a8620a7ef176c5df53e5a63a06d2189c3132435405627e9014a7af496c55953cd8c7618fc18753c78b96222a9a7d34f08354ec616093b0a77f4efc5d985611b194efe2b6855517694ec62f082890f794e8e2af856b18a94de63e8877ea6c32b240e28ab0a6bb16dc2da8a5ea6ab2a642b68ac0a69f0eec09d804b03610b4616782d0974318245d042d187420b449ae53318b8a12e2995c1e103c608ba20ec41d00261882065c0cb00514056167901492c718144b1400f801e00340785321a662413298fd0952162112c78e531387ba1d3ca0d50478aea157c82351ad8f060b348d6530da5ba45aa984c55f0ad6363297ec06f00e24dca88fc5b926910a2616182888f8b0eec8a392fd07450a262ef86d305120eec3d991230f8a447a308c56b0ae62c92299c6110a65405e0f081e7202d4bbe357934e85130a243d982bd054a448c96bc3bb193a447c957c5a1267149ce2ba856b16b50a261618288a273033c89c50178c3e1834990495b838a256a388c2330e421aa49d2428985120f7c9574331a1f2496a144c28907761b4c2ef8783228e1ebc38883bb01d603a40728bbf24e64c7495881b10b3e16840648331099e00a410e9016a4fb15ac56047118bbe1b4c14483bb0f06451c3d792af266603bc07687110bc249f42c48581026e327429c80d7007e4b4e1bb819ea4fb1ecc14492af266603b48918137193a035c01f927c8e230eec97485a106622efc1688711263a0c5499581b0a55f1ecc1dd86d3278e327489152738776185c96d92e0a42f15d490b5223933a496c4c0449592422fb2198d36925de133a144c6d30bbe0f741dd8783059a0e8c1448333066213542d08493092a097c0db4495848a0ac49744331892a49ca144c6d30bbe0f743d792d724460eec3c19147059a0e8c0578289177e4abc099802900de01cc03890ed099e0d0c96d85a10662446a891c5e124064b4c89152d7859a0eec09b836b22194b4e0e281d115754abe16683bb06d24432911c13b244649cc2d092b0a4e71b4c2ef84d4a44704ec1ee83bb0f060b341d1800d001e0a2407880c90361485e2b58bb2a2472a640e58aa2a21b0c443889024a08f15ac5e9504186b22a82812d3b1263d3e862e485229f330d6c5824f8b876231a2100c6a9076208027bfc5d1029606fa7bac4dd271d3db61e3910d24d93d5630e860b0e6136b66d686689e7f0f0c2e983a7046644cc47a88fd10421f2c42993e505b60fa2783c3c7078a3192293c52722b13bd69e688f89db708cc13f4dada7f2207a6b9d133229a4b1a696d14d0f1d2ef605a84c08f4b1a945de426da5a64c220fac26d01e607d43d283bb1a5a480c1bb91210b3a18b41cc83df0fce0b1a696c3d9255d1e9669682270f4934b6696920303ea09b42ef8f070c5934b60fa826d07b236b20fac1f522de09b23d3c68300550a0e324872c83eb0a0c0fa822706ee1e9639784c91e7a1d7608290c489931c8ca10433d875644c20fac28304da03cc97f82c7067a07d477a872324e6500c1af80db19b90cf61de813703e64b940d88d2d061a4dbc06287110e56079c16682cf0c0a00a43ae82978122055c0cf41f584da4bfc14b8f7f27f61d3c0fa822527d23db47d082e71a3a0cee0e38c1c83eb09b43c1828301e64bfc163829709921e9435e833d1efe4fec10181f501421cbc2c08f7483eb09b41de878307ba451c7b781f5045e086419d8edb04be3cfc0808f8a899309b497f8f7f27f60f74994429781e609b414192ff058e0ef43c194252252177c89186bd0f4e133426486d9067a43cc3978d7327f6080c3a792d7052e3e647aa841f03ea18e434583a304de160408f8037034535ce13692ff1ae53d5607994250f060c6410192d7052e07d411780a1012e019c2c0841b243e488c7aa904720c6409421e9040852f0a5c19f512384da177c14192ff0a023c1e1ee93fb1ae73c1c6b94283a40609b4159930d06da0dcc89185dd0f521af4989921724260a0ca15512384da0f641db8783224619ac3ae86170e320e8c8f782452852) (q (ReplayFast.packedGroup 6 0x1bc05493e4809f146429c8e9d031611240af821f006600b40178e131cee3824710806f009d10a6028822504ce3abc3c28e22862f014411182251be507ce29c8756800f198403287850f061d5c003875880a3099c0bc822300a20c5c6f081f31bcd0a0e085921a83e7088c2148deb0eea37c429b82830f0a1e0c0f944298caa088c21e876b1bfa10a43ba8fa90ee237c433b8dfb1bfe14e48b68df6885310f4032854e862f014413381790f0a1dd43b58771262e1e143c18e791d463b147648e4d0a721a0402c87571d7e19c474588a91d2d038e3ba87711d45014632582670f0a01443b8872b1c99014618b80e328da192c1338785085219ac395864b00a2108425b87711d2d12de225918111621dc475f86eb0cb2323c70584b71d6910a6071831704ce10a4a40864b0f0a1caa214c44b252d0c5e32582670f0a1cac11187711bf5038e32584010446099c3c385af0b52168c0f080e31bd64714141c76b1bf9038e07182831d0e19143838e8e8507038c133864b08021e1c2d785a90b4607848e281830c8a1c1ca3c41838ed60002071c26701c618942d4864b03c210042d187870b5e47143b594671d49038e133828328da193c0bc8e4700b21dac746866b1d120c5c45888b72222494c8d180e30632384403784291d06117c0c5818301c23874703804f84ca013a214c7830a721d6a18bce0d191d0a0ea3686e50c8a0a0c74386e71d1219aca384283a8da192c20087870b5e16a42d181e1238a19b43b58ec10dce0002133c1790446378c72182671ca651b41418e550cce19b472e8e61085251b43368e610cce397403b80510802078418b88b1116e444492980e31c1e189472d845f0306386c08c802901521c4c701462588ce150a18bd46d0cce3974706831685070a0c1128e5c8507088c6f18e4300b2112c141854f062d10660168101010d0c5e6478e5f0c8a1c1c73442679c86099c72a82251cba18a41118de3087e198402c841905071b943228e5f0dda3962133c7870f0a078420182671cba18fca0042679c8605e41118de304ce399c32f840308ae0a0c3368e61062e3ea4214c6e50dce191472f431788ae00cc02c88b724a6021c0828e5885071e1c3c281e10c4207e435542678f0a1e0c2a281f38ce21d5a0bcc2230f0a0e743c183a10686089418b8de31c86397471380590caa099c733862503e6394c21488b70506494c72a852b0ce205e43b085351cb510a63c287831f521b94322914f10ce397a141c65500b222c445b91112366494c3f08429028a14aa0f9d46d0cd639842d481e10802168c3c385af0c96471472a82251cba1e147008e65112a07cc1414e018c4e434472c48958f9a0e5c1d0804d2219189622b844b1ca63954338946c84cf088c18b8de31c86016471382251cba497440d925304ce189421b84570a86394a312c7631cca013470d802f23c9099e11283171cba390c713925d222222c432a82231bc6099c3128e5f08ba45e2355c7850ec60a0c7324625844a0c5c72e8e431c4e497440a91690446378c13382651cbe380c3558e531c1a18947218e2724ba444445887370caa22543428e0110cf1b9c73046ab805a18943554317844a0c5c4338e191c9638b402c875f02ee206c9298e251cee00cc0448e2988a23a4a712c2250f0a192c711c7670e563ab270cc76b062d19163c386449c0319b4a368e7090cf0894111876b1be519de3c386e50dce37d4322c2670c890c5e11283a1073a0d0c11187850f060c5c33b938b1bf919de20187870b5e1e142d485a30f06078433b8e4b1c4a393c02b81770ce24714a3687610c92391429a8e4d0a56392470087da8cef016433b86711d5e38c48ca81771036494c2958e7b10ce383621b85428a57115c295467780b2100c3c387850f060784a3686210c9219dca4087610a6a1e142d487830b5a1d642a546778cee1e143c18e2d1d5e39dc75681770ec200cc04485350fb63a74700d16924f519de3c287830cee3abc73b876108aa14d474e46778f0a1e0c22f84571cf639d42fec5350ec10c5e11283a1073a0d0c11185fd28da0c5ca3086771033112c22b8e6c8cef088ca448dea862f018c3c28783062e1d646fe431790320c5c33b48198f0a1e0c3ac8e30862f0c740bb8317110a465474243178f0a1e0c40c881b062e494c93080890a3200cc3b08e7a8cef1e143c194728bfb088c031822507420e741a187830c9e19dc7258de11c4a391c727844b1c021f648d985fd085138060bb844b01c20224700802f04ca386402694688cef088c03182250cee19ac7578dfd1c623a34225919502ee206c929886781c202243b88e0d005e3b14132804d1c4519de1118063044a0e841ce83430cee219c18e8e2d0c0a1e143b8872b1c5d219e32782250446468c40c881b062e494c43394750a3252347428e291bd605dc930843708ae150c736548d844610a421b94890896522e2a19460a91310dc1118df3087a150c6f354879cfa10fc6ff48959c86389c72a88951ccd5216a428de7089239b2a42c43b08aa37aa9b1c7850f064d8aa3fd47f1cea113c74854839cb6111c72a5465a8ca399ca40c7711d8951963b59464a8ff114c22c8e70a8fb1dac72c547b8ed6394aa3cce690ed63b2aa31d46728c551dea3b8443089e39b2a3bce7f087a39c2a31d4631cb551d63c1875aa8e71d6472754718ed6) (ReplayFast.packedGroup 6 0x253e0e89446921724144a781cf121524160e481c51209247e48f81c9132926c62db85cd039617a44458a2b1146273c87c919710ba27e24b8ca250396267249ec5df0806007420280232392133a452cb2b09c22c8a21ec4030802229417a843d1153112c78548a5880610048398457212d1f7e43888a48ef3074c0e5890a8e674acc8b391428b130a2499d454d8b8a44ea203c36707ed021620184050bbe22a2013c54d127a009c0fa8407058228da013c54d127a101c51b84050802009c15d82af13c227c449087072662299a013c54d127a29dc30c860b004e007400a8023151a02149db84e51bd61ac47008721217902165468407146e43cc4f0808514ee492c504872722c202d49e582330b11153620382bf146d02162038a37010a0b143ef40858c1618742a6872b010915362a687b90f06495a042c407146e0edc3ef91391c02186430586b1002a009c011801d276e02142008a770e423edc84681af1eb6127c85e454d880e28dc1608407146e07d415f893c89031cb439190e6880f120450483e325ca26c449e8db512e204dc2038a4e89030b6404286190c16009c00e80150c3a008c3bc8a770e661ca4240813d1b0233a435c93b71c223eda240ca770e5216f43bc82d907c60214201835f2286404447482cb110e1f4450b913509023894540873702b215323bcc93d07c64b92240c35f0ef61de42a986790901293e44a8e0b149d12062018401112a12045274d81804e00541de8d809c5f101420085c5019e12ea6c0c0cd027a06c2549c6190c16101420085c5019e13040ff86b28b130a9c4f8450b813e1622042c50b010a1f7e49e8971038226c2285c50b013e293c6c088948a1702144b881270c32182c30e8401152624f43ef8a77025628241dd8e2914ce06c40668e110d723c44285872b1e6938a62e280cf0371388e84787809b0302142c44a93810a25c40bd808512e22a4c04289710c161874504817d039a28dc53b872b06e61c847824a93825629da3efc08502f625c2042c085024e36043ef8407946e154c30584030c3a101c6748a670b7e38a450b83591c5e2824396872322b2515c47487370e8e1d0c3e88a8115261e042ee8e23032e1542717ca670c32182c30e91971c221ae453b872b0e420ddc8324e2999d2299c2df861d1c4a0dac16683bb2049389651b85530c161874504872d06be1c8c8ac88e90fa21e041b88e238cf2100c2009045207e10f4527809d08fd33a62e28ce89c3b4b1c35188eb10e212a2403c72121b11f7e49e92e5010b0b0409383b7036a171470086190c161ac42ce85a3276a29dc30e8613260610040428a4f0816137483f4085824e0edc0da85c51c02186430586b10b3a168c9da8a770fea1874309930307c605ac2018401086e1cac39090a9211a00ec70e8f3500b6388c07981d9010a201c3ef4e23802a008c15980d69c3b027449e84e5217936060938895149e36040508379034d360644a8a4f0802100c9728d811279386e1d7913f10b928063908a009c33128c7a94e118d522782495c4ed125528063918a008903027c2404e0f8f2e38368c985e89c17100c2008d809c0f1b8c75948978b86225a4f3d14d228527564ea8a6d0d52279a4eac6a30d4a2752701c02b112b382c44a8e030456381a705ce03089a114c21d8895080608ac84b4e0788061004703907708b241ca703c447088241f2701c8950802381c1158e029c0f100c2009075112a08ac851844f2129380e701907b087a42c2701c4430872421a6fbc5dd0b61225644a8df69c031864309860b0c3a4c0c3518a669bef100c2008df71e1a3c5c21c8f1c9bef100c2008df7088a114483a4df78806100483d843f2129141e28383089bd7182c30e872a977f175c5df4de18bae16c244ac895080610046f0445788ae4dd26f0cde11e1211047854de1889a10ec78a489588aa22526c0c09d08f919ee20184010cf533562f685eb2275297e3908a5e991f242c271899c91531b4c26748978f06176489d48958806100422d844920e5021e02a80fb08ba021a3b5c0570ed5219e02d803119a9206631586848ed700c40bb80888ec70ec435285b90f1d1c4e34b940d0d611aae01e870c8ce319c444b46779cd21dd4758464f8ee2193c751451b8b5216b42a38de11bfa37ac6f8831f0a3635720c1c1831d5119be6fd87630ede37f40af8df08cbf3a5c3b1876f1d32057c748405f80be4ab232cd1c322b6194c3768fa88c9f1dbc3ba8e64851f1e1c3c1828f0cdd192675887631d9119168d98d808c4b20646f5843d1bcd17f63c187b88a9f448c9018aad163a070c56244b7a39e37b42258e7e88533a1473b84391d250c5e22c84411d09099e3c287830ce217f2071c0e31cca1dbc72d42218f0e1e142019404843f1db474e4049842201220c5c7850f0619cc3ab4049844201220afc7850f06057a0bcc7850f064e2a0afc6710a6a1d5a028c4571ce1013e7148e7680930894028826702f21e1c3c2878303c2012402784030c421924756815f0a8a1d5a0afc7671d5d013e1128051009251b4725826704463a14a3080071d5e51ac2144049862e01441128e4b00b2099c0bc87830c9e184c30284290ce219ac7428eab009e1d6c18c91a31036494c0248e09005a03fc1118087086e522a024ceab1d0a012413281fb02be384c10f84451d25057e1cb85a303c2)))) (q (q (ReplayFast.packedGroup 6 0x2044929853d16d63b24753861d0a7207c43e0862b1d6101e673480491c82001c6ff8031073a1e0c1d08079063205341058e510686057403b8e8f0fc22054408853d1d921f0430e93dd1d61082e1048078829b0e741d0834500ea0d1a03cce69000e37fc3c387850b5216b40a6807900ea3a3c719866b1d96154419085211aba082ca43844b206618f4758466b8f0a1e0c9c2414d8dbe3b2c0a681791d1d05367288e690b5e16a42118661029a206c91c8e3300de13420a6ce510cc21b7c7658e69009239040038dff00621e143c1925316d63a9c3a98ec90a7a2024888814d247238cc03785391c2e1d8413d866b1d851d4e3c193c48dbf39440298e69009239040038dff00620c7c0468815102214f476486df00ee3a3c3a992248dbf39a40248e41000e37fc0188e5100a6023440a88110a7a3b2440d92531c661dac0bb80830ea61b7c7474753a50a521a36fc0731c2e03ec74d41f38f0a0e743c183a1068a0d0c33281f28cf71e14949461d8092390416c82e70e5e3b222a6c04100d2063c05144f18c0a1d5a003ce6909e208ac75894791d36001c10c8e50800f001c3ba8ea6800f0124720862b06963a3c8688ec30cd6001a278ce9b04563ac422184591d1e3a9c1a59478887b12342eb86e123224c6c94e84cf0ea61d540778434880b1234201c4bf228245ea200c3d90dbd0a46218829081971e0c3dd40c3802a030c06540df802a03244794085a09a1d9c85e4015887a0052013c74109e1007639090e6802b009c20081cb002a25244d540158802009c0e589a301be1014717935d002a17242aa801d010a17a44e788a3232e43e442e898a810b00542028e2f0a9a25c200ec0270802072c04289a30aaa17242028e2f26ba007420189b70cf617a445090f5125603ac2694085802a101471789710802072c4d180850cf65152309c3930369101600a8778880300542008937148510063098015003a10144ca840126d21d045184401a3e223dc3e8861d01be184c04e8015003a100c200895f08fa17e433c855314561ddc890872713f1184e3098981004d184e00a88971486287c44a80df0af6184a4c0c01501be18747178a25143e22542a984db1362265244bc015143e22542a980df112e15ec0138085147a139c30e80df004e021400a8a93132a26c45124897802a287c44a88970b0124f644388768c3b005449e8a430c3a483c504461d802a26045048613802a28c43c980df0c261874652875713f23d5451587410e4e3b1466a90ea9303037c00a857b141125ee39085bd24b1252600e93f692871eec91f4937803a100c202945081bf005421e80df004d24c63909258925726f4899898492170f54485491f86ce461248bc5cb2265005615980149223383479b490b86ce49da482c72128811eb62aa8e0c8f43464c95946af87a2483230cd1590abe21a2305c8690ec5005600a801d0c32184c30584030c3a0a9c3574015a5520052357cfbf09a50a0e3538ee4802b100c00e84d30bf2457c00a82828cf7267427089b68c4b189401544c188861174784443d803a2efa01cc4510055007601c870100390a568a6925a848b16f427b812b23a503c60cc81b4803b00746128026804715542f4401d80721b5c122935d0d7a0a5421e84c10b96100c00e8405004619ec07888fb09a221d42ed85e9123e4e8a260c6af0982037a357c2c500711306122935d00721b5c14a843d0b961af433d88fb10ea17a426085531c1519ee964944b0f3113062f4802b0aa6225214ac295007213042a6c4db0cf600aa260c295048a00e41628970852b10f42e5824500721af4201801d0046130436b891107a21e6447a90f9191e03c4360890522420a52260c2450392323a21ec43d007219ec01c8085128510f601c8085048a29c452d84db098200e42018401087a1bf484290a1087e3c9a260c039010a13044bd81c51379130601c80850136250a251c40b21250a5648b885d126109162028401266200e4357869f010a38bc2e28943048a23d487c85b90f1e0ebc1d889c71302448448242458b9600e435e92c90f320f4436b8984835f34b49644039852a225c14a802709461e0c01c87a10f86153415f892a8073009c30c860b00721acc4a486b08073128c14a8783080a10049988deb125627842ef86e122760ad42028401266218643098403003a008c4ea8245212242b48738a01077646b48bb90370f5a21848b480391f7606bc7af849f14bd128e14a87831216154c2028401094624dc4f88a17112e009c3bc8a372276171c4e780cf0981273e2dc85e9114643e44b892231116072c4e74a379bd6037c3bc85c512e227544d890e70e42268a50bc937052a242c3d08a170bda1f0a50bc783227527c625189f094131de401349f18c32182c3594937857e24da0fdc1fb045d128e14a84a3057224f2251c295112e1f0c200908512921864305861d127a033439586b11ea6431486084a314bd24de49e82958c2618643718403080a24dc2eb829509a124de30986190dc6009c154893693c3139c26d8a6c8c4b1894a304949880a10042e280d50975250e4a481c9137924de1538778923f172c0e492c9126e38323bcc779123d242e701920f004e100c200847d013e0284485492b9256250c2718a6c84ef15ac13b495f8806100423f492b89c224aa4a7c3ab258d037e4a780df12bd) (q (ReplayFast.packedGroup 6 0x87c12d87070e02397c72c8e61093a194492a425b807a087c311828f1cc219443b78fa924aa399445986411022397c35481ee843f1b941478e610dce1dbc72f86411cc907ce028804f00f207cc38f80e283e7078c0f98e5b2906399422982210c8e394a0f9c7751d4651fc00a81e30f0e1e1432386210ce6518a03cc04f0cf20144024822f00a2013c0f9802b002a0b0c1cb85a328fe01140db81b5115a01e4051812f25161eac306825a80f301b403c41f3809e01440038049072e1e0c1d081f3051a087c18b428d851a1e1c18a8e5b1c9238ac8ca881522d220448cf8e1f115a39d401e81ef048e4f44190ce9f23863a4218ac775062a01241d08397062f0c343974315915a2f04729428d809238d43ba8e38843f01040c7806883e70144071804e80f3193ca41404f809e08ac03c41799cb60b9c751416582ca31ec3518c8082cb1aa43528d3480f3013c003805100f205946f88de30e1201243c28397073a0e8410d81791bf64fa4126830d0cca199c4568345290a146a0bccdf10ee6378a0b2cde30cf6086c6fd81f326c61d9c6fe4079809e001c38480510f0e086c03c80cb03e619ec15f82b326c603c40b28e651c9a3b1474b8eb5063e041458886a5159d059633d816500920e841cb830f02f23a6408291dc82f300c43b38e431cb204144578e270d92230472a4165809238d471e87671c7d01e602780070e1216a42d1878300f103c631c80f082bf0ec45f840f18e061aca027c04900a203c4117802b1be6057c2f7804f03c6088472e8e2d02ee015c0248e3b00620e741d086471d5a14f4407925301063a4c22d80fb1d3a384c197828d20cd057e72e815f043a233c29b821f1d5d057e0248e3b1be600c472e8e8500b617bc0af816b01121f6c408853d1d5a059473b8637249905960248785072e0e844568647061a1cb20afc5ef1be618940248397074205940af88ad061e460a0afc0491c7639741cb83a1061a057a0b2c0491c7639741cb934b0232057e5c88e20806b00d48eb841881e3014400380f102be08640248e3b1cba1e0c7258069002201040228e211cee406c4049111236605e40b283151d5e0234032876d1d0a51bc74e43158a32087429c8e851d3a10ec8f641799c960e741d08319068a1f8410e8e8480d301a405182c3057e1eea0afc0491c76014472e8397073a0e84716815f05b20c3c18688ad1cee086431b803d0686392c03081f11012444404688851d5e05e4742415f9c5a03c40248e3b00a239742d7839d0b460e840af82e705ca3ab471088ad008239dc10c83431c960c7418a80a3021a043c7498e131c1212ec0dd849f184d0c5602080190279057e0788051043238b472e839d07420d0c725831d02ea2e32078c0511d26012471d8e5d072e16a41ce85a3074203c40c78195061a388474e85f105ca179c6948317043a3abc10c8e4b068a0c7c68740f1800e03c4383870128423aa474980491c7616bc2d18067021a0adc155921f1c1212fc081815e81e316a40158e2d00a23a4c0248e3b1cba0e5c2d183a1062a39dc0788e9d0be2068c2f388ad061e3ab41738c1d1a8e06ec2758e13021a2bfa078c3970b4603c218ace2d1d26012471d8e5d072e0e741d08409089a10a474e834b03323abc1a3830d1c420c841728c111a2206ec2758e13021a2bca176c6a5185d06e6051804103710146028802a82bf12841278ad480a3001c114821700920e5c1d080511c763a4c72583f50c3a089c06585ef1be6057c228810500623abc73b88af0bfe38b475681970a6e1c14710831502f60bb41618a9e8c3b3a4c74e845b044e37ca028c2270c3a17fc028845d089e379a028c0511bd9187625b866f08ba197a2ffc78525750cc6198884c885351dc21445ef896e3a4c6f984451d09165e32988188a3f1be48ab445588ba00aa20ec455005501e62f887b8800f01e47588229000d0d0601e916910221aac105c72903e101e603c8dff044e001a03cc0791d1e0536225802a80f300543c38785041601e475886670c7a1884009928a80f3082c0a68ea700f23b2c33c802b1d3611746ff92650c91082e0158e7d04163ac42278e9a841739f41058dff08a23a6a105c22d000d053603c8ecb0b520e741d085ad0aa6053473e820b1c66152c28f88cf1ca20d341938d5d08a6115475880f51bfd082e0a68e7d00f23b2c00387691d62082c22a822d1bfd082e00a807700f23b2c3b48eb1119a199c2a987870f0a16a42d183410c4217bc10543418c761d94764414d80f2053433383411d95053603c8ecb029a0d063b48eb0829b00542a980791d96001c3c387850b5216b431e90330c42107421a85970a96082c116814c84171e0c52b8a4b0e8615d4507815912c101e6015815f1d4e01e40a6cdff08b63a6a03cc00700f208b4758407982be3a9c01584591d35001e0038e6900f24d8c76587670cf63b2203cce690f063ac43b89479278a3b22003c14d04163a3c46780071d6219dca3c85351d4d001e0a681e304163a3c110867500f239a40248e41000e37fc018839d074218ec31e8ec91cfa14f4407885b24f63a9c2ff9449068d082e0a6820b04363ac2105ce69009239040038dff0062112c315820b1c661dac3ed88110c3a07c2105c14d068251e20a6c3191cd2012472080071bfe00c41ce8783074239441a28343043a3a3c3f088151036) (ReplayFast.packedGroup 6 0x24b41d983f712e20f541ec83d7123225144838fbf121e1b140d490391f3a41b417483b105662432496c901127e186c30682b30d662434352860d0c3e1cb438190e692030b0448046ab877604dc3558c9c92032404155890e9203246c1e183ab130224041b191bd109a43e48a1892c930326044e789d58b7a24b24c0c3bb1301273e4898703124b0d7c86c426f877a09ba169c2d31249165e2258596938f1aa49ef49bd8b721c8c8dd9158936f0d84391829305e126c680c88a28a53173c294429987ba0a62214c5550851105e2e284169357172c9354457889e115a33ac3df0ce9247e1ea891e80bf110c02f42e18ba64e22142c3ad05c1093e127828485d309ec1744385870a4ef24d1c38527e926760d48f3e88330eec20c42f1875a0bc2191c35b064526561d8932c86570f2c195413986ee04e218ac3dd06291c7616a871c931707940f3878307b20e8a4c2c3df074526061bb901692e7170c3e149718c3618541ec91fc92c315fc8d0495f8596482a4a4c57f0bed24e68798926846b0d441658234926f172c772492b8af24682479c1c7133d1b9e37389728e63183430f8ca50e61233651c89eb0d8a28fa460c5cf1dc922e645c8991120e074c4d648b99172072c0e4891a917328cc0e38938915f3bd496448ad877e451a44bc35f06b227ca44ac4dd0055216e3d886150c3e1f247f7933a8fb30f141e189828ce70da4339479183c6079c1a7835f068a1e4450647c58bb22cb23e0c5bd0e421564a2b47918722405a3bcc2cb282d1dae2b387470ef51da62e587988ec314d42694759846646fa3a9c75313c61a8c4e947538d521a945344705889e4952381c723122505fe381817f030e062476e47038e063bfc0be8ee08e0706140bd8fac8dcf24fc0e089b283ef23ac477882310a607dc1c383e88dbf1aa487346dd877a035a36dc6a512f91b664f1925b14d11b561e283c713711aae0098021248e035a33ec60d0c3e1caa33bc7230ced19ee21e857f242119de39089fc8ceb1b543d74673840a46120c0c18120ae1d9483241818ece1db48654177a8be2b543518adc82df05bc7748fcb03023e8a0b7c16f1dbe05dc7d5416f82e205bc77e46718bb610b439a466f82960d543a383cb22310c46166836b062117be2de883c84ef30bc2f78d7104ee072c6ab464f8ade102c2dd85168c830e9c7b64625824e4ac22f7c5ef175609dc6ab81c3185d18862dd840b095917be6b58ca51a22170c2f78d750c4248fa2f7c5c3194a344442e8ee71ade238c13b8d57078e502213bc3b7185e19046b5862516224aa46b385bb04ee35d41e985ef1ae2170c0da81271dce1c8492c8d6e8bdf178413b87b90c9d09de6178625162217bc9548641035243946b882b91ad61c842b58d670b76323435b94410d52222c47188e909b6221c6b0809d0cd613d427b8d6f0afa10b492182772532120a335c5bb0cbf43a442046258c8230bc3128d7521ca197a312c6411ad630bc1db8a1907a619ac6b885c3036a32940938d110b7a1ca442e925911c635bc87a857b23e21cdc9088eb90c4919ae0e48c2e8c832eac61786410b8619aa320cbab185e19ac5d58c2f0c8207045884641985e193c3da8d7507a60edc0da8127255220746b38c8d0b7e496c47188e921ea221c9368d6f1ad6468439085710af2190428b466b838a35c2327c2bf162230bc0e4864e8cbf07246b8464f984a35c2324c2e10f21191e216941a8c8b17643da83d90c59189613386248c83102c6b04625991a359c4908cd3185e071c1538d568c431ed46ab872906be30bc2de861d878a43622ffc5dd0cf917be2e68d710ba235bc2f78c87175517be2e68d710ba635d496181c31aad16a6391835f28ad146e2e192c089b31b7436c80e2806b114401a44b780aa03e40c28082813307d449c40938132024c01440038152011c001410980ce042495244938d2e19b407144539db23e2220bc41701a612ea214c4f70b92149200ac5df09261b6426a4003802a000a20cc01527c90e8600a87c48697005498e432f802a1b6a190c01525ed0c5e00a92ca862b00547b7428d802a4aaa121c0150485099e00a914884b7005426c4115802a0452110c01523f5053e00a91e881c700543104029802a00a2044c65500b200c407191a3029e0d6c044414f8c5648bc3ed40e380b218ac01888151036204492981f106c2022203cc7b903e901a63308065001247dc40c40518c8a1f62027c19323f1001e0038051009e01e40a7802b0cf201241ce83a100d2038c10e834528de08ba071c069073a0e841a18267044217fc071825b089e51f212dc5ff28f50886034839d07420d0c133946480d30e8425b867908524994022839d0f0601a41a194650f0a1e0c1104069832a01a2110d1270eb1053e015800700a2013c03c814f043212da10fd3f1228507ce27b81798b7a474a0a7c675119e0e841ce94490a6a0d1c0a78783054e0aac3dd40e39cf6113c74c4079809e01443c3807903c605e4a3180e30ce2096a02bc03100ae02220bcc1f300f2078c02780510092087c71c8e5b1cea096c11081790fb6518c10e8e2b0ed608646f84179809238e401e862b22d220440f881790c820c8210fc079009e014410f825b8f0a16a43c185ad1172518a10fc04f00a2012410f87751c69087e03c81f3009e014400381e304421dd43118e53007a))) (q (ReplayFast.packedGroup 6 0x19dc0098c250552186c30681e30d6206cc3a99037003602d408586ab1f360eac36d86d504e6095c1f8882311d650da00dc67700261b9c010801d074a0e44306861b0d6206cc612801b0bbe14040f086bd1472288436e919883c31b9c01086770026183430d86b103661d4c75d81e120423d7c00e83a50776079461287d90396079c36a824f1409079e33b80210c1a186c35881b30ea6004c83486350cf907964c8897d0a3a261c3ec88ef049e442a00ec60d0c361ac40f1802103661d4c81b8ebb0d6a451c0ed81b7077e16cc154801b089e007436d81e5131a26b44cf829d175232744c341e587561b6c36a81cb286e08cc198831b1425006e3a9860d0c361ac430a86e321c6233436d801b0d8a2a3c0e589b8836707940f080cd04dd004e01082b50042004c306861b0cee02663598025819e4d32009c021057e008415a80210cee1eec0d98753002628e44e58a210d560ec496380b511d61f4c3e186771472170c8d081db11be0eec3988f751435004e33b80130f85006e30d86150c1a187c4d981cb2605004e33b80990fb20eac2e191a10e060e441dd801b07d2213487c80130db1006e30a860d03c6006c01281e703c20d3c44b822f068a0d0c34785390afe0582009c5c3234219dc3a986150c1a004c012872d016a237c398868f2656066c88d4731802600942bf813c8e5b43e441083ab0e591c0e33b80990f7600842e191a10f061f641d587530c3618540ed9147016a042c43d84d30e064cac1a783e9109a208487c86d90e5b4b1c4e98d2313d91c0e30a860d08da1a3a14ec95b287906ce075829c81331b9c33b80990042043c0098025077625cc0d9809b02790266010810f021a186c30a81b7283221ec04c46e7857e008236eca391466138451046b58c1a186c35a87531d791b6e4c181cb13dd0cc61e281cb07d20cc453146d592fa072c4ee46ab93d6272c510823307621aa491b925a8cef0b0c01046358c361854306861f0396070c33b93050c6a254233ec9990396070c531863512c919de1d483c506620fa231ac5c3219a237a2f9c3b124b61aa431a451d9332496c4be429d83c607941ef829c89031a9487e444f8f060f748a343f18b724b7a04cc5a3228d008601082c101310e862dc886910b9008601088b885d30ee48d640218042489c1744021994a19dc04c83a10b863b9c17488f30042071c4d34021a28623a444388e321ea16f430a861f226a049c0108b570eae1b5486c926d0f22225a1d0c09913ea26441d78723074215ec5138a2d0b7a0f9442d8a3e87cb1474a2743a193ea1c8c2e183af2422008451081270b7e289c3c688e9110e44d47738a2c835b40fc82f844f20a100862e18013004206d436e88de81330ba404c81ad1472071c4d941ad81320ba41f28a8907421b9c1f08127035a2a542e181e303ce329453c8a0b0b7a1c8c29888e311d243d44439135150617542bd89b30be647548f883f507de234c50c43e5839226ca1d0c09907620acc4f141ad876e262a04cc1ad01320ba41d090f311720a7c0e39227133232943ec86a32256261a1d0c1ad01320ba430d86150c1a187c1d089eb21e61ac451086a3117226449138fbf01b6329439686771f2d0e8614f81ac803b183430f8a270e5600720d6c09905d206b41d089cb0d4a183430d86b30c3e0f9424089f487cb1aac91343a187421a940e3897c8743183430d86b30c3e071c0e683a10e5a19dc87343a18d56252a0d6c099058e0fc40d6801303ca006c01087bb22061e0c1d089c306be275c70d83c512f9090e47488ef105e214c94141ad81320b1c306861b0d660ba400981e50036187c01086a50f76440c3c183a10e5a06b4121867707c9090e306861f0e5a19dc7ad41ad8c1a0ba404c83f10c3e079401082c72206006c00987bb0f060e8439681e70c2a090c352861b0d6602d40d686770756078480e878b1f6e071c0fb82e5130d0fc604c82c70c1a186c35987bb13961a94174860d0026079400d861f03c200843c183df0742451c39689f50e4640741f28f5b035a3edc1729065044e0fae79a810521790f9608190bc81330edc30d86150c1a02641f282a71316451c37182b30d66260c4dc93b912f90f96153809905d2186c30a860d0c3e3efc1f281c907d6262c30d86150dc6036c0e091470b46001c70a86c512c225da1f5c0db0c3e183430d86151f7e262c8a386e3151e1b1470a43e587ca07244f743e587ca186c30a87b50dc650848a343e587ee07240e081f512aa0dd439891470cee3b2204cc2e907de0f641eb83e50132072427689b9130624dc15986da87cb187c306861b0c2a0f5c7df83d912e20fbc17482b30d660f944dc898312fa1b1435290e287cb004c01083e5137e1a947cd80f70bf6035c7af43e581b63e747cd86c50d4a27a218dc31b11c50ba648082e907ca246c1f583f1121d0f96174834f12020f941e2890687cb24fc1d583e9109a43e41d592c7124e43cc48686a513aa50da174c901127e0ba41f290171236183430f89130e5a1c0c33e835f1cca22b233ec913139e50fc2df893912190f96480893f05d2186c306801303ca006c0108391072e0ef4359890d0d4a0e84489891b22560f9433e870320c90ba648082e907e60fbc487c93f0c36185430682a70566243c359890d0d4a262c8a38e0712890ba6480893f0c36185430681e30c3e) (q (ReplayFast.packedGroup 6 0xffc1fe85bb0a1e2224443887111d212b4351925b13c91b9e373886a919b16ec253893d0a1d1b9e36e81dd016a136424b83b70ea623342a983f9258630943db8e6f0dce29ec54b89b510df174c2c6486b8dba1d4c2a985d509b20fe41fd886b111221bc2e188f3148a1184341915514d523ce36e85c308c61d4c2a985d509b20fe41fd92a91246118434188dda2aa2502435c4630dba21ac52e92a9125d21ae36e85c320aa049c3a985530c1b0fe41ff85bd0a1d118e3a9857b0aa6237447989010c1a29744b3846310d60cdc2cd4791824e113a306c90111e61b743a9857b0aa60fe41fe860d12d2118c435885f03ba02d42df84a68c1b1b743a9855307f20ffc2dd8791111218323c8c8f30dba0fe41fe8790921b129c483c0b503b9240647988dd0dba1d4c2a984d907f20ff45228a470b76166c44487918f220772479c8dd01e613644798901148a1c0c529490189be13ac53548f391261b7246ec75311ba15ec4b481c11341166e1fc83ff0b35237636e85c120aa049c87987530af6154c1fc83ff07f616f42878889110e21bc47488f31202237423084630352163434185d312ea25e43989386920313649ce89d091e71b742ea84d90bea1edc9ce89e509d6274236ec7530aa610f426c83f907fe287451486dd0b7a1c84286888711d223cc51d8901123a137c51192ef28822732480c43d0ea628a42de855307fe0fe4390850d110e23a44808a2324c620744e64901887a1d4c51485bd0aa60ffc1fc87210a1a221c4749139074a14c2479c7210b7a10f426c8a1d09ba13ac511891d0f1a0e9489c46dd8ea610f45148553132630940d4843d09b228741fc83ff07f616f42c687210ba6143452088890f6221bc36e8a3a91bb25342bb84628ea7175491546e787fa0fe42df84a710e223ac43b886d138e136401583ff07f61a8c70e8789223a1a0c3a9872108c22764373881d0ba6251a469c3f907fa16fc8bf925a8f2321c405a84a68ea7137c1fc83fd094a217c4638f748e631edc3da8a968d6b0ffc1fd86b48dab1eec2fd443d8daa1cc4469843d14fa1cc44698753241d1b5639888d312d21cc44698790887b10f436a873114ba234e2b78600887b10f4428c553242110f643d860108791d969b5868e887b10f41b1835f13fe1b6e9258968887b18041d583c521e61cc43b286830bb20fe41fd88d30e4610f43bf873711ba214443787d308c213ac4ec86a50de21af43d7839122721b6a46ec3c521e60cc40e189c52496254a21ed0f309b2237442991bd066210f44e048d387561a0c3c0910b11b91d965ab85c10bb21d942f848cd8f5647fca2c48cb8ac61b6245cc3f907fe2174456c7292399225e2b7802a8dab1b54907487b8c02268242dc41924891d962a9876488c70fe41fd808108c51f66391835f0b7e436236dc601125d1b562a986d50eca1b6c2a98601063629f236dc5530db615ec30089690f23070c4d046db8aa618042a986da8ecb180453d47538aa615ec36dc6db14e51cb63dd8c248dab1cb436a473189b200aa36ac3f907fa1b52396c4d911291c0e26e84e512451b9e2b789a08dbb1a0c23046c78af214763dd85f689b3147426c89a10c0215642b886c713511b561d585bf0da91b6e1e386d987fe0fec3a0926d0b9e4f0a36ac6a322fe4b1a363cc8712991ad620c888f0a491ac692d86a911d621c4256451d8a3a136496189928d57223c19b850e8a3b13644dd851d07120e0c35588e321ea1ac228ec4d90b8624ac4d4851d13411ac626c85c3125649b44d446ab89b214c44d0451d8b9e147233ec5c30be914762de85590a39144e2e881a907fe0ff42ad85ef0a2519de216927f26d1144e4478512822f0fe41ff83fd0b7a1c8408b466190824eca31ac1a907fe0ff4420883d11c623d49a4876523e1187e9b4879d2485136626c920e8c37170c4954615835228bc53987b50b1a174c542460187f20ffc280c7210b7a47348a144d98aa615e42bf84d90a0116362de851c89b315e42c683370c02154c2e885130386458c47b86150b6613645149287289e29f230ac5d103521062306c4690a1d18062a983f907fe29cc2cdc7210b7a14322c6c5790aa6223c2cd858b0a2629cc2dd8a610b1a4aa40e089348b37235c2bc855307f20ffc2cd85d30ba22a1453987210a1a221c4749143145e19143da83d90e6e4a7c1a78c448b37223c2a981a90a261474539458d838628ba28ec3f907fe0ff439084b5896a166a289c3ff07f6050c292450183520ffc1fd83fd12d625a42e884d9111e148c39b874112f219144ae91430b7a1df226cc1a907fe0ff42f74493876647aa227c5130b1a145a208c411230510661fe83ff10790fc637a88cb25910d2e1ac835b06aa2e3a02bcc23160a07246aa40518cc2014402b433187520fa2197c5b90c023cda04cc03d01310c862e585cd18b50c6e2e192a0862f0e648a54315918a231c87a90f92719004e2eb82688007004c00140938026024a14ec01309250a3600984d881bf004c06f40c38026030a145c013083109ce00993f884df004c1a5426780260cba12dc0130641079e009831683cb004c18a41e380260a320f0c01304b506ce009826681c7004c0714029802600a204cd0ff0c6e0a2a030c0610d8d00861e88f58803b0eec89c401b84664e42009c013004219dc30d860d056a0262009c0210dce) (ReplayFast.packedGroup 6 0x4aa42dc83f907fa0ce41c1c0b5019a1ac219cd2a91336049c2e583fb13420ce4306860109b6221c1c1802b11d210b49a88e048dcf07140e889928d6b1cc42e586b514c216e41ff83fd135206a40e281c9108225ac49a88e3232e496c4ed46b58eee25ac37392a90d691dde92587319406160c53946e7839e24d235ac1d1145d185620c843d0c291aae3a1832b865620dc4354615935e06a42e9843d0b1a29d2300c3ff07fa16f4919860c896b10f41a7835906be0d8c50a8a07270625ba231ca290396268220cc463083226ec0d485cd0b1a29f220cc4630b7212d40d485cd0396106445181c90b3617a42c68a29058a4aa452e84e114f5166e2e681a90b1a24ba25ac463096a16e42cd887b1325166e48483f907fa4aa44cd8615058a26d435184a510ee221c2cd89a0896b118c25a89930c0226842cd8721110e23a43b191b712fe1a8c879899a8aaf160c4d045138c5a1ebc36987c288c710f45488463087a144c9bf8a8a8a2710f428985258b7a29d2289c43d14ea10f42cd8721110e23a4a20878913be1a8c8798a64896b10f40e98524885320ac92d43898852155c25a86ab07121ad4289891d03962422289c5c90a260fe41fe81d31446138c2f4888b1146273442f83bd14a2129a35ac389087a118e2318a7487131aac289843d07f20ff43fa80b5071224ec53286b5094e12b427286a915160aec4ef46b5887a1ad453a43898d561fd428986e70e6224a4a2a84e112824dfc1c447318a261cc40e4899a8e6317243fa80b507f20ff423546e78b9202d41fc83ff07fa24bc52e84e3094e21cc42081a9134111ae271846a8d5704dc37386ab14ba160c4fd46e7826e1cc449746ab826e10f435584e3039251544d04513887a16e42df8a6482a305440aa80de896b10a42ab85130dce16cc2c585910b72448425a46e793421b7464e86e68dbb02d406683f907fa1ac64bf86b113351ad643b88870b35144e21485570ba206a421e83f907fe0ff436e9121193a465c2d980b51082216c35a887311c61cdc09f814b0eee1f7c0e589df0a2629923efc3f907fa27342898a228eef242c508925b13911b762e881a907fe0ff425a85b90dba210444188e30b361b664ff8a5d075e0b1415c92c71b4a1e3a25ac43d14ea12d45034557885210f42e286d9255244846748777135e155c53a8a07035212d23bbc1270eee0ffc4d0817913111dde2e486dd8352072c36e46d98db210a21c4c389128d1cc62c189148db31b644d086d924961b9e2c189888db31b640d485c92496072449784b512291b7651484b513ed1b6621e924b0d57281c53a85838b7a22e22abc43d0ba226ba25ac3f907fe0ff42de8729096914960e389ae885310a421e896f0a4a16d44b44525887a25bc2e483ff07f6149439b85571f4114962c18959087a25bc2e483ff07f6155c292814b1299160e21e896f0b920ffc1fe8583027e25340d481cb107e2574476890b22b2255a2abc3ff07fa223c2ab883c8b0710f44b785c90d6a155e0d4894c88d717a43ef84a6885310a423581c51341144e35484ac8a1f1d04437446b885210f453a4429887a144c4d785570a3210f41fc83fb0a1e11ac7398e6b0b0611bc2148de488d7155c2878519087a0fec23585831d023bcc2148dee88d7155c28783fb08d610a62da83f907fe0fec0b9817b0d5610a2235c46b1d0211d46f4446b88ce11ac6f7450f8b6a1b9a19cc5b507f20ffc3fa81270a1e0ce42f445578a2610f41fc83fd135e26ec0e785c903a216d448489932552266c2ab8615094a1aa435186dc8c2b10f44d784e10c034dfc4da455787f20ffc1fd887310ee2234443852502da143a231c43d0c0228d221ec61508c610f439889011196244c2e181dd20aa02d409388dd07f20ffc1fe88cc89b3161c2fb4463887a17ec36c84630b9e10f446584d90eee29142ab85c3121e266c28989668eef1b642318901119613641fc83ff0eee06a44218877110e170c82a8997024e155c28748438e6224041fc83fd12191dde36c84630e6224041fc83fd11e621cc48646d98b7a232a30ac43d0aa617da231c43d1196118c3bb86d90b76185236cc463120226a40d481dd016a10f439883f907fe0ff44218871094e18562fd8a60887b24043da88cb0b864154093843d0c2a26ec0d485d1022d185636c843d9196118c21e84d90c291b6646585bd0db11cc646585bd1202136461287b51232296439884eb09ba251c9548a6e9233232c231843d09b2246430aca490ade18544d4491991961b662ac83898dce0e2436c4913a5862402487c90111960fe41ff83fb20aa0edc09381910a1e220c44688f30a4606a43a5898e920310f448081a91325240621e89931196118c21e8a2f09b228742ab85d10b1923ce1ff83fd0b9e2102465c43d119628a246ec5fb14dd216e1ff83fb10b5232e465846309b229f43da90e50b0e146a465c46314e6136452389a107a6232a437c3610ef521ae47b91f08eef118c2e785d313511c0e34187768dcf0ffc1fd83fd0b9e1d0494746dd936a0aec4bf44638dba118c37387530aa64b0c954899b14de1c0c52e44638dce118c36e87530aa624a449785c1250e24244a38703835221ba373c6e708c61b742ea84d910d61c0c2e188dc90d71b9c36e87530aa6175426c85c303ba415440e85f5016a049c3db886b148e137453d486b87f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x226a484ccfb04f207646e685bd18ba06a41e780db056632dc1d882330e424b3c6e085c522c23b8c9259055016a031c6a0812f274a00a43528dd726fe37642e98531257a238c6b6882503aa0f541b78155070921ae0ec81c9056630245fa8c55076208cc298886b11d6458441180b511360b0462f49038e6e154c707490181a64582479c4e30d4624da46ed14d10b9234e0ec8d95039230e2466c7b3164d232e275938e91731e0c246839b0bbe4b142d8487b8016045a437c3df0b11098e12e82630745195e32b8c6090d73024626892117e9217e09b81a290b71a8c3528caa84f3216c0ec8279038e2d7242dc279039a0762423c5bd286d210e3c291868c070f1c1e28c60822f045c30146c3822e4ae2005c11700151ac61e283c3181109e613c8bb5054e1ac235ac6bd09a91ac613c86b1176a2e140ec8b5d2586036c5ef85d30d6a224c5ee46b58d8a1b0c0108bcb04661ad23ead28d0faa45f23bbc6a326e11bde3da85fa8dcf1b14361c6a309ca4664379838106fa440213cc6b10eee224c35886e703b2070413c44f987624b6213cd0f307c2049c0ee80b52586318462f8bf50dee045c35283b1134a125c908855318aa16f439085312796238c47488eb070e08dc87a88871046144422782550b2613e431b82790d861e6237bc6a5076213ac34186f7118e43e42988c54907b1234415c6bd22491b9e37386b107c2049c0ee80b50b86076462f8c4d0b7e139435191a10aa63154390878911d24dec475480398c2317c6268c090b7e503a3efc2a5192a0ec42988d8c8efb0f743d8933a8eef07640e08c388e9347fc3d588de8e634db428846e783820762142d0f9286e46e42c882848dbb0f0c67f46db8aea1b661b089bc8d6b43cc5b846b183b21ac45ed81c118b91ac60ec81c9039e2d7233bd10d1215195e3a18c2a8c3b0dc41a3459b8b7a201a0f5c723124907662cd8ac303b22d140f5861d1636072c1e28b41194a0c6c8798afd168642fc598461d856607ae0ec8b450b362b0c56c861d1636072c1e28b41194a0c6c0f58afc8c3b2b641d881d9168a166c56190e516822ce42e6853111d623b44118875256618745a186a509c22cc41539161254e2baa30ec1d926fe2d1230ac35f1c3507aea1f8b4283b3166c56181d91636072c5a08ca515fa0f4c1af861483b3166c5618b390cee2d046528afd10ba238c87a81d915b20aec150861d1685076608b8ac30b362ce433b8b41194a2bf442e88e321ea4b248f8865711d220bc4778729075e0f8409381dd016a05ac1f181d910060edc1e985d3035224cc3588b0d05961d2442382f3046e07ac95c46b183221edc3588b428cef2b0c1e985d30cee0aec15090f316862bac59886c51b4d19de56c867705822d0a33bc76311c643d448b86768c3b4b34575459b95862aac0e181c516362d049618b4515862aac0e18b1b0f26166c58681630eb605041ad874320060fd47e7459b95862aac30e8b430ba607145a081c31636077405a859b15fa1ac41598ad88d630ebc3528dad0cef0a9c575459b95862aac30e8b4303862c6c0e28b4107c22ce42de87210b36238c87a91f10e6e18d64859427123d166ea20859b0f1118760e28b410386224c58d46159c362ce2306c6a51b591806298914d1e6d166e56c86a30b35178e87c82f08b3743cc5984583816a09522abc3ab233114963388006896b0f743aa83fe887b1d5448543fd8c7a0a321fcc3dd0e9e1eba1c1c7550ce90ce6216848d26cd045e1c1843d096a28d41c1843d14ea0ce42b78a4d0ae225bc2a98117140e04dc1ba90ee822f149405a843d070629d42de811715220fe41fe91590b3623ac093887120aa1714532937f0aad149621e838314ea16f419c857112de32743fa8a07024e166a25ac43d070629d42de8721022e2a4419c855914fe26bc25a861c8a271f0c0fa43ff8bbe144a08bc43d070626bc1c1843d0672174c1ff896f022e28d4292863487ff0e0c21e83390ae229d208bc383087a0ce42a983ff07fa29d42ac8a7f135e06a42e981170bde049c47a905523aa47c42cf859d21562852231c5c508c5155e25686a31515118e24685db0ce2105c2d880e501d213f40144097812e03b40488028871344f411a40d3818e034c014438386720e0c19c85570bce178c2dc83890b061a8c2b589d914f60aec231459b87f20ffc394885d239614522abc5570b9a15ac4d0455782d616e41ff83fd0ad6297436d89ff1342155c8ac458d8e5214522c1c3f907fe0ff4252887111d644743c7455783521df2235c1370262327406f8157011e06821c1c575070510663cb87990e6e1af433b43fb846600821c4c6a911a50e0e19c856b12d10ce61c484190c2a1ad41c1833907f6240c0e4894c87f7172c1fd81c90b350fee2dc83f907fa24244d085831312492c64e899b016a11aa19cc33919d216e42e583ff07fa0fec0d481cb1082238c2ab83a5077a0edc3c789cd0d52288a2abc3fb0b720ff41ff85cb035220f447a92c90d7a210445085e911c633a40da81b10b4203342ab858d14b9155e92d84db26d227421fdcce90b720fec36e81b087f70eec2ab89888673172c093833908c6160c30081a9129a04dc4c44339824e16e42e583ff07fa4aa419c81a9108218044718969026e1b621c1c6b50dce07140e78909067316e41fc83fd25520ce41c187f48673) (ReplayFast.packedGroup 6 0x496c1d89214932326442db89979762264e0e28c349323264c4c88b9e93270714488cc230aea172c48849918b963cdc47d8875242e17a24c7c6a3197d26365d8892116f9262e5588a9b278e2a9a4c4cc9b1242362a4c3cf7b053925f62d6897c930b416c863498387aa101a4c0cb4b09c22cda4bfc4f502f1191e497864690870f5442148ab85ce22aa4bec7831bed252e2ee9346901718248a8471d89f61c723a8c42d0d81108623e848300961a2c21042d382b60b4a38ec7510e39151e2cf894b1016151a4bcd129001e04f22d6c5ad283e0e8a4bbc5af26d2001a34ac4ed09c633c212ec049076a097434a46478afa191a4bac56b1b2525ce6a88d4f081635324b8d3c103c5079e0f3843104d125be21692f2926f13b449b496b8eaa0d224b4c5dd0ce90e0e2ee8382816315f40584967898a0cd2146c48d099e403c146456d96c215b462c49658f0608ec4c243fd885a4da49a083fd0905035606a92f892bb4104551495186c63e62202c6d30bf103562e280d508090d2e1a58950816310b4058495b8ad633624a9d15918250d2e1a5895292b305740ad802892af0d6c6114955a286301a4a9c36306be2e324a8c34b173e0d84683494d8e461c8468c494b8b3e46924a3cac122862aea4a2c56b0aea2aa2454c7210a210be602482f885eb0bd422b88a920e5132e2658550925f055c49740d1818a03422a4c1570a9201b40d04941a4ce154249fc56b186d24f63948c4a927722ec554493991762d6a49acabf158e2b0445dc56b117524ce26d919a87330a7c1cc492f82a600a245dc4e10b6e1c8435191b711d223ac476888710e221d42f485950b2612ac62088ba8a0f0d6c283492d958e0714557486b90d62b02494caa7038a2afa493c1c5156d068e0a9812f03450a5e062829700511e863d089168bff15f42ff439985660e6248ec2bb18b117fe014809319410e6689190f3073216e448785ff224204c464e859f0b3a168405a80c50052055c48e81cb15822ad41e1856b0e424d2447190f5124e10cc2a887370eaa515c1ac8ab8924f50ac564882b0f31247689181570b722c5c58c8abb0b9a15ac3908433283615f401584db0816466c9d488a28bff0e642ff81cb156e2ad41e185b903d5240e1b890708bff43cc1cc8b190ad62aec2e68af516322c5c89183a109c2136c58f8b150afa176c21685ff0da602c6058815725e517fea1585ff1642072c56445ff8bfe072c1e38ac1157e2adc42e88e321ea247426d8419157917fe5718b1716322bd455d83cf10ba238c87a891d09b6106458a4399839243cc0e98c3509c60ef48918c37121e17844818c3f0bfe44840988c9d0b3e031401481570866506c1cc87c30afa30cc9a78d268733448c890859f02ae177409b84330aa216241cc8377221917fe0e481d31826448c4818c3f0bba43cc61a84e3077a30dc2f083af10ba1ca447487d1124e30f48cc86bd268e015c3e185ff0ad60d54a18492783a6072461b885d11da21d4271856b2566164c0bc8127124b06d495781b09207072487981d3186a16dc2718c3718020f444818c1307a2138c48e49038bb6172c4879121026232742cf80c50052055c21985511206506a48ec5cb10ba0e8447185530ad243d420c802a8ef3164c0bc435386a61de2251c41b09451f9e1de87e68f4313b43d0491b8032003409e4919803e046c7ab4069807a18dc03449158ade1c9c3c0491386c60d7c5cb481b8d06388a005c00b1035234e093823481a30344014486b8e4e04ac45d471781761a9c12b41218e2e048420f48039b321d0c6a947f79bb61d0c6b74719867e1c649e747df84661b1406d8020865b0cb447b47918c121fda301c57f245109e630182a710d6180c3c886f704f20f8409781dd0b82175c449848d12c2449400392791d6d1e464358603258621ac13c8603194a1cbc0ec83e1026a077405a8ca511a624742e188931006258420d87910fbe370c6e78db11213137c20590808fbf174c3ef8ced1b421b1434184eb07e11f7e35184e51dca3ee43418ce28f2337146a28ddb1b660ebc36ec6832261180e3ef827910d61b743c881d90c06329448447df922609e443586dd0f22366461c85d31dc617046cc85d7091a48442fd857f0f761f7c00386d727b6238c2d8801301de078c87a91b1119e04bc0918121061206d48978d52922709e443581d90b86329468d8723234232946c2857f1b1a1cbc6bd840b09be1d24840479183b21e443e2867b194a244c62f8dc31a860f143ec491392260e1c1e28c4d114e0a7c5fa491392261a8c0e3912b18351e463e28d970f2219ec6c24791994a346c1d785c312291b763c8891910d609e448d81d9194a1b74484c9090b7a071c62a4909838e2422489c913123b16f42df8db88f2321ac13c891d1b32336c0ec85c31872174c06d87911b0a3b8c8798c95046600842eb91a1091a1af42bf8923a24a1f523c8cca51a361c8c2e185bf1242456464a88e923420ef444385530afe36340da8d7b08161e4248ec91912370c6c435491984f221ac1638ca503b243cc48c81c70d62315430a8c1a923332942e18d971a3636141d78915a2621a0c4b08d7a91a71c8c3908d3890d7234c1f182a710d5234e0ec88d3122a071c62e491591a6074c0ec491383d634c236ec3c70db9243e1de91e2921307ac60d486b91a621ac484490da46a)) (q (ReplayFast.packedGroup 6 0x15d44d989450d6e2d8427086a3133d2516150804e90f7013c43d89b30bc245c44d981c90b9a15d44cb8399137209d44a2888a90f726cc2ba85e1130e1efc0e58bb90d4621ec4d283bd11762eca4c3c9b3039215d44cb839904ea25144c548cd8562013a377c04f09b613844c38bc48aeb15d402786ef0bba07140e79123119a0edc49a493b8d522fe2377c93b0aea1bbc0e28399039e2acc270942b26aa222a49dc5750732013c0e281cf224650ac9aa8ab3076e222c26d8abd0dae4cdc21685f925cd24461ed91ea8aeb07444e08997038a16dc02785e10aea30f4270891122e230fa2bac04f132e07144e089a118460d6c2ba85b7127624442f48c3f0b8e0f7c33a85890e6e26f4609493b809e136c49d8c329343228c87c89c3134230f24e1c2a5136927060e889c1038a265c2ba85b70bc226cc61e87c309c2080c1c785e89383074445181c5132e270487c89a1a4b626845f649c1838a265c02782ab187926d692d8bec930f1b844c349b38556013a4d3c88b17d9265e156804e930f03ac99b493b81d61b5c99b49298bba2332433c4e11115013e02789b509951dbe1499158864b2bbc45d8ae8850722ec56b404f809e0a0c4da83b7073226ec19289b926fe1bbc490893a864b07140e783b726fe24d2141c2830ede0c945c081c518091dbe1418bd1038a314a192c283064a132a2d5c3b10c01132e49481c9039e2d62192c3250506013c4d98bcf122e23d487c876305722db2192c04f050607144d98c51122e23d487c8c510ec60ae45f8428385060c944c38b8a864b0a0c4dd84cb0506013c1db85ab064a22ec5c144cb850607142d5832509c2172c4338be7132e222a192cb89038a3032141c4cb050616ac5f2804f076e22ec5ec42838b96132c2d58325073226e414186ef8bc2484c49643258b9616dc19284e1122e1b1447a88f911f643e43e988750bd21a8c8db876f0ddd0c961e885cb099616ac0278b611382136c01582b9134e238c3fd90f50f321e5c35e873712ee0c924e0c5ab0996219c35b8b750d52267e2f087b92181219e15c804e899716ac265856d009d21262db8875109231222b6c1c518ce0edc45d8c5a8997073c0e285ab09960e6449689c11565132e2e581c50b6e267c2d581c507a2172c02783b70bc21ee42b682b90d6e2fe443382330d520ec444588e31d763af426d90f503aa00ac79b8799059230bc35e83d509960e8a4cfc4e1133e245a141c4e10505270627086c50a9526ee4dd89bfa20a2a724ddc1c5039e2ad24dcca9b03922d324dac2bf009d26ce162804e8b570b0402743258bb610b49b493370bf20c92265c5db085a0a6c99b43258b56036419284ca935f13842718aee935b10b43a8829b853643b496d49a984664f4a17fd1ef05fd219e92d8bf8889718ac2258866934f496c5ba49999ef63d0a4cbc575169d261e0e28c0e84eb13842718aae809f013c13a81d112c3072c5ac47778b7e1dda13ac49704e90c1e93c898685f30c1c17c485f86ea217a3f3c3770fcd124e1ea8492848b156c12249538b8625823b5c0f3073119ce1ed867283ef0ea40fb47058c521c12319c35b0ed50d0631983408cb310e432c454787860f14602427584ea136c015804f0396074413a85e522462d3c2a383c316c6254c35e879911ea43e48a18b5a92a710b499b8c9f0bf2039414581ff12a5141e1e183c7078a303a202c3c3078a3032194c39915a90b861e183c719e5013e4cb8275009e136c015404f84ea448c2f385e50bc20b840e28c351802138461e8405187e0f442f084050f7a30fc21685db186e1c842838c230652304c3978361025626f486981791f7a1cdc27a868d013e1544027847e86530eec4d383bb0ea207fc0db832917d9101621684b50da610146119337193e03941458c1306a630da170c275224617942dc85e116fa2ec443d8b55079e06a44cc87bd177610b42ed85e117661c844d489ad171e1cbc8ac8ec911c61fec87a91f125921cdc35e933726d217e406c85ab05c204fc26549ad877626b44d3c0e501d209bc4d381b0935b0eec3a881ff036e2da4194c295065126a65cf87f10d520adc5b44999885a12d43698405173e4cdc64f81ff01ca2da4145899890f72ec42708bb8881f1a8ca1b440d881e103443d49a785a6037a399d25b190909d613a81d10396448c5ac8b4f0a8e2d8c2e5873316b5151e2db85db0bc212d45a9835908522d341de81ff019a06c45ad92730e4222eca2b8b610e6e1b4c2a392670bf1267e47d899b90ea49cc2f44991875246f24a9cb4d16a20d7c214c3ab0851152e1d8919884eb178413a9123096a0e3c2a581c5186a15d44458bed1283268415e8c3c8a9717843de838f0b722ec490b888b0bd22da445183bd019a0cdc87c81b11766049c39091b71c32113a194c5db0f321e5c35e8737193e037c0ad84fd1282152a13ad1231322266c0e28c3f0bc2448c4c8899b038a16e46118c0107920d6c2ba899f0f861b4c144837b1826254c8278e570e460b2c1d788e320220754419816d04ea0ca24cfcc35133e30f435189a1134b1adc86049a1877a22ec61b499f8da61f2485b8c9f20a614d41bd84d30bf20394145499b8b722ec45dd8b550b9a485c5d9888b0bd21c841d08b6911462e3c1de80cd066e43e40d888bb0f12049c5dc85170512386209dc3bb027606c24cccb8f0466) (q (ReplayFast.packedGroup 6 0x2a642e183bd036a049c215802b0d060cf2215c4ab04f22d6c2df87c6883320740e385c3128622f435185bf07564b1c47488870b860ef40da8127085600ac4cf8419155110ae255827912da2aa208bd44f0e82158c47b87d10e05016e341840b0ade12a4439887721ea21b444391f125921184232844f0e7e1ce435f805b0e4a10ac08b44ab925615e42cf85a10c3e17da238c1a90ba2156427b883e86830d043344099855a11c445e809917620fe65ac81c7154d026604c8b69154602ec27283b10d46170c35b925b131a44c471b88eb0bae1a0c35e887100561ddc8d084850af248fc74a8f4f099e16c43dd93fd0a760fe420f44198b7e103c475887111d2221c1d585c30816129470e8599016a06dc46f83bb024e163454f40998b7e103c47587d310e2208c474888707561a8c2e18419169a2a648e884e5017644c47ba84ab09524a240fb87750ee216645a880990c4a144220cc5bf081e23bc42988eb0fa623a444388e321ea1a8c2e181c7078a2a6c198912b1eea0d6454f802b15420eec95881db25d2049c55480ab0e4246b489a8ab104f2174c20c4471855a11c45e78bb116da2d6435283c50ec1238636281ae8ec344ac5c983bb03b62f2405a85bd0e424e9411982a9170111c615688e108e20aa45c44471855a244c4708b7d16d2496c471888d0b862d5461280eb23421eec2a9876107361b845da873709a61744211847092270ab43518913169a170c2df840f11d61f4c41188e9110e3dd4015892b16ba2d6c3909135024e237c95880b525122d42489c6a311c20f1461287bb0b7e103c2e188eb0fa623a444381eb1eea00ac4958913256226cc09380e7170625b45c2491385522de2470c2710b7e23845dc8b75080a1aa40f59437173623ac1dd88232622076a470c6a311c22da42e183b10b7e496c47488eb110e208c3e986691eea02d401581b711be24ac1dd81271766253489a8bb491c316fc20788eb10461a8c2e188e10352244a470c3ab07862d3433481eb016a23845a849138b8616fc20788eb0fa623a444383c30d46244c0f58f7516ca00ac958892b024e2dbc4b68b709227170c1d585bf081e23bc42991bd11d61f4c41188e9110e0f0c3348995016a093c0db88df0776049c7ba802b1256244c5ca896d8e4244d245ecf95155d211655881c716c50d065e38990855b21141568bcd06822ab445e82bb16e522f61578921170d21161a089b48f8f450c39091cb22691b0e4f391d48cff0f1452a434185860ab64cb82b3055903de2df86a30dce03dc3e342ad979a2f845b989ad055a2ab403c80bb09ca09c44b687930762229c9638e1d233244c41c5823711d223ac34186510cfe0e6c41188710d961cdc8e88777117a16641a088450d850ab64d682ad132d26b65b98be1170e2f343538997135a2f8c36285bf076226e24d6cb5f170e0f3c0d48b7307620f643c183b704662f8435385df258e238c47581d510460b2433483a3016a457c3fa812717aa2dcc1d892c711d61f4c47488870b7e1a9c3908f75226a2f0c4d68bda932f265c4da49b9835e2d7a4cbc2b5132e480c1548aac936b480c556499796be2f340d48b87176e2dcc1d48be1132e2f8c2e98d72932f2e1c5b98be1176e08cc1e183a9132e1f0ca1f85bf0be610a447188e903aa2e640f4834f2632221c16483bb061a0c3c1018bd5024e1c7c89a8bda883315e420c4241872a090497449b387764ac409980df036d269e2ac93fe81cf039c37092d088e311c45d949a585ca09524d0c5792681267e26e84e51549266e0ae890a8ec31b841cd91a101d61d824cbcbe1129e2eda4c9cb0909da359a4c3c7471379250605580d68d2b1a545734929854624a40e8899292530a8c15f84ca8ac3158449444078766101a49cc8e3221223a249ac40f12711b661b493728547074415143b586ce44b2151c1cf0aea07141da8935187215842e48bed0546269c92d84e111c630f444686d90512162461b87c907ba13dc39b92eb18451b6661c8c130ac2178436c87370e8e0ffc1ee8c22926b0714151894107664dfc49a483fa1d220fa4a2cbf911762fca4a0c575054625042e48561038a4dfc4a2898709c2307c4c5c24518b1261e2b089618b92222a4a2c5b717d225845fc4941838a076416283b712890ed60e283b5157607144a043b5838a0ed415d8935857e24d24b0c4e110d250424a2cc5f11763152466c3dd0b1115b61208910854707440e782a30ada233248bd221281604f2466c1c5157515b6151856d039e4d822b6c2a30aea09e40e781c50ac2172c2b693d71566238c44590f509c22b1c157935b137515b62db81c5039e15842e5856d0bd2138415d8ac690f71614867456d914243d49ad82a115690a8e46682a30ada21ea151c2bf119a15d42e585b7128a13844b08561038a17a445090f5122e300415189a692c3071461c4945838a30f249cd25b197124a63a086d8919b15d40e282c5187230fc15881c5119a23d487c82bd13691bbe1b286ee919b07149ad8c0090f7071461f46efa6b62ffa2bac04f0aea1bbc4b08bb08ddf07442ba804f132515d602789970995013e4949123125215d449c88cd0dde21ec02785e116c22d543e183ab1ab61af48cc49398aea21ec494804f16c62d542e585b705622d84270840f133623b2494c87b0aea013c4a2892916c20edc49c494590f6) (ReplayFast.packedGroup 6 0x2e641ca812f026a026c142c70f055a04420c3c2c3056a0aa41af8186817f08cc35280be830f4c541d38e1b07d237444268cf519621a941198284817f061c16d824f017d0b76204917a84a717141a04187a26e0b749e4825281130afc161808907ce0aa40c382c30f7e022415a85a726023aec170835d192e361c66e8d9d0be60eb492d823307a20cf2170d3010cc232b46c383ab19de0b8419982330d7f0a144264661a6020ebc2df878f11c623bc87a8853066633746cd8d9d259a30ea2f9cc970be6361a312c393225d0046008800d02d1061e15f82b5030d111e78f931f088e3c520c3c2c3260202240b585a7030e1f0c8ce906882c301dc0b0418785864c04044816b0b4e089c3e1837b1e72080c0c3887a8be7337411985f28b4f0ad416186b68aaf1324838455189ee22447bf454b8bb624bc2a844a7846607521f3c3e71a39118e2be856e8823026c88b437f86fe1f5a201c5df091a104425d43e783863072199c3e9237a0f1c68140eb8bbe03ac1994341819e1234231840286671b8419941f987520d020ebcf7f0ffe3b420c1c19f0a72069a044c05b0112313c0c181d7232e34ca0ebcd87078a07fc2d981ea8307371c6569301030637240fc8d6503ae0aa467741f9855232b46c38dc719de267404d83710c4a34ca0c1cd87078a4c040c18d6503f234cc6c383c507560d64997918a83f30d4470d8dba83af361c1e2823303ae34cc8908c9d0b6602d4486943683af0eac1a882850b4d060e6c383c5195a361c6e387c3287e34cc0b3c37102cd02260c18c3b030602246cd85d300b6075c6b9854a83af0ebc1d88d1d232e325a0c1c1f918c60ad40fc80890f261efc02d86b72602026c79c93010d6e03cc0eb88050fba060a0fcc2a90112016c0fc8d01056a4c042ab8cba83f30ad40fc42ad81d200a20fcc7930f7e1adc98083e703f2129c15643e78ba6026c1b8906907ce18941af8d73198d189664e81370bf305440cf454b8552337226ec3c7245903de05a8da88113016c07b82b5011109fe08594188113367435b917119ba02246aa83c9192e08cc1d885bf1b361a9c3e18ebb0f1e238c47581d510460b2c33481e51a39022664b8cdd1b3630ec1e783dd04660ec42df86a70f864ca43c785f30d7a238c475854b104a1f4c04d837109ba09fc3788f39011241a22b7c37721dd03de15a80f680d708c49f9806a81ef016c35b930101ee37743df8cbd1d7615bc1548d028adf0eac96388eb1046238c1e18233085219a44ca81d5016a0b6c64e8d4881ef45c407b8c6301ee32ec680930100b6155e0d48233078616fc1d48429286e17cc47188eb03aa208c16d8d2303ca351a07bd17126021adc07b805a83cb02d464e40f78f8603dc97184a727f60ab40f2943f18e1129e1bb9069094e0d6466844a786b2322c64e85bf046602d49dd8d68855b31fc9fd8429198d07e616c93fb03ca19fc63841e5874e46f442690f9258d03de04d8f3901e60dc4834835f01ed059e1669121026e0eec886816681ef0f7499481e50d7a188c07b81f9204200c40f8880f24a6060e04584dd218103de63f8cc70aae08cc26e85f3011600c493740998afa25ba03ac35f2379016e1568099094e224c02d85c3030624ac01592c317a22d645e78aa709d61a0c1f885f880b718942e18183125600ac02d802b07c207742e18127016a1984062807517ae0a8407b40758b7e102c171856f0e421a8c2278b611106221c87a88e923e247548ac873717562e6c48f890b00ea0a2a330c66117ae2dbc34183b12261198626f840b05c6271c3518b7487e31b141f8405b87c2049c0ee80b50a322abc47f8a991552267c351805a8c4b4b0c5588bd917ca077405a85c3030624ac01586a305c5104e2e7874124ea459429841839126060c13c8bc908260f840938b590c3f0f4c4bd441383064b0c5e842d18e460ebc1f240f7955203dc5c141838b8648fc2e181dd07c24b0c2eb82b304f2049c30f8047076e1adc97493fd015602b409e82d103061a8c2098b6083070fbc1fa92e107460be4187872b1cbe14cc31d87570305187e5f28bd90b7e1a8c390936d226917e61538b808b1b10b42fc892a895343dc76844a7857e0262209c5bf07a6513c14a88f516de0cdc4b643f989ee22a204cc2ad01320fe4254861f0b1a0c6c5dd85c31256001c5d88aa3175e137c1de81b5024e43c405a8b5507a6174c2df85d52342154c5d987490e42102c840844f0e5e220c44490f510e20c243cc84a7173e1af424284132249187e2c68b6915462ec42e1892b175e02ec9f08bb28b1b2ec418d8bbb0b1a187c13c462189ee198230fc5bf16aa170c1de83d3036a049c4988bb28b1b09e418d8bbb17622da45aa83d3052914ee205856f274e188214ac29524d90fe604c82ad09520fe42e191a12542154c42284cf0b7e170c3909143043e23a44758279110e21c4495802b081614342278599024e237c0da80b5077a188425386a909be2a6a10fc3c7043d133e5ad81c7155112a6161809888f71aa492d92d511d511861e181ea867b4ad44714099855a0cf404c44198af211ea19ec72d067a2ec440e8aa30b860ef40da812721e202d445e85bf0d4610640158bb305c716fc390933505c61e2220cc4ab234209e42a98bb309ee1c84398433d903a0fe440e88bd0832170c19e8942885749b447889a6867b)))) (q (q (ReplayFast.packedGroup 6 0xa8c15f83b3125a2aa445d84cb21e6220a3b0c51902c617848c691ab15421d1c2c28aa91fd61c8496e916b1fd10a2633b81cb0546448c00e8bb10ec214642f085851766157c39082890b121f2486983dd26191d865d983bb11762ee233bc2a30cee4dfc15186770b920afc5b083b3153213b45ad92b3114643e445d876316b243cc4394677a2462d5400e83bb16b22d6c45d8b610cee23345a9467788062d6a151c2a305820a8c0e781c512520afc2f0884521e6458443b8ab2854707440e29123003a0a8c61a44d7a5522d6217fc3b313050ae63c185df09ad0a0e62c876317e503263a39002811f185c8f3404f8ec2013c04782c504f1030695489290fba03045b88ba70b562f4a047c04f0ec21a5404781c9057e0762060c1c517bd023e62f8279011e313441c80c105722fd2047d2a904f1013e3b0869501920b0404786770392125c027837507320f3c0d483b3026e327405a828315ba08cc17f4283873221a414146778cee023e24b804f06ea023a33bc497009e327405a839907662514194c86912422b1a17fd25b07621aa440240df97d618045f940c98ec21a543d482ff03920324925939306ea0ecc09b808f165e2cdc19483b10c022c2416681590ced03260e4924b06ea023c59a832901830794434408f826204dc64e80c10192037c497808f033d0bfe3d4876110f615d42e6876107661a541cc8891038a07248b08a9b0b8a031c11981b505160bfc55885db091a10cc89287350d7a036401048af891a176c1349125086222a60f0869091230e642ba81c503922abc441c88315351ea63b086950f520afc44847cf8f9e1d8a448c39906ea0ecc9258bf1046604dc64e815f189602d4298886911d63144411939304a2314c0f4860123e6309a444c56b18b1220e8b08877816a21a23d4c7610d2a21dc3d4887ba55215d23d4c57507661a541cc91610b8a031c0da828b05fe20fc1e885db091a10cc89287350d7a03643b488f9105248c443942ff87661e0c1ec87b30bba1ea417f83f690ef15d495483990aea0ecc2f085c5036e02d4422886910e72d340e78ab290d308cc4868762908b484c56347a18b9617840e792130f422d6a41fcac9039e2d8a41cc2a316b9201647188eb03aa208c164932504b11d8636087d70d2a20143888839039609e48cb8c9d0ec22fd241cc2a303962d72388c7d70d82201441685b704f21a548cb8c9d192a363405a8710905b0a8c5da48058d821f5c62681cb1b091d8605a847a8d8320140e588050fae07242ba83bb026e06c4416883f077615d409b81b1224204c43b080b515a22c64a1293230d5215ac476884909b62dfc360482d877615d409b81b102621d8458b4805900a1f5c34a81d30b7220b204cc159013120b62ba83bb026e06c44168839107f03341cc4839877604dc0d880b502621d845608711156520b61dd8137036204c46258abf2286465c06f88ef17e2023c0ab8853033e0d3c4c848058fae30d42ba8695092a11ac8cb8c9d0afa30dc5f680b51866136c20589c6892b0e6424a8aba9007171401280cf1a5502a605480288fff15ac5f947dd92522d723ebc01d0fad142628489c68faf492c89147c78d8a22ba3dfc6a507622382126c53304991dae0988137193a1d8606480c101be24bc04792d28ea324a45da473991ee458c7bf469582ce2ff40e58cc103922b84162816717fa072c66081c915c24aa46618cc9198a0edc45d44e78ad211c224cc9af0d290c9609b8c9d02a2493a0b3c739064a059a238c5b90ec6139c4344325857e0ecc890924b026e1fd424c81c915ce2ba419282bb0e4215ac0e48ae70b9a16e4565932324b6222c47488ed09b6221c01584710ea209e224ccab5180a301c27188bb0ad651546068c0909321dac4458be68b470b346674263a242168c09b837507660f54166826323e517962af82788933172c9bf8c0e82cf1ce42dc87bf03a6072c1d58ab5193a465c92591210ec2301c4aa80b5018203245f38c050b3e30342b5872111d223ac47686a9110e21c4424853b0bca300c9d88647181213dc10f850d181e12643e481670c424b748b58ec68f7f16e460085cd03922b8c1dd8137036a44e40d8919719b2256c2cf8cd7018203246348f8b0e4214c444588e911da136c443802b08e2191c66d4761877604dc7148c071176301239fc33708e11ce639c8b79038a2ff239cc7390e7e0b144dd473f8e7226ec39f876117111dde706944e8ec30ecc9548b8311762e0239fc9bb255224a239cd123003a1ce449481cb169d1ce65be82a319ad1cce640925b1a691c6e2988d1885af1c6c16b47318e82200a396c74716251c9616087b88cc31ccc6a7464986b64dda2f9d0f316d116be093897a8a4f1a9449b442187a22aa4553829528aa2a6c15d8274881f16bc9ca440386b20d721f3d0f318f90d763a387c0868313b42718bce867b1d2c1b282eb200d0cce050842085df21a420742e18d7a48c205fc3ad079e02fa16dc7230ef6235446b888d21f2149a0c3c2cb075a21340c3882d05dd092e33788392845061e425884d03aa43e41254089857e0ad415482c3030e366c64b86a5187606a468e8cdd04660f3c16d88f501124b346ce408981120b0c24680cf0f06171467485df080600941a085b1025e1e4420f42db875e4f62156c3af21f219220c3c089030e033c1f3913919d2) (q (ReplayFast.packedGroup 6 0x120435e80b3091a16e455d85c5040e04bc0da8397067a1984235433d8b8e4f043434207986e123455d84ed0b72120435e8ee30b8a034c0f1820715a600ac34384e681673b8c2e29013036e02cc0978391072a00a40f1930a840f30dc338842f187222e41038589027e055419e8c22846b0a1416381cb050a074c5638ac10ec623ac411828503a603040e58ab707521ca411a80b5251108d6474882f1dc6171480981b70166049c0978393048608d4014834f041a2ae228bc72910ba472c28b4285a2720e54674812f1dc6033c38782850126200a141c0c10ec61e341418729183d1d661e983cf19bd13761d384dc8e2305dc85e46c189c61862339c12702f10f7e39383de8c170dc466643338abe0cca26ec35109b911ae276860a87bf0d54a11433386aa261a0f9c55503e5059e42e83c905961d620afc5550741030606085b50b6e057c0b3801d04ff09fc0e781c5158109fe5ad81c91551059e4948bc882bf4cbc060c3df02be448c0af80c105b20ac414440c182be00742ba892901822d345b08b5d0fba2d64270896082bf0ccc339815f193a09fc890415f81820ccc64e846b0ce6224492580b507760f7c060827502ce30d40af8c271896314429883590d4a07da0b3c0b505b2496c35488ed109213844378c3d08f6059a339c6c10ce6327405a91210b4216741998891249603041d8871118a6309c3008c4a8e230f7c06082d924b6238c87a928102ce013c23d90148d830ccc44883df01822fb41d580de8ce70ccc060867308d7154c23593a28ce70f7c199889124960eec060876b287609d447f85e90ce61b0461a8c53043e312a360c4e10d5209dc62c87f118cd19ce61c8c5f05463132308cc3503a62afa2d5c1d315650cce1999121193a168430883df0b5518461ef91210b4216749258c9d0666030416c86610b12172c308871100561b043398167224a0f4435e879911ea23e487c8829128e074c07e923117d919ce9258c9d002e4ff409b83bb0ce51b0616c887b0d811c4627484db157d0cce1ef82c707be21bc9258c9d002e4ff409b83bb07be03042c485cb0cc2184445283330ce70ddc33980a127cd198693e81d3127d18462f488a321f2251c0e98bed0e2230da2c4cc3f03a62b22196c32d06c914263a1877e89af135c9d043df87be0b6448640df81be2fea1efc2bf07bd12061d8848087bf04dc3fa80b524960ecc06082d9054e059c160832984ea0ca44348c5084eb2fe45f988bb17e1030616c85cd038a072c060850904ea0a245b483df0fae15d45d893bf10ce16245dc4275839614240e480c1193a44842d0861104ea09fe369827e84eb07242e681cb0182142464e91210b4218443eb876b261209d46498d9110ce360a13ac1cb0a1217843eb81c90b9a030464e91210b4218443e1876b0d6e224405a813707760b6433083b104ea21bc0b3886904ee14c4398d1651efd1c461d889b10bd1198664888bb193118463eb83bb16322c5c45d8b1f0b5721bc99c456fa3765102284c2d9121a0afc06093930b9a0724284813724962cf456b8b2f10ce154c2b786108a13492c09b87f5016a0724060939302ee0ecc20383b10f1e23ac411825705b208cc1538166880f2b5445d8adc87af4434108834484eb36146cb86a910ce13842848fba818303043eb81cb038a09d45b48bb117762ecc2ba83b1105a1c841f24275818209d41eb82c311221f5c0e586b70ed61cc43ad8407000236443528c92880f1adc1e985cd0e621d6c3cb800111ea43e4330891310b6365a1ebc0c104ea224489085a10b3a1f5c0e585cd05b2326c6c58d930f5225d46ac886711c6367c44692811efe013a13ac1370396072416c85e116322b4459083b10c021c8402b83e511c21c42011c57504ea008c13c40c1838a072416c85e112620a241eb87a1080e4aa42ba90470b0a03040b1875b24123fac0a58b67175a0a545d14407a6c22a6c55485ab15410f5e1eb8877080d24c615f82d90bc20a9c027851903920b0415381370fea492c99183b30f721adc0bb81911f3621cc7fd491382960cf2486c2a7051124160e48ade91c30eec1bb88e1009247ca47fc8a1114643d487c925b184e31341b28c5291e31a9462848e186ee0eec16680ed0ada083499f802886672294216857d06652336050819e917b263c6574673859a4434339489186d60c92441c0a1034921ee36b936890ef1ef415787b890df1784437917090e7327492593fd002e05a2422c56b19251f762ba855f0fb920e65ad855516b91ea664d89051b251e861e983cb17591a1e2e4943b01d609e2107c5c5041e0a2a290c5db091a25c226bc049061d108622290a28683437c85385211fe9081e103809500f50bbe343868b01c509d613a8341154d0a2602782890d2909be13781b085471384177428985460a2426b87a9058a1ea43d081c9079e4d84554897b024e477c21047a18a32411c2e48b6316b616e41e8926d09ee25ec39088f511f6049c19b90f910ea415428691b72566171424e8b5889af146482385e10b0a0a8c14487a907661ee426b82ff02c61d6c7f690d50296481a26bcb6316b62d843d088bb09ae2a623d4d123003a16e43b081cb17762ec45d9944f0e42515439fc8f50e7e23ea3b0cb630cef2d5410f8b5a85130a8c33b81c905120ecc1ec87a90f660fdc16283670ec11ea614486770392) (ReplayFast.packedGroup 6 0xe8409384e320aa171462844db80760cf406087210b6a0274256872f09da11ac2be856b216911ae13c93a30b9211aa256c3b7158e22ec55f9161054e02d44348ab4894b16d460f8ab709da22ec24092b3182e1af42e48339183511c67719161018e17fa04ec02b013a072401d82c101821cbc04e84e9007611c439384a5024e41543fa85c523fe1adc84090bd081623c2252c4e90ad21de41d04495874217142c98673036911c62748c1f0d061f3a04ec02b00760b0404e438f8fa224521c4c7370866152a04ec0c10e5e0cf42b5803b071e17341c491dd013a1adc4528710813b17342da91610fde02741d088e903b2221c273438f876e2adc1c78ac70b2622ec0bc8abf024e477a04ec47103e602740938411a3be2cd21c7c471158d0e262388b00870700440cf433d857e00ea12cd25b11c647840d5412d854e301a059c11902d100ee01d812d17da0cf416180b284931c9c2db87ef12720e82059c12d007602cc6488bed192617340608c77108a3264100c4e1074104b601d8389025a15ac139412d80760e24059838d025a00ac92d88e9110e238c35485b7018217843978273129a09641c182010afa06a42e681c921a6222c57a87bd0cbe12d41248056871b30d40e48b16871300ec05980c10bc20e341618388825b496c475887111da21d4354812d09b6222c2e68c36849316640d4925b11d621c4474882f11c61aa41d883cb06aa0b2c8fa860703aa141412484ac871b00ec05980c10bc20b0c68b87231b121adc3e186a50e5e439a125c72706aa092a1c4c6b70f861aa4397894d21cd08066098abb092a300439480bb09c60804242887a813b136c04e42739632072461b425984b209e492d88e9110e238c2db855509ee222c2718abb15ea06a4394865e84b317242e68c38813b1574445408b896a1ef201dc1cb007609cc01d808b17ea03045f4835f0e461fbc47487d104b200ac04e857d0ffe1e0433c941284b300ec0608be90fde23a43e8872306be15cc3c0868305862fe2045c03b01662fc42db80c117d217842af83330b522fac39b87410a4e2fea01dc1cb04b2022c01d80c103a62adc1af93d70852238c4778ab521ea20cc4298389071a2ae430587370eaa49a42c4438d875212ea1c4c1d3027e056455c83c1065e2154a1f85890e6e25a4563432182b2445a12cc1cb011600ec12c925b11d223b4417887501360e341c4835f0e4610a46038321005615f420881a111a630a2190c5b709b615cc2f485a9267a0c821c4c0c10e5e022c35480b307110e36060803b0116096492d88ef10a61aa41d480b302b21cbc1c484bb18510e262f0872105860e0e35b87c321cd0966045803b0182496c35488eb11da21c412c809b070600ac2be81a5069e10a430c438390ea04b460c42598116030492d88ef10a600ec0ac8c1107820d6419841ab915a496a096c4db0b6e102c49985950949022e06080b303961844154808a814b0e2425d408b8a8e16e40f58c168077072c06080b3071e171c9d185b90076306c1af85a908521cdc1cd8c088077074c2dc80c10bc200ec55b83330b5216ac55c403b816616e406085e100762584270808b014a0ccc2d485ab1851029626d802b013a030439785c903a616e41d484f705620e0c39086a903e6238c47488eb110e1f44411850d0cbe127c1c68df908f6096405294231cc60dc45ff408b8e5e1adc3e18c590e421b7a01dc72f0b92074c2dc816b18320e0c390888b09ee238c47484db110e00ac1fc865f0a1a027401d81ab1bf204b43f9808a8c8f4cf455a461985521a522e3cc17189a4e8c2dc85e1066616a461385ab8e6e149e1ee83fe89770f04a29438f839650ec05980c10bc216e43de872f27460e3c2f484bb0706238c47490f5110e149c62d89ab18a9149e35487211d8e439c4b18ba10eae43ac32f84f71836195c1af89028977312c60b8c4d004e314a1c7c8a321f20e0e92d911f127a305a059c285016609cc5f6833d83922b42139c1cb0b5502ce14280c101660cf41c181c9163207242dc8af5075a17342468ee30b8a1784394885d11c623a44768833110e21d4397856b25660e3c06384bb09ce02849b4868d04e6191a273c5db091a1714003802b278216c406984f5012210cc286843908a23c6a25dc48d04f20f943378b2100ae4ce407688b8871f171480984bb024e102428b4383867a30dc19e80c1050a02cc55d8c131dc61234394885d11da21d427380c70cc21cbc1c180a10d1a0e3c13c8647067209ce21684fb0da21b3c139438f81421ca42dc85e10b9218640828f3d05564ce43de4383891a178401584e9256642d41c7858126720e0c99944e78b7212342e290130976049c20486610a2d0cf605982850182072c0e98ab70b720aac2308ab4846b04bc014420784862172059c2850b8a03042f08235016606a40e48b1f15ea0eb42dc876311c623ac411820715c60f3c11987bf132a075459082c905960b7c15c805709ea2c641b88f5d02f2155413c4207850a08d405981c9163e1a942dc80c115ea0eb41038b1903922c7c3b188e9110e16e42e685c50bc21ca4273802b067209e42aa84f70a22049c0da83910f864ca41688b20840f1af437081af164102ce11a82850b8a03046098abb187a02cc600852710d2162405a82b9202613d461b81270cc205e2059c235187a0a1455d84ed0b72))) (q (ReplayFast.packedGroup 6 0x57c59e8b3f1ae62ba2139c037053e0e8401b839904f243cc24d83b9039217242dc8c3504e61184271855507a2057c2f48c131142327489090f50b3a16844158768893700dc87983a1073209e42dc802316422c6458b8ae307a22aec0d48913160a12ec24d44db90ba1ca449c44bba4da1c8439f449b874200dc1cc8279163213dc2aa90f3162e0ef42e485b902be17a457a88a1114604dc64e884121f20c4405a871f275210c624d8788877307240118c3e871b123490e42a38dae0a8a15ec13706d647cc02489108547176c35d80ef04d217142468977278210c42d880d309f622a2060c6bd013312342ed8977286a22ba027c1810046072455840238046026406082a501320964011804f058a4b5a011c09900460074066402381320304011839904f243cc15e85c90396074c3088ac71582155415142bd818243cc1dc82bd04e622ec1c6409989760e8404c84db039607445a844db89760e8404c8023182607145c744bb8132008c25d8af50392304a25dc1cb03a62ada05fc1e307361b8405f415f8b92057a256c25316b90cce1298ce8849309240f98bb4857b2c7c0e48c3c8403047409e40eb8aea0e6401b409981321b6c39b818102d6008c2f0912322720e441ff4099804603ac10090f30132448a100c023074203ac1cc827905b20ebc10081d30bca072c2dc85a906661cdc01185e10a4e2ae2100d0f307420e6413c85c90b724c244a6878d11c623a4476888710ea17a4139838d09ee138c32f81a9157503ae25680cd057a03ac0e580230b7200dc10042bd804600dc25680cd0f0633a415e825317690af60668037057912b601b80232245129e150803680470a9c01181812552129c011816b04b2073c49344a78046073c0c085c50fde23a444381c5057213d443544a584ee098c58040238566008a24cc127065d008e01b937f062e26fc01b831700462d345b08a9910d2248405a91610995008e01b83170b7217340e48a9b125a1d8c43488ed016a21d48b0802304fd0c5e95480cc817f02fc18b44958b92172c5ef447189da138c628446b86de4bfa0d5c40b0355118623081cb03922b8a230cab503a6300221fc7410e8e356219cc40b00550b161628339082303340e281d1255200746094339858a091406681c503a24aa461b42c5819a0b1495480cd074200745a881cb171d09261248b5a858b033495480cd07420af6674812703e62d6c0668ce9024e0e840f9824983962eca100cb4f08c22d52066c2bf013302642f082c322e20e840c0820103962ec41618bb90672173412c8b8f019a2da42af8866813308040c083a103962ec419c8bbb0b6e092404c8bb884930e840c0820103962eec10083d3074206045d88339052a0af45b440cd874203341de81b11766049c0f942018742060412483b716b22d6c10082b111762d82100c3a1030215d45ae85c910722d6c5ac8407058a08045b04249874206042ba8b5916ba2d5441c85c904920ac41518b6084930e840c08b590aea2d745ad8839080e096427b85c90bc2161439787231d420922203c25916a10ff63e8934287f31c8432743a1856a00da1cfc3ab23810cf62de8516865b1d2c19640278ab2009a151c5bf05450ce62ba8750865f16f41fc42d78b7a47d205fc18b017d0abe1d384ba851b04dc47042898b9e36aa03ac3a700e90a0e1e2875881d303a463542758d2a331a12cc2d90511013e16c804e8487048c16b418182d624a2028c43f00a102c62ed80b0825b177c14640bf873e1c6204ec3a70485026627082828127024c8838028807706040004037806e00ec5f9833d03922b5a01dc09d0ad60cf401d83b7013200dc2f080bf039204b41d787b9120a18040c88ace825b101c2e281b50572049c4bf40df8afa220a05fc33d013200dc06081c91599026601d80bf26fe00dc01d80bf01822fa41d782c515662174476887511c643d41db8bfb01be172c0c892b3055e1c042748be717de4d6c04c8bf4817f00dc0608be900762fe41db80bf156613b43ff849504e902fe01d8037076e4aa413a4037813a02fc01d8037067a03040e48c190b7231641d684ed08d61a9487e87cf025a1af4341892118860ce462540bf807600dc19e80c115822bec05f82590b72456447190f5075a06a41e982d1065e47c413c8b0b0e6e05641b783d5068e0abc16484a715d102fe19e8037158206a40608afb00762cf439791dd0d4a0de41538ae910d202fc05a906522c21ada141c5cd0abe1dda12cd37f167d0276160803a806f00ec16082830392030414185cd035200ec1db809d067a178412c857d074215ac01b945f0b8a3b8c8b081b5018e0de409785fe806f1ca439783b71d46434c86587b90d6e17742e29161036a12cc093897f006d0e8604e80c100760cf414181a90b9a09642be872f076e1784580856b23ba22ec3528ea321a62be486587b90b8a45843c884b30bba031c9e0809307f909661db82790bca104412c81f30742049c82a87f50b8a02d443482a7093110462da8b01273a22ec4748af9110e171477b83f882ab0edc2e28ee322c206d4063812f0052055463c82b884b316d42aa84f703e60e84093825908210ca659b913315cd0a0e01d83b7013a16d419e80c10e5e0ec4390828311da21d425284ad09b6222427382790afa0de405082a703463cac606847101fe0ca2273c5c903e6) (q (ReplayFast.packedGroup 6 0x16f416c894d0e5e0c6c0e780db0a3201fc3ad843f1f3e024c7b081032185073e1688cde80ff002c029814703020b644a6831b050613dc2e885c301b60dc40e78c250b7a06a4383885d11c623a43fd8841110e06fc242813f0972102403f41cf8b86036c42e88e30ff643d40e78393072207b44c44181963216f4168831b1641051e029800b21e6051c6c185bf05a20c6c6c9414783a2014e00582c100a5024e90f80671e760414861408f958a008c59d8b490b7a0f9203fc5150b4a1432029c02318760ebc39180531b3a0f942de8d8e80a7008c61d80531b1e008c58e872319ba325c11992cf1b0e17141e780db0ba206a42de855903ae35541ee807f0ffa209c0df827d027e07f40e585c5036a0e4c31283430e6e0d3c2b7407f8ab216f427b82330e460ebc4108337055a1f2c2f791350a1a1a7c16f848508122ef412840538046002c6c783bd03962492005c08f0016014c60083e10396301a029c00b011e074c1f092c3024e06040a383e1024e4b0c029809307a601fc637926d229a0bc203fc4f700fd0606682861f19ed051e879809387c2049c96183af00a6024c1218cea80a7055467c400b8302023c005805307c24b0c09381f3028e0f8409392c30492173c899815511ea178c5f9424982aa316a0a3c3e1024e4b0c0a381f398ce31641e8897a828f43cc1f08127075e051c2e783d11ae625ec625414787c2049c1d7815503e5014e0058181011e0ebc61e802117da014c61f85cf028e35cc61a40538466176439192cf279630d405a8ee30c061f52010c5c3077a06d40e58c368017060404781d3258607741e780db0ba2002c02980931baa32cc1198295004236f435e85d725f501fe428817880a7002c1f0812f024e077405a92c30492034c029815500fe32d41198723279509261f0812701b617440d483af02aa07cc3628d73004232a41c586ae80174b0c1d790f30016024c6ea8dbd04871c8c11cc5bf07c9024e0e583e0801706cc02981dd018a43cc1f0812f026a049c05a80db0ba20ebc0aa81f30d8a35cc3cd800b1ac615fc1b7809283e74b0c6df91310d06254c6d741df8d4a1a8c64841d38302023c16383af21e607446c88d8322621a0c4a98d7883a3170c1de81cf836a072e09381548303023c0c08abb156a2b1c9618ac11592173c46e91328303023c0c08ae307c24b0c57481270c3e2bc20c0c08f030207741f092c3016a049c2e881cb21e60ebc0aa8b3d167e183456b41cb875e055459e8b3f1ae62cba0c0c08f163216f458f85c322b2055447581271046237c0da80b5077a2b44119889a811f008c16c8723011e33746808aed19ea1cbc0aa812720aa171467782b309ca1a8c35b90bc811f008c0c081f50f86023c62b8155024e41542e28c4f056624845fb408f804607d403c80db011d055627b855902f1023e3e185fd07b20acc1db82d90a3205540e585c522c20ae482a8243025e0e8c047841e8397008c16c87c30e5e0edc3919301038a1adc47188e91f2e1fec44392e726463b442d987f51ad2049c89a415587b214641b7815500460dbc1e785d103520b6439783b70e460ebc98081c50d6e238c47490651f2e1fec412882f110e4b9c99181bf0b661fd47ad813f024e0e141799135049e32c20e4c559065d0716011915910ba16fc6dd418180460ebc58e8b3b09ee21742ac88eb02f2208c09387f520aa02d42e282b3260219a456d415f80421af424689530bae248a0a3d0f30f261b540118c3b163a337464b87df1b3501fe4a9800b81b61b143cd80db07a6173c96686c511f223ec010802b0fda20a43e9880103be08e4275810705021bd40df807f2492051c00540cd96ae43cc163404f81b6075a01bc02303ea2c72011c037019a44e41cb8ce902be008c02781d1039612b20afc2c5006f008c02781d103a6072c54c4023809e074c1d08037073207640e58023159203ae10f8ac0809f013c153815f2246033407581c5003a304c674812722720e5c0c08253187106060af81f304e503ae0af9123019a00745c78ce9024e44e41cb82530491013e131815f009e06042e29055076e21e418b825905ba0714011883f039e158455b404f809e171482a83b710f20c5c12c848d01d6072413c40eb809e171418b9055024e03ac0f9827e85bb09e424681c98bb604f44bc85252781013e18b804f01d7096420381c9153d013e02784cb004603ac24a82790b721b042dc82d11531013e011804f16c5098e0af82592246098c2088b8e84c7057c89180cd19d2049c2e280cf04c6179c139815f2246033416e833c84c7057c12c826284e72ecc0e28c3684c7008c2f087bd0e461cbc862415f84e6129c01b90f304e60ca40e4815f057611c20afc1c9006e43cc1d0839904f217242dc80230772314c625855502be17a460b88a104c6126a1dcc1c9006e008c2308c5b180e23cc48e4329806e09cc1dc82bb0651126e87a86ee865300dc87983a1073209e42e480231302126c59a8abf06522cbc48988f5132643e4131885d15f1126e01b90f300460e844c085e7073209e42e485b909c22cf456384f70352244c26d84a4877300dc13982bb006e43cc1d0839904f217242dc802307722cd419487ad165d0ee601b83a1073209e42e4802307721a542308b3d167e1a8c7724461806e0e841cc945504f10ee61d08037073209e42e48023075e) (ReplayFast.packedGroup 6 0x71c5f980d782aa1564093861303e5025e027800b012e30f41d785d90f06170c28c8d91049212142d880ed040a0dc4989841e812f002c8b78723075e072c02785c300161cbc04b8c3702aa1564298812711d6237c0da8823016a0e4c1de8bed0d4a26940f940978e460ebc0e5804f00161cbc05f813f05e2238c47587fb10461a942e885d90f06002c2e1851901da08141b89313083e16c42428249012e0e4c1ca81bf070e1c5c33d8d82812f170c0ed81b5015a04d406b809709660faa124c5d1035216f4310413f8e46170c6498155024e04fc0da41f387b608141b8834320b20654782810520a104fe1c985590ba2002c1ed820506e20d0c1a2813f0e6e49d444688d512a61c0c01541cb809e06cc0f981cb158e2acc1af82438e460bc4352809d83ee342404e41cb809e06cc0f983c50396146c8ed85530e6e090c1af943f0f822cf2121cad70b7a16a20e5c04f036607cc12183c50ba20e9c005851906be50fc12485c3036a072c59e42438ba20e9c005851906be090c124c39507260f140df87fb221d090e2e181b503962b5a0dfc3db040a0dc49898343068a04fc3409145037d07ce00583db163e2aec56882f10ba2238c446820506e207cc1c9834506861cdc09f9275163107ce2e181b503962c620d9c04f001602fe28c83bd0366243c4b28019017d013e00582a70046090c00582a7009d06463a083d324bd03361d783e921b216440c3408f8d5202ec0fb925a809f013c04780cd00461f0c0fa8b47158a0f14a1f90f315b5033601187c303ea2d1c599894f11c643d4011800b22e23c1c9368b48811f006c027c2ab0015006e3e180368017002c0478ca50036013c1f092c317fa3314093861f1995013e005808f194a006c6608ae1038e2ff200dc08f194a002c06683e12586049c0f983e1024e4b0c652801b009e0f44936897b11f63064685880101b63b4200dc3e1024e077405a92c3076e32940c887b704920f44936897b11f2306469e882901b61b9c00d83e71a5d092669f8d4b0ab21c842de832f1352221c64188e921e61e243518d3683e72adc5818afb079e25ea027cc211a7e013c68940cd811e329400580cd03e6092412cc1c71842087c60c42498b8632946098d21079e49b447a90f9049231dc9ce8d1884930ef40da85af1a3107ce0478ca500162bd40ebcb03043e2bea066c08f194a002c0eb80cd03e609245ab82c68493071c60b892117d107ce2e18ca5077a06d409381c7183207b62ac8181228503360eb808f194a002c0f680cd1a2d07b665281ed124231da0f6c5bf194a170c1de81b5129a346409392a1226a347c44386a311d21e220ebc08f0bb232940058af50756075c56681ed15f22d5c771860316022bdc35286830faa02d46918821118e20f437841ed811e329400583ab03ae2b342df847b24b602d447488df110e049c8ee913515f5075e0478ca50016170c1de90f3036a2be48ee8afb024e16fc3c681cf8ab206068e5832e811f008c005808f04ea2bb4605802319ea1c842ac91210b66492c6778c9d016a06a42e881c719ba060466881d70aa23dfc07e888f275243e4218418186ea04dc1dd82cd23e60f541eb413980462c740e78b3a811f008c09c9381011e06046e98b3b18ae35a493680db09510606011800b011e06040f68375026e146409c824900f20aec43981f310bd09260118ac5161e2d2439c91d483db008c0f68d3a830309840e88180811f04e41318023001609241dd8137059a0c4412c80230e3e002c1248139270216f413983ab2692238c87a808f038e49b4632408f8046023a139c00b0fce074a131c3b70e4a064209cc023001604e41308d3b1676492c6dd8921056632c2130c02304b3093c12881c718ad09460118b3a849f008c6c742498046090e0a38d1c82bf008c69d4139801614640af813903da04dc0e888730302217c1ba81f3919a16020f6c02315fe343c0278c1c8273057c3c1800b03da074c1db846b0f6607cc92582cd0926327409c894083e7008c63f8aff0992351c119892127964e6c69941ed828e0eec09b82cd235a0dac812861723ce32720e9c023192e2c7468e82330e424c9a0afc00b02be0744159818083a3008c0e781c7185a4c3c1ae41cf8046100c587415f8046073c0af82b31a39073e16687e68303008c61d8b1d009e35520afc3bd028e04dc64e82e906d609848f9414780460cec57f4093852a360a03ac0231aca2484645405390ba2cea010c7bb0e5e2534875400b80a6002c010850706be190470d8c5a80a7002c0e3800b0042141c1af87230ba20ebc029802707ca513c2df88fd165e214c8798ae913222b5a029c35f1c362cfa010c0210636014c010800b12a60d7c391809318b2301c62180750ac6206a049c35f0e4618548a185590786101447483fd1805014e02981c70015014e029800b156a0f0c30a8ac080a7008418d800b0042254c1e2872306be185459e8b250ac61a0c3c087d115d2213c03a40218046002c98a802106be386c62b40218016071c01183e316760d7c12587c10b562c3a005c02100a6224c005407f8e821cb2010c053001601fc55d8c010e4600845f68233259e30d45ab8c3f07a249b447a90f910ba30da010c07f0042014a03fc00b00a6051c0c085d105b2253403f8cd91926036c11992cf1b062d5c771815f1b2501fe00580530302))))) (q (q (q (ReplayFast.packedGroup 6 0x8c6a385c303fe320469e939d0e4216f447488870136092c6a18403226a344409383710bf2237a125c0231dce351a121cd1f03862e6a0ebcd1f038e2c020e8c7bb07c21ee20dfc5c3224201120d6c5790985068e8f787ae83431e143c380e2833303cc052802106ee1f9c09b8279059e32744878296832b131c19a414f8b864ac208fc023023d0496011942d1a91047ea1c8c7e819b1c8c3908c1881630bb45f5405780ae022e4c2905b20be1db486d40578e3e21fc82d90c90ee64182022c02104f2321c01bc0450456011401b8057004619e439784c91e7a00ac0458aff03ae014c59d838f11d1022e01184c90e5e1d7202bc0450e121f0a01bc057008a0294346802303ea075c01b4057808a1a343e14045808a089c011805701160114052872f09920d3c1b88f3d21ba033422e90c480af008c0458045069e029439784c906e2033412180a5008a0d3c01082790f7a0dc409287c30336015c80982ab275d015e011855309921ef42ee87c300ae19d439b80b1038e2fdc0478c4e8163008c64b8d8f0b7a15ba02bc057028d022e050808b008a008c264872f069e0dc479e875d0249022e0508045069e008413c87bd0afa022c3e1811f0bba02c433a8545090502c601082790f7a1f0c36980b0828f008c64b8d8712423372092c02315fe2c7459d92ed1c35047e011802104f215f40d08127037e047c0a381c718ae0b5c616411f804634746c782d71aa9022e1b880458046047c0458045004209e439784c9041a43749fd81d102b204940a7877521a5053e29a90af08864312092c023041a4fec10c8348823f0284045c04500461324397820d1e7a1d740eb40458046008413c87bd01160284052872f0992011425a93fb019a417c82c845920a103860ac896a808b008413c87bd0bba022c05080a50332065407080450836171480984b101220492070c023032a132439787bd0f86088c07093fb035a0332070cf5d129625ac16a86f90d9a19340a7408b804603840108279014a1cbc264808b27f60334782905f08ba4142070c023004209e43de87c30dca4864052816b086e15f40d281a3034e055c0ac813500524fec39784c91e0a417c070905b1e9a1e7c08f92b68487090c1258f3108b23c8a125c45f08b642ea121cf2b218e117485a40cd804635f46518d291abe4bb406642398046325c58e8d8f1afa4f846c34125824a034a106c0230e5e155a01bc023006e07d457f8adb158a2d1c1e28723247903860709253116e416c3ce906b0ca220647d490090f9a40fa0ebc02315fe0d7c58e41d1804635f41af8d2882a704bc0a981a08397008c57f8179167507167f881bb1f25029615980a4837f008c57f8b0f05ae2cea029c02300a62bfa052c0a50367170c09cc0211dce09e2052c29f014a04e48798057838e015a09cc0231a3a43cc0e288e321ea363c6c380a5022e1cbc264890f004209e461d81390f7a367496486bd0162128c6be41398046363c6c386d3016235f420d8908814b008c57f802315da2c741e186151675015e0119315183a1f646274027874e0292010c0270017008c0d98021194a002c09c924b051a06fc0e3824f1b0e325c02b87210e62498a0dfc0231876074462b413980423294005828d027106ce0108ca50776002c11d82bd02720a9408bc0230a2503b64bd8d3c81af156404bc1812739013e5818ab70c3e2bea010c00b054e008404b80d7009e096401081d6809f013c33d800a81af013c04b90f300160084609923b0cf634841e9926d11ea43e438d40978042013c00580970f8a035c076811718420f1c5f48295182d045e1e281c716062be414a8acc81db035c005804f012e1f140108d1718ee348414a83d31825025e06b8021012e03b408b8165038e2fa460b8c19182a06ae05d82e2822f059457c8b0115ee253c87d8f7481db48ec57a8d171a3e1b7468a40d7812e008402785c3077a06d409381b301ae045c0e38c21182e30640768c14822f2c0c57c8af715f603b61e3840b0b7610aa06bcd171a42304c68a8d19081616ec1e9842a817f16f40d5409792a6013a010c021004f0a9c005402180160aac0108097017e009c06b84dd01da316a06bc6411861009e1af80270496257c06b40278ba2071c58980271615008605f8097087e14643ad8020817f013c04b8117001606fc0e580bf0e460d7c6148bf303e70f0406641cb8b86100c0aa914304ee049c47588df036a208c05a83bd25122faa0dfc1bf038e0f14391835f16162cf4337923d106a2b5c87c90f328222cba0dfc3c50c29045e0278097129a045c61b83af0a6223a43e883df1845045e00581171b22354405f866f1926178c41a4117875e002c0aa85590b7a14c4125812711d609dc46f8823017e02d464286a504aa0b9499e856e81db0f7c84782ae812f03b404b872f0f760d7c391890281db013c04b872f0f7625341d785c3001606fc0768c3f187a30dc5f6874102aa15642de85310d4a15bc09388eb28ba237c411858281db03b46c88d9f0b7a0b42076c0ed022e252401540ed8b8606fc64d8d930d4a055487381270d6e03b41b888df036a034c1c9820c837f0ebc1de90f3036a049c0aa8c371b2608e46c1413f8e4e1564869819b20e1035e0e38b3e812f025c0e5804f0e5e002c2e1835f0e4602fc09f81c701ae316209fc35f0486002c391835f0b86) (ReplayFast.packedGroup 6 0xbae27e813c85b71ed4101425d83862c7a11fc0ed07ae08fc0e182da847f0bac5a585d301da0f5c11f8b110b8644845578863167908fe0768b1f06ce08fc1d982cd061e0bfc17e88f521f2097456e939d16790bf61758b4b01da0ecc8ea91f116221cdc1668367273e247a11fcb1f05d62d2c07683d7060e08fc8f887370e862c44485815d0b86077414580ab092624ac003423f91ea43e407683b305d62d2c2e983d70b8644841f081dd155e04cc18282fd167a14cc431939d16222b741ea82a1047e034412f86e325fa5082183c2eb16960f4c1eb81d907c2049c4bd8b3c85d70bac58f92c307ad0bae1eb80ed234e0b6e6528aae851f0d6c147429f8b9e1d042b382da852f1c842de9456851f1d0c1e687210c920a2617d837f11a9090e0a1944f05d60a220afc0ed09f2057a0d5c3b1260d00ee15382c105660afc0d5840503ea0fbc1fa83f307fa101401d80b50176458414f403b87fa10140fa82830d4a17f41f581c107ce00841c282970b7a4e7439093a511d608c43e983a31196090c050857d1ff20c840d381530e2a04dc48088e50d6e00ea0d7c48d0bae234418384d4835706ac15382b3035e4b0c0ee83e10b860edc15f82c1184a0fbc1fa91a10bae31d402385c307ca1234892851f1ef64a442a0928b051e107a1f2cbe70ba60f4c565846125d231b405684e50fca44920d7c1af18490bbe973890100e6004a0d9c5670a1d06be3da83b103561a9415f82a703662ba457885bd0e4211ac2e08ab5035e0f9417786bd03b2001c0099211091a0cd2235d39d11d61f4c39085bd15e20ec43528ae71eea2b9455a82ef835e0f9435e858d03b106ce17782a705660afc0d583f308d606cc02d446b8762077499185c325d202b423581c1180911ae2eb86b51c6d0e1e30b91e710850bbe1f987b507ea0fbc0d582a7070e0afc2e0848d2422175c1f987b507ea0fbc15982c1054e107c3c2878705de0a3c0098467224a45f2147c04922ae3dec1479291238e08ba20fc5c1125612342eb85b108d6455c93c8691083e47bc09183a288d74844009929d00e6119c90f917c870f0ec4352838719c233e446588c5118e43d441090f90f1e1e2c178858b0e3e331418485a309ad0e1e352939d11d61f4c465802a83570afc15982c1054e31cc577849b0bae0e1c67e858d19ce001c67b81ab0b821234009929d278201cc48041ab98e633c423581aa870f12bc68285cf070e1d0467892110026154c2118cf709ee4e748b28522894717049484387914e0e1c14a449b85820a9c15992c3181a341435e8c73259223d487c939d19ed11ae2308c730d5233c2230c6a50d4631b21ffc8bd0d4a1aa46e543998d461a945f842ed9276314216ec143028a30ba165c2dd054a09442de80a5058e0b7c1d7840705960bcc1e581a927da09649bf83d705e2238c15381d50466101216ec2df080e0d4c12842d785261e22081cecf02063c82146c3d70d460ee2035c8e3104a01aa0e9c18905da0d7c16e80370307007402d403783120b5c01b828d069e118423582d907fe0ef40cc8021026e093c9258c9d224209e40e980b50b3a045c13f86750306028411c428d851a0e641ffc359080e071c1944399831200dc16bd203054900de01b834f042b0b340108137077609e48f9910d02b20d2410a819e851b098c1de818905da0a341cc8199055e0c5c12783b1283a14c2146c18905da0ef40228199051a093c16c81d304fd06261b1818924020ef20c4c2c307fe1ef41b1836105ae05ac0c28189003a0ad423886b7219e142c79c43ff82d611841b1836105ae0f74900849b07fe1f0c99487c304060d742b382e302d61614127872121a60ad41dd82af235a1a9434d93d1219d0ffe0b58461268a0d8c0b5846107ba0d741ff8737094a238c25182b7055d129618b81430ba2223493a824e89474e74127449b86c60ef224ac023090b0eac8c540ed81da307a011c02326290226011808880b7008c02d4079804601e2136c02304d907d601181f48907008c264447180464c02235c02327f511860119356887f008c976443180464b8a215c02316bd10460118b72880f008c587440580462bb21fec02318e10fae0118c0a87cf008c5c343df804613ba1edc023150d0f5e0118b46877b008c58e43b980462cca1d3c02309e50e860118cd08733008c6aa4395804636ea1c7c02318ad0e2e0118bd4870b008c67a435d8046365219dc0231bad0cde0118c4e8653008c6164317804630ea188c02318c50bce0118ac485db008c5db42e58046361a171c0231b350b7e0118afe85bb008c5cc42d78046347216ac02317b50b460118be2859f008c5f042c780462b6a162c02319150af60118bf68577008c65642af8046325a156c02319750aae0118cb0854b008c556429f804633ba14bc02319f50a0e0118d0084ff008c66e427d8046371a13ac0231ba109ce0118d7084c7008c6ce42618046377212cc0231691090e0118ce481db090c5cd80ed004630946a342438046351c0e18d1f2586352c1e981c116024aa469a825919021ccc471829521ea350c12191f084b3008c6a3881d014a2c040e08b9a8487008c39b8d4703ba0f8402387431a220f54121857b04970db448b424380461d4c6a341d780ae08ac0d240ed8046351c2e18c1f03ae1ed41f08ee71a96049c6a183d301d9075e12181d71a3e)) (q (ReplayFast.packedGroup 6 0xa9409881372242492c64e859f07721aa4163936f018a03442a4855307120a5a0e5c0c902d6153a064c25105e6101c06482a502820f2c0b3873702521d1c13c84010d7a06a401d82b3058e0ec49ce823311c607544128502819304a406487b3080e0bcc1e581a900a60eec1598375026e492c12882c70076327414683b1273a08cc05a8804819304a402980c9054a0dd497f40c981921cdc20382f30796050412881678ae2083a064c12907b2101c029862d0b3a177489081d904da058c064412984b2059c1288129080e0c2447a90f9273a0ab20b3c2590252101c1de8167061104a62e982f280a7014c022854e81c302d40fc405382520b7c16582510e4e014c12c80e1054a15c417983d306c2174c92f873703960ab615982c683970f5417983ad06da00ec2e981a90d8a4b3435788f91052268a070c0530dca1ee41564053839609e412882f305960b7c4a5875500a61af4471882505c60a94052836f01c20b1c01d81fd079e3b6a171c3d506c2505c1b689a30075072e16f8251004213dc2ac82a50256072a0c8c5d1032102ee05d82a707d502ee15e82bf04660e3c17980bb059f0ec435285bd257d02ee05a916101750ab6a2182ca84bb0f3412e4289800e48442c382838baa0f541db887907c2171424683fd2782163c175890106ce4bf213ac2f10e462362139c48d0bae1b841cd801309aa03bc8d8426f8ada50a2130c5fb00b509761ad87430c92497c46b858b26f908e62a19444841f0d6c39082890ef508362b88b18803f007c1dd820f27fa09ba0c3c3051fed060e010827882cf059c47a41818e4603b20b3d0f9228609420a3c3271ec904a616080dc822f0b0c06e40bb81760cda06ec12901ba09cc08b83e7059d04a608b82cf047203b40948057022e0b3c12e83108253484c08bc14706f204a408b80568253051c1068275030604a414182e301ba2ea4139412982ce05ac188818305c61f0c09481811ab60cea0b3c1670dc206020b3c283028e083406e8273028e0d3c391837905c60c440d481670792061c4c8420d86ee03b20c0c27100760c4413080dd04e60b8c3618274828f051c02b818105520a0a0c0c0dd04e6060c17183c1028e015c044831103520eec00e81808307060c0a3c1170076051c045892105660ab20a3c117007603cc18881a92496051a0b3c2b50559051e07683af01ba09cc052827502ce0ab206ec20d00ae01e418380ed041a015c90980a5055a0eb40228147007608cc18883cf01b6008413c81a901b90c1e10680572426051c10a420d857e051c17187c30622070c1678149064a0cec076820306be083212ed2a902a903767ae894b05921af406e4147828e0dc41674147828e08e612e82e2828f0d9c1b780892426015a005c3bd060e0664183800b06ba0ef41fc80b50b8a006c2d0814710f608e21b5c36b04290c1e90183bc860b0c141bf830707ae3c5a206c60909e10ff62e0848d1bc10b9617281c7066d0fe60798c9d0089079e32d842483c31ab40f381e087cf0d4c13a420d8f7a08321f2c3c304661afc4c843dba0ba412c2508f4887af0dfc2218f2886ff0c14183845908823c62183c45d08b61082182c447263e117c224909685eb24ac945427d84fa0bd422b84c085ff10cc217858685fb40f4826849f1e950a3e66c83cf186d0a1625586c684fb0bd413e845108723c6213ecf0f088a41da0c0c08b193a04dc8cb80b508e20ab4119925b076220120aac1810386022c0aa82e31b2e053c6c881270386070402b82e3103a32642e1925b11d2221c171892b07f235fa11fc571051d06060e080570386022c15f82e3029e20746c881271932156c0c0925a82ab07040c1408b82aa36240458183857e015a045c08b00b6070462841558116016c0e18c50811709f40458ca501d9022e628808b038e015c0aa80bf1b850556643827c81170b6413e8d8902aa15ec62887232586372c6de872f07a6174c2de915927da238c6b390f506de05643cb81a50e6e08ac045415584fa36246288dc325860f846e581270c3e36f205fc1830622060c0aa855301e608fc5b0857f18b213dc079823f027e03b440e828517f2311c05f8c50850b19cc674418381e608fc0a4415582aa483c188415581e608fc9078128829304a409f8149103a03b41af82850b86060c0aa84030f82049c13b873711be06d40a88393072218720c1cdbd0cfe32ca0a4c13f01da016c674812702aa2f5a09fcca5030504a61e283e3059e1f0c094924b193a465c13e80b5055a0a5423d826122de0a0a094c3ab07c61f0c1ed80ed06be1c8c13a820d0e5e13dc2ac81550f8216f48a18129049204fc869873b0e8a23a46748197110e09f4800850d0912121c0a4840c847f08fc12ec1c3062108fe02b8363103a08fc89c81c317f2314421482a9181908fe1dd80ed0386262a02bcac707ae08fc16c825d155e0bf496180211696076459e857b0e5e16f49f691591622238c1b7815921ea06948f8822b0e6e015a17ec25d155e08fc16c804484bb09741eb82fd25862d2a17ec2fd03b2050c11f829f86c20a7a17ec23f07ae070c58f82fd16224b0c3558b4a85fb0f5c0e18b1f047e0ebc16c836107c2077402382fd02d60bac1eb85d5167a48849f782fa85fb08fc16c816b03862c7c1eb83e103ba011c391836105b62d2c1e985d307aa154c92f87370495) (q (ReplayFast.packedGroup 6 0x74e0e18bf0836f1c842de8907135106c6234801e831b3cc485d825121490626a0c923e8277123c48c4117811230dc08b82b317e5045e0448c37013a2b041c78117076204ec0c48c591242312c90885c1250e316c1e886c5062a1bcc13e857918aa173c4838dac831302241608c368277022461b86a50582316208bc089007630da070c42d083102261f1809d15820e3c0f38088813b045c1618c5901c2306409d8bf3013a316c1e3943e813b04ec5f980e118320b0c62c838f013a301c0c487b5186e1a941af83e483130e3c2ec813b17e603841618c5911b6312c35380cd0e5e1adc873409d82762fcc0708c19058631641c7916f0f6a033461b86a505e20d7c04e413b903a0e3a070c117003a0b0c62c838f18961a8c15a8bf30b860eec07082a9180d038609f81b706c6038208bc2bf186d02260e68b5a8047008c0448891022e093c15582b5058611c42de83e303a60aa424a4117856a0bac04480231122045c01d82a904fd045e16180dd056a045c05d8316822f02241dd82b505560b0c238824f0b7a0ec43c788eb104603744ca81e900b623a444380230f7e0afc166826306d212d4187818d0619008e15f8023062e008c1558089056a045c19b82bd06520d5c154805b07d6079423d4117856a0aac011824f0b7a045c06e82b10862201a08bc399087e1212011c2b50112093c15582bf022e008c16186b708e216f41d8878f11d6208c33480b5193a016c0c4813a831b049c38f8b2906b904ee1dd813b036204cc39085710f86439c867889920d1008e1618117057e093c06e82a904fe008c1d085bd07620d640c64117856a0afc1628117049e0ad42de82af078a0aac15d86a306b212120e7c1cf0a610bae15f82ae85570074044424f8112007415f82a901120ad41558385049e0e3c1ca847b038602d464e805a85cb18f47a142e38f4e225482542dfa0fa0c2c83f42cb8b7e0e7a164c94d019a071c8ee42c7886e1a12156c43707bd0a9621b83a6853310dc386428d886e46d2145c437084d00ae26f802a851315dc015427d89d600aa136c56500550966224802a84a311140154241888600aa11dc4410055069e21d802a803f15640d340198032007a110c6fd1331085611d824080d3110c034420f88e61cf20f0c5db03c1080e448836a83cf03cc0df404581e60112090c53f0241017602e81e7102e22fc13d865b0d261b2a0ffc5bf126907e60b6817d1f9507d62e188df0082446a0eac44d0055072e879805a831b1a948c54147831a051c7b4831d1ef9051e18f8146831b3d8c7b9414b83ea014a0a0c06f1a49025e161868e811f05ac04b808f04f1025e61292a90b8607fc96183190eb605ac0b187b70d6e05043a1835b065600047e7837302c9023e03c81c102861d2c28c831902c64b0c3ad8e3107960f8409385c3076e07741b2900311ee23ec3fc883722c61f444008ed101b2159c1ad83230a5218cc0c6832d1f9e0b24211807d03fa0fb41d1807b23ba02ac1454081810200aa03cc0970dca01e404783cd0632077402d80cf07c2049c2e192c32422154c0e5892b04f2058c3ad836511ee458c0a5897b16b5052e3a585d3029638c497a83fc8397123490890f303ba033c1f080470b860edc961800707fa04742c389010b1e0bbc07791571ef60bd49484097811e01e402d90f311262dd45b091d511ea43e49ce8bd6811f016c87992c316ee224c5f286a503ba0ec403c82a700b6033c558831916c61e8405a8b8b01b619a440f87fb104a3b4491882790d7a175497d4079812e023c02d81dd019e0f8402385c3242212340e5800705122a842c380790b1e14845bd41cb80b648442a9809703ba033c1f081270b8624ac13c81cb034e2e920e5c1dd00b6033c2e1892b04f248442a98097011e43cc05a83e1024e0edc0d38b6f16b60ec4352944f11ea208487c825505e21e2c0f48b950e3e0ed20d3c97b065e1c842de837d110e403204bc05b21e6077406783e1024e170c9618bad16ee0a24908892b0aa609e404b8bd8811f077402d80cf2586023c4498be4811f224c02d83e1024e2eac5b0921107a60a242bc827912f62f5a03cc02b09d61b149af88c521ea44cc2c58481119221b434183f117d62d4c040857708ca30a420580d5184d00de1cc82ec804303cc64e8137256200dc047803b04e24c8c010870128310086079836b006e023c1ba81a7007601d464e8271264604dc958859d002e1adc06e8471017601e406d889d1ee23de4010827906d604dc95885a1063e00043a692052529069e01b83d900f20b0401b408f858207d201bc0f3026e4ac400581c705ca0af401b808e82ff03cc02d81992435056e3338195086904c61b18b168253069c0bf805a81a31284990407f80fe0762064c95112b9031617e8f45093a3d1a035c47f04fa00aa029c0c500a60dac2a780c507aa014c1b383bb07ee1c9406283d500a60d9c1dd83f704a246b43d98231042a03742de8721054a01ac2b881d905660b1ca2086a5274a23a405a888709321fd2035c2f300a603141b382cd077646b41018755129610f414c86bd02ba056c202933f04420f3c12882c700d64e72062c25101920ef420385bd08061c848a1827911d223ac4438871018a03440e582a481a3014c09b924b193a0ee405a853b08c600aa062c0c9077a04a4203840304f2177401b80530396) (ReplayFast.packedGroup 6 0xafc1228d9080ef01dc03783ad002200940e181430046159c15f82f10d4a26dc13a8245053e238c47587a70e6e1d1c41288231b2635442ec83dd0552027c3d78cd9051e1af491880f70cd101be03d806f002200940e182bf010a33a409381cf1a31021603780ed00ee004401281c3057e1a942e881a90ace0ad468b86b7258e238c4748887129a1cbc68c90bd09ee19aa03dc2bf00de0af403bc02500de004415f82b500ee070c63b4077804a004415f82b503860914649402580de004415a802500ee2fa2012c06f004a02fc03d808505522ff2042c6a500220d8c1e184850b7a027203dc01100ef091404e402580de009404e406f804601bc08b814f024e07b415f82b501ae2fb2037c06f0046239c05a814f024e170c4d9801d0a3200440b582bf056a050c0e191890b0e01dc03d8721039216f49b6407b857e0ad46c18c931b2636441d892c711d6208c33480e719b101de1e9801f0126324a037c01d002201bc0e180ca80df007415a8036804b004415f82b5187a2fb43d28c128023004415a8023227233a41cb806f04a600941fe8791008501be24680230bae17ec3838701251a042c26a406381da1a9c68b405d84fe42747918d77210101468378da31e450046011813f00463094011801100b6026c02e82c3057e169c02880cb004e15fc397894d016642f479a820f08aa435a02ec57b0641014601183150bb2016c0f2802300220c5402d872f0756169c1ee85d90f060dc404d82c30e92014410d936b0eca009c2a9805d033e0d0c093812f0726076c085811500f6108c031812900ee01bc44a8181014e00e479a406f8e5e42f403780cc80ef0d7c69781cf1a6101be7c281bb060d018e16182b5006e018c35286a303a501760c9815111bd0146011920f0046016c0088749062a169c1b8809b058601ac467806f032604d41a480e50f3a014402e9089217200e4796405d8f260b0c15a803700c60714374902b00ba3e0a028c02300b61d242d3809b05860ad402880370f4e018a028c72f00a24234845907f0dd60602028d06f1b463c82008c05b0022009c0ce80230afe04fc39782290b4e014403b80cd217a435c22a8f3480ef0144013805b004615fc2bd8011033604fc161819d11be1d2411480b30b4e170c0da83a50216065c1a782b5078a3e441f4884d21f21e9c045814903fd0146013805b004615fc2bd8011033604fc161819d0e9202cc2e181b5074a0d3c15a8311006e059403183c107d2212c419805080c7022c0a486a919710146337885a804f483c01140118046016c4a9830d00b6008c028813f056a0b0c04d88cf0046018c008807700de064c09382f701ca009a03bd2dd033207ea013c0b3004e0ad40428311006e059403b8147034a22540f981d2834b06ec7e5408581660ad435b808502530bf482640b38e5e0ad435b82bf0196253411a402784ee060401380ec810b0eac1ac835f1a1a073c685407786220d440b2406f8b86067c0da821d282a0e442eb8c250cda1ebc0e84011802204d40cf4063834a04a403b80b280a3008c09f805b061a026c03782f705860afc15a80f300d6089410d8199061609340428193062e001404182ab05c2018c1738fcb1dfa410c81d805120450216035824d056a0c2c15f8317000a0ab4042831101960594455835120a10c5e035830b04fe06044a6889503a61a94000876705f90c5601185c3057e05a6161894280df0c3402d809b00460694094811902d201bc350431184ee1a8c3528c88861b016c643802285fb3c0c01c903c846b423479a80392179039603980e504690bde20d87ab07050b86318863720fd020e002944d007a3c2a031c06303e22024407911124a6020c7748ef91e2a221477e42ab9fc63c8c84e902f00a2420213fc27f20f20944789427f80720aaa0efc27f0fed024e1d884130125034617087ae818b0bf406880c481970afc15a81df19321a94354808a802b0afc1bb8023056a0eec2e1814f03b626cc612920f05ee042c17f80cb0f76005426991e70f460e8a183d0b3213251247f0420386ce0ecc16693cd0582454c10d891e8017002c2e18022801717142e1820300b6014c0e681c100160c1615980ba83e71c8c0f942f5877646b205dc2c101760372179c57104b90bb63d386f485d70b545aa842b04f20bac5a783c3075602242de81cf03d6049c0a78b5085d70b54370842b073617645aa873700b610ac94e80ef0b8217c404485530b7a16a412d8b5085ab072c03c82d508220e2c1db805b0b8a0ec477b81ce82b701cc0ad42d180b6037416882c50dee2ee416882c50f06016c7ca8057017e33a41298bdc85a30b4402b8f9500f20372168c0dd00f21e4c02d80dd177217043dd80bf24e22f720d7c5d70b821cd40d7846725210b165b182c517760b440e38ab085a32f642de82c517760f1416881eb027e2e72162c07905a10af612383ad24750aee09e87f48563185c8f392e083c7078c1fe801309fe099a157c06d11a10ab6841909f1aee3c92155cf1b160e3c8a0ccd2dd22a501160cc8045051b492c010427f8e8e1d046ba424f806618a4295805b0fb6125c1274263854a22043f18086849f45a414641e990fa0ab20f3c3e3037e016c0e681c3157d074e15d81d315aa0f8c0e681e700b5074e15481d318d907962bf922a83a70aec1e181d3027e31ec1af8e1b1951)))) (q (q (ReplayFast.packedGroup 6 0x170c1ad8743011e0c2449588f705121e9c9bc402580a64b0c59f8b37194a016c2b885bb00a6224c02b83e1024e170c39086a30f1223a444381c9089e07644958338804708fc0b682f2802b09f4015808a800b001434480150022052a00ac5d70cfa0016008863f002a1a2c114863d0c7600142118025045601ec4049111011a086c0114025800a108c345863d002a08a403740058d1618e431e80150452001403084a3006e1ed401290430d9206fc7e5805b02e607e477e8fab00da4a8a012c68b0c7218f400a8007000a01842f684a3006e1ed4012815b037e016c0c2817d1e2a3ebc020945a804b18e431e8015000a018425180370f6a00947c086c900ee3d9a012c00500c200dc345863b0c7218f400a82290c7e128c3da822b00c6020c0c2802481071b24774807782ea0092031c08300f6018c78a4061a41e001634487c3000a1a2431e8639056611c402cc5c5252100161f1863f002a0014114863d0c7218ec3458605209a018483f40378c72005401b86050d1601641f18229209a18f483f863f000a18ec030d0bd05ce00f429e880d107608ac10d8f21205a35dc20e80bd060d016634487ba806f18e431e8689002a1ee425180590cf21eec159803b07fe0fc401b40598452005431e86390d121a2c02c87bb01ba128c81d82b30126022a02cc689002a18fc31e863b0d160044115805700b2037404280070bda0014173805d1e46056c07c8f8680b31a240088057043608ac06e868b000e08a400a863f0c7a18ec31180ed0f760acc01d82a70406088440580970bda0014041805903e2056c364880908a601dc88880610ebe3ba204bc0ed07660c3c02b80dd2422025c18980170622329401b917501b6051a04bc1dd01b9024e19c8da4810b483c06e406fa076410c115806e80ef408c81787672061016631f8015045218f431d868b00b22054408822b00f5016611480150c7a1a2c115802300b201da011c0231df10166013808d1e2a426c02c875f0cb6468c1569239063202147ec408d804e019444287e1011a0c6415692dd0a723ba46bb8fd0810b14e496e407b800a020c02e853d00ef40ec821806f9aee3bf2031d1d9096d009e013907b1e1609648394027804e10746bb9094804f3c540d38f1c8047409c6bb9028803b0a24391876e802b1a243458015003a022c015801100ad007631e8689002a007406e401580221a2c44a827d0c7a18e433c8023002a014c59782a705662b9c0db8ad4802b225413e8053002a2cbc02988970e42450c47487d10f0204c4012c1bf00b5008e345827d00a618f400ec639094500562518b1680230afc01185c302d2009415a8015057e007464a83b11b1a14c4471882500c6004417d87370e42008c0b580270b0e16f461c85d90636365c154809f19b60f3c4d480b503b604441c880d901a1007615a8015004a01dc5fa83a9013a01bc03d801d19d2306c0668127040d01ee012801500ee01bc04e8c4d0b76009400a880705521ac203bc1c300210056011920f004615e4003833300c60b0c03b80230baa170c2fa82bf0f7601ec154801480f7008c2bc85c3000e021403d8077002205ac15f837b0452252c4b3806a810b089c03b407b804615e43a4407780ee008c2bc801101261cf405c87ab1b6e47fc03d83db012e3bf40b7814d0109025e22a8ecd09423c0a049c077004615e4049807b021e043415a8023018a1adc38386fb0311024e00882bf00f60b0c0498c3d02aa02ca049c01105520ad40e18c0d08522fe203dc2c3011501de0118579056a1b940318077045608a403d873d061604a400886e5056a032c37281c3006d021629b904280f7008c2bc86e500ee01ec04282b50046033c25e88310d3203c2042c02305ca18bc009407b8046175446d4077804615e43d38063002201dc82582271e3e01ec04280930f5501de0118579055201dc0318011056a2254049854703a60cc442690f90386450c04e4093804615e40038332810b05ec0b98fb31f4a094429b8fb080ef008c2bc80770f4e001c008807b06661d2203dc07d00d614dc0b98fdf00723f4a03bc0230af21e9c031800700ee3c04171810d1eee043c008816b004601ec0fa88df037604647e64077804601dc2f68579057e0aa43d38007044e085c78f8efb112a021466b874900d606544b38ed504f63cba042c2bf003a25343978f3080f70afc1998c3480ef008c2bc87a700c6418c1138f3280c70b0c012801102d60afc15a802306c60d84154807701da0d2c63b8d1b00f6018c68b85c3125634643d388950e920ce416f407b857e330401282bf1a3603a424680230b8217540768c13056a24ac00387a72782030c348900f0d3e204c3e3871d1a4204b414e894a80ef0aa4008835b06c60b0c01282bf00ee354c15f82b5002205ac01185d70b86239c9158c250216161c4d9842f0776134c8f791ad0f7501de161807700220d6c15f836300460a1415f8d570f4e0ad4642801d269e353c4b988950d4e0b7a03bc02300ee043c473407785860214011857900f60e44166834f0472002c1ee839d055201dc7bd896700d6198c04b40778046327c03b4085858601ec1ee8023057e147203dc34f057e021403d86d9230a14e43dd85f7004501ee03d8022810b0b341a780230eaa0d1403dc20900ef170c4d9406f86c60042012c2c300ee004403780250386) (q (ReplayFast.packedGroup 6 0x5a052c57f002d028e3d8801681431edc00b409f8f6a005a04dc5f5002d02562f88016810b17b400b40758b86005a039c5c1002d01c69088016806f01fc01b4069840216c2030d1a1002d014e81a8016808b30d43518c3c8083309400b4029802e207404281ca8043483c00b4015802a026c0494005800a1a3a00dc723052646a200bc0170022014a00bc01b0582005a00dc02101e6000c00d402187c6005e0798044800700a40208079038201a4014804100f203cc030827904da0f840ee804725860b0401082b300e60db404a807101e6027c03a811900063e3c0b088d1002d025613e8c670362045a03ac5871dd501ce01d82b301e609e4160816300e601d40a282dd186202c413e88c080eb1d6c77781df04fa3ba2039c2b301e6011c0384061856600a4034804107c2077402380f300c201c6a19945b055e028a030c029054e0acc2ea80690082170c1f081dd01e60edc938807507de0fd4061921f225201c403982ef0536018417c822e80eb0a9c159807500d200a402080790b860b04010927107de0fd400380951dd2027e0ba8efc812b17542e183e1076e005405389010866234203ac0290baa01a41f081dd0b860b0400182b3248214dc03a8735002901d607983e10a9a077400185d50b8600846f68537076e14bc05693ac80d30acc1db802903ba0f8496185c3008201d403483d5054e4a6c1b68387234217ac05e8635059a10343ab872b0c1e0c3c8f382f880d300a42e191a100ea01040798279005201e41f0812725860244014807525861d6c020816301e609e401080951de20864111847908ea11bc7e48fc306823f5c7f380691fb90256014807525860a9c020816301e60f840ee8047058200841db85eb07de027c04a846f243e06bc9d584d0813f03cc7748ddf01fa3b4c20f9322812305140a18c31003e30a203ac61b0051010601485c301e604e2014c2c101e602fc0a580dd07de0acc05d80410306018c03a827d005101d614680f3030600841db857d0142037c0a990ef017204d435b8471125e37d476b80af0b5a0e8c472924280530acc020828d017600ec13882c1004203cc1db802901721adc2388f851e424c8c0c787f4805303cc02082b3017e0b040108075014a458477191df018e04bc0148091013d029635b84711fc101d601d82c101e601040c18063056602ec18280bf004206f40528107016a458403a86b708e2040c8268219063a40b2052c2b3051a00ec16080f30306018c06e814b017e1fa43f590f521f244cc08f812502be02cc03a86b708e20d54826404185660c1416080dd014a00ea010c04100421cbc0208483015600ec18280db020a3e1a055c2a7018a02ac15980f301850316055810501fe010407983b702d60a9c241872f001e031405c82c1029602cc3dc40c582fe3d42055c041004302ac92582b3004102ae02080aa8187003c89482bb264625e48ef40bf85820fd40a5404181e6170c020813900f101062e180811256170c02083f5247d0106020816b02c604140b981851f950106040816b03ba0f842e192c301e60edc1ea920f0af20db41fb85eb017a0b340998635081a4b148b5830f00920be413285b100820a9c24840bd808e04f448b9221023a046c1a1818b067e16c4143825f0d3a479a05dc03b01b602ea05cd16123be21e40638119244200a40ab818281670acc01d827107e60fbc00880ab22c2477c2e288790306031c097806300523f142ee8783091a0e344be852d034502ae01d82c101ba004402982b3060a02960e0805b0822458411980b50149029e09d93c0814b4f2c390838a813f067c09b872f09063bb204ec1e90515018e031857d01420c8204dc895002a015a031cc870022018c04d82c10295026e008805300c60acc1b7815900760b0405d80db01ba1ee413e894b12d61af40fe8281104a231417640978dfe08ec0ea8f08803b0d8400e409381262be404b8025162d025e0498af9157e014c0e18ca500b5024e029809303ce2c5a049c2b30582015c02992c3166e0ebc55f85d303ba02d456a81771b5a00ea045c08f15a2022c029408f811a07640298ad71566023c56782db15be0f4c2e985bd0126238c87a87970e6e07741f0804701361cbc04e80970af60dbc0eb4097812e092a04ec1592441026e012899b04b5024e04b9159159a0094166836704b6057480f408f811e2b7c2e991d5229a024a04bc3bf07b20f5456f8ab3159e174c3a1879711ea43e456b809380a6218c42e8a9b194a2b32046c08d15a22b5c0478adf0362014a047d2c300a5023602983e301172acc0df81c31535021665280a4810708241a6407ba6ca06e203bc2c30afe016c5ab8579058a01dc16a8279039619dca2788f521f2087c9ce8b6880ef0b542678bb280df070c08b406d86724e5a031c011008b014c022854e80c300147a1403782ee1adc000402580a6170c1f081dd194a049c02d8025006e0184390801f05e6076455c892b000e0102030c053194a016c01b80251126015c1f081dd0b860ecc12181d912561e9c00380410566014c2e1892b25ce1adc00b817722e63e4400291530d1e198c148404187660f54166849304be02ac9744037804a014c2e18ac1165e0f4c01b892b04f20a541598ad6806f014c652805b1126015c0128ac1006e2c2c59786a30b861e9c00387c70926085457440378ba6) (ReplayFast.packedGroup 6 0xe402d8b551776072c5be825b0ba62da406d83fb0d7a0bfc1344039814e0104056804b01e6071c0e6805b058a033c1e38553007202242de91430e42238c47490d903d643d4443834f16a203dc12d812702ba082428883490b264faa01cc0a7015a01040e6803880d301dc2c3404d859a0da4056820504de25647c6404b8082008c056804b038e2d4a025c1cd0083029c00882c1009a2aec0568aa300ea025406180410aa62c6439085bd048609e4066804b15ea1cbc028c12b003a0cf4837805102323ed2025c0a7002201d416080ad012a030c020804d15462aec1218279019a001c2de87210aa603dc093806911d2221c025406980224e7415b808a809b004405682c100ea030c020804d04f2004410f80eb03862aa2026c011015a0b0403a80c30082013402d8aa91532450c47190f525921af404c80ad0546016a026c075015a0b040618041078e0d8c0e1859b0111012e2278511067213d41c68092808300441628b2103862b22011c0a7004600c605080968047008c01881cd004601040538011063202b402d80bb058a1d0c067807306b20f04879808507520fa442590f50f2a0a8c0604041814e02b401cc05b019e01dc02a4031814e00440118359015a00c402d80cf0176154c1628743052e2aa201bc0ad00d100c606c802300de029c03a80950aa6008c1ac80ad052e1d0c0e180a88047004418c80ad00462a8c064820d16321c8406c8b210e86097417d8127074a014a011c0ad01b2008c02d8bb3006223d487c939d0be500c606c8023015a0b148ea8b548047070408b81c10e42008c61f402d82ce0df417d402786da0acc35b9064802702ac19c400d80aa01c2004c00901c201cc055941301d2444c3328037071900260048071000b004424680a709a203bc00684fb002602ac002928b018e009c87987011185009e050809f1ef5001605580050025002627d84fd002600240558027000b01ac3318004804f004427e84fb001202ac039848d0026029c268804b201e037c133800e8013004c24680a709a201cc0c380270cc618f402580e30cba12fa002c48d266201ac0f080048003000403e816d012200ca000c0030eb602b40b1807d0002013477780af00e6029c71880091fe603d423b8011007202c2004cfe5044602540048fc0800300443ad80ad02c63f941608057005a3fcc37686eb008200047fe803105421c4a026c0a70eb601f4039804d030a3f3a057c2890b0e3faa016c0110eb602b40b18fe5005a005405c80af08f20082016c68d005902e6008875b00820acc01840af820a3bba054c011058a073456440a580222ad40e68b4e814701d488d409d8d4a2da2025c04b0151021e3c284ff01fd02162a98b6f02362d9a03ec0ad05a900fe8d7854d007e02ca034c0b9014603c2016c0ad0059007e3a08413003e05c417d4065824e03da02fc85727c501560568586809b0fd404d403d8162119c06f403783421054003402788fa009a01ac0c70026463c07f4033802209e2018c0a1019600da017c4fb0b0d00b62c38020801300bc7ed86530c5600b477784751faa00f40048705058e329c24b88b311623d0440891b303de017c12392511ed10026017802d1dde11d47ea8fdb007a196400086530c561bac8018ffd04323f1c00480311ed2017c430889f22d220447ff820b053100c610c8fc700ca027424b849f1e8209ac928402d9fb619e403e802d00d61b9437686eb00023ff434b90050c863d04080844b048e1aca017c0a51c6211b423784671fe63f947778fd50c5600b401886eb20063ff404280af099a3da402a8087049e00d43ed811d1e82204402381f1098a0b64034402d88aa00b40178fc1025204947b480fb04c500be03e811f1ffe189c22a8129058e1dc432a8fcf04263f1a016c679005a00cc018802f1e823f547e08fa70c9643840898301009904a608288b510b20a9422a41258c56165c1638fdb0ca213347fe411f9dde19e408f83030e5d047e7f98455015602947e7818505aa01347a08101002203241088348809b3f3c7f987750ee23fac7ff9003010a3f94008822304ca0844777804d069206140828455033e032406682d4823b3bbc0bd8fa680ef02b402d8077019d02e607980b9015604749ea811f024a0adc05d86b8824b1a34051870a81d703ac55d405d80ba402c0c68125029a090479141259e36115484e40ad815a008208fc40d01e64b7208ec0a30f9102b605680110305046e3a1829681fb01d405080fc8233246c952407b80ea03141db891b00f5038600380fe812f01d404d40678cce001201cc03f00e603449488067243e18e408c4027804e025c01380391e1a2c1c78b4039804e094401c9074802f038400b407780ee005a08cc1e3002d04561308016822309cc00b410f8506005a086c1bf002d042e0d6801680f301e400b41079062005a081c6f7002d03fe1fe801681fb49c400b40f9a456005a07bc14f002d03ce3be801681e3136400b40ed9286005a074c9a1002d039e961801681cb180c00b40df8faa005a06ec6c7002d036618d80168027004c00b40d191a2005a067d229002d033649580168197191400b40c78bf6005a062c3e1002d030e9508016817f076c00b40bd83ba005a05dcb57002d02e688a80168167237c00b40b1a2fa005a057c5eb002d02b62bd8016815715e400b40a78bae))) (q (ReplayFast.packedGroup 6 0xb3499f801b226a144422780330b3200d45f68f6b007200ac00a8013219d006e0be80178006003408b8721001600242de857105ae19e403280030e42002c9cc88e9110e30d42de9135089e007401940098006003408b85710032304c61a802106c204ac19e8245004a102419c800900650036001800d022e15c40b58019004e43cc6098bed048a1a941b0801700350036879800c801f000c1b18956801b0eec05f80b501ee049c0078003022e15c40b58019004e00346118bed0e4216f41c0835b0d4a0b5c0e780178f4e042c019400f8776031c05f80b5002a0bd4118800d8006045c0b58019004e0b3c5f640098156005c074822d2091000e007800d00ea000c06680328007007c0568023006200340148b690762027402d803b000603fc27a8497176600242ac85bd04921c8447488eb110e208c286802d081202c405a803704ad00ee0568114801b02b4007800780b601d4003800c8063003c056803080730b3417483dd0eaa08f44ac8346806f08dc245805f04a900163c1810b000a01c2001c7830029000600180008017002c0224035a8060002008c01105d500c600582d0805b02dc000402b80162192013c00b1f2a0002012c4e5000100860058c3c803f071c0004019839a000200ac00b0f75002604e8b6903562eca003c0cd000e123403883350b1e001400c80c5017a0424004400f8382000600580110002024c02b86a3001e16fc00a80ad00b6007c3c98075018a009409391dd0f1223a43e88061015607640d9804e802b004400580570f4e000400a800f015a031405e8025008e1cbc8ee807b2176019c02e401f8022003c00080250022002c00f800f0002024c02b86a3167e1c84056805b16061cbc1b08353004e2c4a00fc0e7001f002c00880010126003c2df80570d4601d4086805b003e2c64390878911d223ac4438871004203340ec942f226a019457a40218016004400080930b7e015c351801500d9007e2a98060803b102400b8338801f0f8c007801f0039003e000800f00b60d8c1d5801d078a0f0c00881170c8e0bea00ec01100160004007805b06c6015c1658092801f00441f1810c800301c4008800f015a00040378aa8801f003c003801d000b004402a848d015a01cc01583350b1e13ec088812d25e2001490f400f801e007600083e3003301cc018400f802202ac0ec848d015a00041f1878321e6105c015808d001e0e6c98d8037006a048410281230032119c01e8f8d0592016405a834f0d3e07dc8dc400f800202b401c81c3014a0f0c1b1859a8003002c05380010042003c03987bb0135003e016810b001600440008021005a501c0318aa307ba015c3d3803b01a22c642de801d15ea0da497e800f243e037a01dc001005a252c3c1807312ce01c2016c07100220004010802d015a2a8c0ec87831632091457a83bb059a0da407f8043204900b60088001004202b455181d907ba1d3c246839b010e2c6402a824515ea43cc20b80a307760ac2010c1030022008403e81d90ace00b401d834f06ce47740c88ab7048a045a01dc0110042076401682b30022029c1ea8073011600ec38f91dd07660b34153840f061e012410885b10686048448f403b8016004402b86a507621e2c47190f526a600ea010c0710156001c010402d80160044016810b07aa015c59f803f07660b341b382390e4216f415382b30076103c04589a9016a041a01fc011167e02b41628b0306c20102016c01103b22cfc06290f3024e035c0454001807e00b40088103015a0b14589835b0002042c59f80418016004405682c50512015c3d387210b7a0b5c35290f3011d00b60088b05015a2a8c02081d9028a1d1c58c835b00590106085800b002202b40648aa300ae1e9c1448b190e4216f416b86a501aa2b4201fc0a7002201cc01f80411576012c07280cd154600cc1218b188097002c008803f00822b8c02b8abb259a23dc3e88b0500e2154c05680c90f4e1422020c793015a000408580070022002c053810b091a01c4020800f28b6037c892921f26b21334002814080831234039858e807f1e4c038803f0002042c00380a7091a01cc9e0890101de163a01fc00b018e1e4c3dd40398016029c0088073092e015c54e8a9b15520f0c35285bd108e121447488eb110e208c06680cf132a09e42a984f70a02072480d915d27c50006008807f000100de03988b88063002c076402f80160372015c0730571008e0568078804302b4087401f8022007c1e983c51641007e0088abb078e2b22005c0a70062004402080ad0042016c0e08039001600dc13c8c3f056e007a010c0a70042002c0568069002200e4005803704f201040e08c3f21e6007e5f683b1003e045a005c0a701f200e405685530156002c01182c101e600ac02d8bb316aa2eec5c7885d11c643d48f88737005e049c16980530166034c1c9839102ba020a017c0ad00b6001c0bc84f501fd00ae0088041015a00e44a6872f0aa6070461b8c130b7a0142011c00b0e5e02ac2a98039004602b407e8d071aa22e7c4a6834b06f604ac19e85bd20a241bc00e400b801600e40208023015a03f45cf81c11845002e00880ab000e00e402082c101e60da4166800b267e0eec07b804d0472012c04081c1186e00bc61a833900563c2c81d803f02ea3f42017c0ab015a0e3402c802f03c1012e0538041015a) (q (ReplayFast.packedGroup 1 0x600480030002001c01780ad0ec200ca003c0ad000e002600080190006002400681170ae230d4010800b0e4216f4012939911d2221c00b834f001e) (ReplayFast.packedGroup 0 0x48003015a000402d80050021)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38578 : (runProg 6 (evenMask 217) (s38578,get4 s38578 0) p38578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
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
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h62 h64 h78 h79 h80 h84 h88 h103 h104 h106 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s38578 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,(R Z7396 u64 64),(R u1 Z3 1)⟩,⟨(R Z959 u20 20),(R Z4444 u106 106),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5224 u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2497 49),Z6052,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z159,Z3696,(R Z7745 u104 104),Z159⟩,⟨(R Z1171 u24 24),Z4676,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1868,Z5439,Z1868,Z1868⟩,⟨(R u60 Z2642 60),Z6573,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z366,Z3974,Z366,Z366⟩,⟨Z1347,Z4834,Z1347,Z1347⟩,⟨(R Z2133 u106 106),Z5577,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u88 Z2875 88),Z6833,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z579,(R Z4196 u79 79),Z579,Z579⟩,⟨(R u29 Z1470 29),Z4970,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2289 u106 106) u124 124),Z5716,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7137 u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3528,(R Z7560 u64 64),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1026 84) 88),Z4518,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R Z1763 u106 106),(R Z5246 u79 79),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2521 113),Z6212,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3758,(R (R Z7775 u64 64) u104 104),(R u84 Z187 84)⟩,⟨(R u88 Z1229 88),Z4739,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1940,Z5467,Z1940,Z1940⟩,⟨Z2737,Z6641,Z2737,Z2737⟩⟩,⟨⟨(R u65 Z447 65),Z4010,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,Z4858,Z1370,Z1370⟩,⟨Z2209,Z5607,Z2209,Z2209⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z6858 u104 104),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4227 u79 79) u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1495 93),Z4992,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),Z5755,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3245,(R Z7171 u64 64),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3593,(R Z7696 u64 64),(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),Z4551,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1823,(R Z5268 u79 79),Z1823,Z1823⟩,⟨(R u113 Z2553 113),(R Z6400 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3823,(R (R Z7811 u64 64) u104 104),(R u78 Z275 78)⟩,⟨(R u88 (R u84 Z1245 84) 88),(R (R Z4777 u79 79) u106 106),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z1975,Z5510,Z1975,Z1975⟩,⟨Z2791,Z6696,Z2791,Z2791⟩⟩,⟨⟨Z518,Z4035,Z518,Z518⟩,⟨Z1406,Z4889,Z1406,Z1406⟩,⟨Z2232,Z5638,Z2232,Z2232⟩,⟨(R u60 Z3005 60),Z6930,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u16 Z782 16),Z4315,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u29 Z1554 29),Z5015,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),Z5802,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3315 u124 124),Z7318,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3644,Z7721,(R u1 Z102 1)⟩,⟨Z1127,Z4599,Z1127,Z1127⟩,⟨Z1839,(R Z5302 u79 79),Z1839,Z1839⟩,⟨(R u49 Z2591 49),Z6520,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3868,Z7844,(R Z322 u39 39)⟩,⟨Z1316,Z4813,Z1316,Z1316⟩,⟨Z2044,(R Z5544 u106 106),Z2044,Z2044⟩,⟨(R u103 Z2833 103),Z6757,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z560 u79 79),Z4082,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u60 Z1429 60),(R Z4933 u79 79),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2249,Z5668,Z2249,Z2249⟩,⟨Z3051,Z7034,Z3051,Z3051⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4352,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1604 u79 79),Z5047,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2435,Z5980,Z2435,Z2435⟩,⟨Z3357,(R Z7372 u104 104),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3488,Z7519,(R u1 Z16 1)⟩,⟨(R u84 Z970 84),Z4452,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1712,(R Z5229 u79 79),Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z6080,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3712,Z7754,(R Z165 u20 20)⟩,⟨(R u88 Z1177 88),Z4694,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u45 Z1880 45),Z5445,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u84 Z2667 84),Z6588,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z380,(R Z3983 u79 79),Z380,Z380⟩,⟨Z1351,Z4840,Z1351,Z1351⟩,⟨Z2151,Z5588,Z2151,Z2151⟩,⟨(R u88 Z2884 88),Z6839,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4203 u79 79),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1475 29),Z4975,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2294 u106 106) u124 124),Z5721,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7150 u104 104),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,(R Z7597 u104 104),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R Z4527 u106 106),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1789,(R (R Z5251 u79 79) u106 106),Z1789,Z1789⟩,⟨(R u49 Z2525 49),Z6260,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3763,Z7788,(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1233 84) 88),(R Z4744 u106 106),(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨Z1947,(R Z5474 u106 106),Z1947,Z1947⟩,⟨(R u62 Z2754 62),Z6656,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z469,Z4015,Z469,Z469⟩,⟨Z1381,Z4863,Z1381,Z1381⟩,⟨Z2214,Z5612,Z2214,Z2214⟩,⟨(R u62 Z2965 62),Z6863,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4231 u79 79),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),Z4997,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),(R Z5768 u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3258,(R Z7207 u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R Z7705 u104 104),(R u65 Z67 65)⟩,⟨Z1101,Z4567,Z1101,Z1101⟩,⟨Z1827,(R Z5276 u79 79),Z1827,Z1827⟩,⟨(R u113 Z2557 113),Z6424,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3828,Z7821,(R u78 Z284 78)⟩,⟨Z1254,(R Z4783 u79 79),Z1254,Z1254⟩,⟨(R u103 Z2019 103),Z5517,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2810 u39 39),(R Z6708 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z530,Z4048,Z530,Z530⟩,⟨Z1410,Z4897,Z1410,Z1410⟩,⟨Z2237,Z5646,Z2237,Z2237⟩,⟨Z3012,Z6986,Z3012,Z3012⟩⟩,⟨⟨(R u16 Z786 16),Z4323,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u29 Z1564 29),(R Z5022 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2383 45),Z5810,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3320,(R Z7331 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,(R Z7726 u64 64),(R u65 Z116 65)⟩,⟨(R u88 Z1135 88),Z4606,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1847,Z5420,Z1847,Z1847⟩,⟨(R u113 Z2605 113),(R Z6532 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3876,(R Z7848 u64 64),(R u103 Z333 103)⟩,⟨Z1323,(R Z4819 u106 106),Z1323,Z1323⟩,⟨Z2048,Z5550,Z2048,Z2048⟩,⟨Z2843,(R Z6771 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R Z564 u79 79),(R Z4095 u106 106),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u84 Z1441 84),Z4955,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2253,(R Z5688 u106 106),Z2253,Z2253⟩,⟨(R u60 Z3060 60),Z7066,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z883,Z4366,Z883,Z883⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5209 u79 79),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2456 u64 64),Z5993,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3392,Z7380,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R Z7540 u104 104),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),Z4479,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1735,(R Z5235 u79 79),Z1735,Z1735⟩,⟨(R u113 Z2512 113),Z6136,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3719,(R Z7762 u64 64),(R u84 Z175 84)⟩,⟨(R u88 Z1182 88),Z4707,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u109 Z1906 109),Z5455,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2681,(R Z6604 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3996,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1356,Z4845,Z1356,Z1356⟩,⟨Z2159,Z5594,Z2159,Z2159⟩,⟨(R u113 Z2921 113),Z6843,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z594,(R Z4210 u79 79),Z594,Z594⟩,⟨(R u93 Z1484 93),Z4981,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2301 45),(R Z5734 u106 106),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7158,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3570,(R Z7610 u104 104),(R u1 Z38 1)⟩,⟨Z1042,Z4532,Z1042,Z1042⟩,⟨(R u103 Z1808 103),(R Z5257 u79 79),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2529 49),Z6288,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3793,(R Z7797 u104 104),(R u65 Z233 65)⟩,⟨(R u88 Z1237 88),Z4750,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z1957,(R Z5489 u106 106),Z1957,Z1957⟩,⟨(R Z2781 u126 126),(R Z6672 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z488,(R Z4024 u106 106),Z488,Z488⟩,⟨Z1390,Z4870,Z1390,Z1390⟩,⟨Z2220,Z5619,Z2220,Z2220⟩,⟨(R (R Z2996 u106 106) u124 124),Z6871,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R Z4236 u79 79),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5003,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5775,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3298,Z7259,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3617,(R Z7709 u104 104),(R u65 Z71 65)⟩,⟨(R Z1116 u24 24),Z4574,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1831,(R Z5281 u79 79),Z1831,Z1831⟩,⟨(R u49 Z2576 49),(R Z6448 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u78 Z290 78),Z3837,Z7830,(R u78 Z290 78)⟩,⟨(R u93 Z1287 93),Z4802,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5527,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2819 103),(R Z6730 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z541,Z4062,Z541,Z541⟩,⟨Z1414,(R Z4924 u79 79),Z1414,Z1414⟩,⟨Z2241,(R Z5656 u106 106),Z2241,Z2241⟩,⟨Z3041,(R Z7013 u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u16 Z796 16),Z4331,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1568 29),Z5028,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2395 45),(R Z5843 u106 106),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3333,(R Z7354 u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,(R Z7731 u64 64),(R u65 Z126 65)⟩,⟨Z1148,Z4620,Z1148,Z1148⟩,⟨Z1854,Z5426,Z1854,Z1854⟩,⟨(R u113 Z2615 113),(R Z6540 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z347 u79 79),Z3880,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1330,Z4825,Z1330,Z1330⟩,⟨(R Z2053 u39 39),Z5555,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6778 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z568,Z4104,Z568,Z568⟩,⟨(R u84 Z1447 84),Z4960,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u60 Z2258 60),Z5698,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3067 60),Z7102,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z907 u20 20),Z4404,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u88 Z1643 88),(R Z5213 u79 79),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6004,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3413,Z7384,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3503,(R Z7544 u104 104),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1021 84) 88),Z4498,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R Z1759 u106 106),(R (R Z5240 u79 79) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2516 113),Z6184,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z182,Z3737,(R Z7771 u104 104),Z182⟩,⟨Z1187,(R Z4734 u79 79),Z1187,Z1187⟩,⟨Z1925,Z5460,Z1925,Z1925⟩,⟨(R u113 Z2713 113),(R Z6624 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4002,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,(R Z4852 u106 106),Z1360,Z1360⟩,⟨Z2189,(R Z5601 u106 106),Z2189,Z2189⟩,⟨(R u113 Z2934 113),Z6850,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z606,(R Z4218 u79 79),Z606,Z606⟩,⟨(R u93 Z1489 93),Z4986,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2306 45),Z5742,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7165,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,(R Z7629 u64 64),(R u1 Z43 1)⟩,⟨(R u29 Z1056 29),Z4538,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1819,(R Z5262 u79 79),Z1819,Z1819⟩,⟨(R u113 Z2549 113),Z6376,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z251,Z3800,(R Z7803 u104 104),Z251⟩,⟨(R u88 Z1241 88),(R Z4772 u79 79),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R Z1971 u104 104),Z5495,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2785 u126 126),Z6684,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z499,Z4030,Z499,Z499⟩,⟨Z1396,(R Z4883 u106 106),Z1396,Z1396⟩,⟨Z2225,(R Z5632 u106 106),Z2225,Z2225⟩,⟨(R u60 Z3000 60),(R Z6877 u64 64),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4250 u79 79),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 Z1531 93),Z5008,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z5796 u106 106),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7285,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,Z7715,(R u1 Z91 1)⟩,⟨Z1120,Z4587,Z1120,Z1120⟩,⟨Z1835,(R (R Z5294 u79 79) u106 106),Z1835,Z1835⟩,⟨(R u49 Z2587 49),(R Z6504 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z300,Z3860,Z7835,Z300⟩,⟨Z1307,Z4807,Z1307,Z1307⟩,⟨(R u103 Z2029 103),(R Z5535 u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2827 103),Z6746,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z548,Z4075,Z548,Z548⟩,⟨(R u60 Z1420 60),(R Z4928 u79 79),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2245 60),Z5662,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3047 u124 124),Z7024,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 (R Z803 u14 14) 16),(R Z4343 u106 106),(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨(R u93 Z1583 93),(R Z5041 u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2411 109),Z5856,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3351,(R Z7362 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3675,Z7738,(R u65 Z130 65)⟩,⟨Z1166,(R Z4658 u106 106),Z1166,Z1166⟩,⟨Z1864,Z5433,Z1864,Z1864⟩,⟨Z2628,Z6560,Z2628,Z2628⟩⟩,⟨⟨(R u16 Z358 16),Z3884,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1341,Z4829,Z1341,Z1341⟩,⟨(R u45 Z2089 45),(R Z5571 u106 106),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2868,(R Z6810 u104 104),Z2868,Z2868⟩⟩,⟨⟨Z574,Z4119,Z574,Z574⟩,⟨(R u84 Z1456 84),Z4966,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2273,(R Z5710 u106 106),Z2273,Z2273⟩,⟨(R (R u60 Z3074 60) u64 64),Z7123,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u84 Z924 84),Z4428,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5218 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6017,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3434,Z7390,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3470,(R Z7397 u64 64),(R u1 Z4 1)⟩,⟨(R Z960 u20 20),Z4447,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5225 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),Z6060,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3707,(R Z7746 u104 104),(R Z162 u20 20)⟩,⟨(R Z1172 u24 24),Z4678,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1869 u104 104),Z5442,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u60 Z2645 60),Z6576,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u16 Z368 16),Z3975,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1348,Z4837,Z1348,Z1348⟩,⟨Z2138,Z5580,Z2138,Z2138⟩,⟨Z2877,Z6834,Z2877,Z2877⟩⟩,⟨⟨Z580,(R Z4198 u79 79),Z580,Z580⟩,⟨(R u29 Z1471 29),(R Z4972 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2290 u106 106),(R Z5718 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7146 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3531,(R Z7580 u104 104),(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z4519,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1765,(R Z5247 u79 79),Z1765,Z1765⟩,⟨Z2522,Z6228,Z2522,Z2522⟩⟩,⟨⟨Z189,Z3759,Z7776,Z189⟩,⟨(R u88 Z1230 88),Z4740,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1943,Z5468,Z1943,Z1943⟩,⟨(R u62 Z2748 62),Z6644,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u65 Z452 65),Z4011,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1374,Z4859,Z1374,Z1374⟩,⟨Z2210,Z5608,Z2210,Z2210⟩,⟨(R u62 (R u60 Z2959 60) 62),(R Z6860 u104 104),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4228 u79 79) u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z4993,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2316 109),Z5756,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3246,(R Z7180 u104 104),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3594,(R Z7697 u104 104),(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),Z4552,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1824,(R (R Z5270 u79 79) u106 106),Z1824,Z1824⟩,⟨(R u113 Z2554 113),Z6408,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z277,Z3825,(R Z7815 u104 104),Z277⟩,⟨(R u88 (R u84 Z1246 84) 88),(R Z4778 u79 79),(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,⟨(R Z1976 u104 104),Z5512,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2792,(R Z6700 u64 64),Z2792,Z2792⟩⟩,⟨⟨Z519,Z4036,Z519,Z519⟩,⟨Z1407,Z4890,Z1407,Z1407⟩,⟨Z2233,Z5639,Z2233,Z2233⟩,⟨(R u60 Z3006 60),(R Z6951 u104 104),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u16 Z783 16),Z4318,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1555 29),Z5016,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5803,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7319 u64 64),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3645,(R Z7722 u64 64),(R u1 Z103 1)⟩,⟨(R u88 Z1132 88),Z4602,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1840,(R Z5303 u79 79),Z1840,Z1840⟩,⟨(R u113 Z2602 113),Z6521,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3873,(R Z7845 u64 64),(R Z323 u39 39)⟩,⟨Z1318,Z4815,Z1318,Z1318⟩,⟨Z2045,Z5545,Z2045,Z2045⟩,⟨Z2835,(R Z6763 u64 64),Z2835,Z2835⟩⟩,⟨⟨(R Z561 u79 79),Z4084,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u60 Z1432 60),(R Z4936 u79 79),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2250 60),(R Z5673 u106 106),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3054 60),Z7055,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4354,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,Z5050,Z1606,Z1606⟩,⟨(R u16 Z2442 16),Z5988,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3359,(R Z7374 u104 104),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R Z7523 u104 104),(R u1 Z18 1)⟩,⟨(R u84 Z972 84),Z4454,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1723,(R Z5230 u79 79),Z1723,Z1723⟩,⟨(R u113 Z2509 113),Z6092,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3715,Z7759,(R Z166 u20 20)⟩,⟨(R u88 Z1179 88),Z4695,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z1894 u39 39),Z5449,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u84 Z2670 84),Z6592,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u88 Z382 88),(R Z3984 u79 79),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1353,(R Z4842 u106 106),Z1353,Z1353⟩,⟨Z2156,(R Z5591 u106 106),Z2156,Z2156⟩,⟨(R Z2887 u104 104),(R Z6840 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z585,(R Z4204 u79 79),Z585,Z585⟩,⟨(R u29 Z1477 29),Z4978,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2297 45),Z5724,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7151 u64 64) u104 104),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3563,(R Z7606 u104 104),Z35⟩,⟨(R u88 (R u84 Z1034 84) 88),(R Z4528 u106 106),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R Z1791 u39 39),(R Z5252 u79 79),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2526 49),Z6268,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3765,Z7789,(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1234 84) 88),Z4745,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z1948,Z5475,Z1948,Z1948⟩,⟨Z2763,Z6660,Z2763,Z2763⟩⟩,⟨⟨Z475,Z4016,Z475,Z475⟩,⟨Z1383,Z4864,Z1383,Z1383⟩,⟨Z2217,Z5613,Z2217,Z2217⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z6866,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4232 u79 79),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z4998,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2322 109),(R Z5769 u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3260,(R Z7240 u104 104),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R Z7706 u104 104),(R u65 Z68 65)⟩,⟨Z1102,Z4570,Z1102,Z1102⟩,⟨Z1828,(R (R Z5278 u79 79) u106 106),Z1828,Z1828⟩,⟨(R u113 Z2558 113),Z6428,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z286,Z3829,Z7824,Z286⟩,⟨(R u29 Z1255 29),Z4799,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2021 103),Z5520,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2813 u39 39),(R Z6712 u64 64),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z531,(R Z4054 u79 79),Z531,Z531⟩,⟨Z1411,Z4900,Z1411,Z1411⟩,⟨Z2238,Z5649,Z2238,Z2238⟩,⟨Z3018,Z6987,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z787 16),Z4326,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1565 29),Z5023,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2385 45),Z5813,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3325,(R Z7345 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3653,Z7727,(R u65 Z117 65)⟩,⟨(R u88 Z1137 88),Z4607,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1848,Z5421,Z1848,Z1848⟩,⟨(R u113 Z2612 113),Z6533,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3877,(R Z7852 u64 64),(R u103 Z336 103)⟩,⟨Z1324,Z4820,Z1324,Z1324⟩,⟨Z2049,(R Z5552 u106 106),Z2049,Z2049⟩,⟨Z2846,Z6772,Z2846,Z2846⟩⟩,⟨⟨Z565,Z4099,Z565,Z565⟩,⟨Z1442,Z4956,Z1442,Z1442⟩,⟨(R u60 Z2254 60),(R Z5689 u106 106),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3061 60),(R Z7087 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z901,Z4378,Z901,Z901⟩,⟨(R u88 Z1637 88),(R Z5210 u79 79),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2467,Z5996,Z2467,Z2467⟩,⟨Z3393,Z7381,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R Z7541 u104 104),(R u65 Z22 65)⟩,⟨(R u84 Z1017 84),Z4494,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1736,(R Z5236 u79 79),Z1736,Z1736⟩,⟨(R u113 Z2513 113),Z6148,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z176,Z3722,(R Z7767 u64 64),Z176⟩,⟨(R u88 Z1183 88),Z4708,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5457 u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2682 49),(R Z6608 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z406,Z3998,Z406,Z406⟩,⟨Z1357,Z4848,Z1357,Z1357⟩,⟨Z2160,Z5597,Z2160,Z2160⟩,⟨(R u113 Z2927 113),Z6845,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z595,(R Z4211 u79 79),Z595,Z595⟩,⟨(R u93 Z1485 93),Z4982,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2302 45),(R Z5737 u106 106),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3211,Z7159,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,Z7624,(R u1 Z39 1)⟩,⟨(R u29 Z1044 29),Z4534,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1809 103),(R Z5258 u79 79),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2530 49),(R Z6292 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3794,(R Z7798 u104 104),(R Z244 u77 77)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R Z4769 u79 79),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z1960,(R Z5490 u106 106),Z1960,Z1960⟩,⟨(R Z2782 u126 126),Z6676,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u78 Z491 78),Z4025,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1393,Z4871,Z1393,Z1393⟩,⟨Z2222,Z5620,Z2222,Z2222⟩,⟨(R (R Z2997 u106 106) u126 126),(R Z6873 u64 64),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R Z4238 u79 79),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u93 Z1527 93),(R Z5005 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2329,Z5778,Z2329,Z2329⟩,⟨Z3299,(R Z7266 u104 104),Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z88,Z3619,(R (R Z7711 u64 64) u104 104),Z88⟩,⟨(R Z1117 u24 24),Z4575,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1832,(R Z5284 u79 79),Z1832,Z1832⟩,⟨(R u49 Z2578 49),Z6496,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3854,(R Z7831 u64 64),(R u78 Z291 78)⟩,⟨(R u93 Z1292 93),Z4803,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5528,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2821 103),Z6732,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z542,Z4063,Z542,Z542⟩,⟨Z1416,(R Z4925 u79 79),Z1416,Z1416⟩,⟨Z2242,Z5657,Z2242,Z2242⟩,⟨Z3043,(R (R Z7015 u64 64) u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u16 Z797 16),Z4334,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1569 29),(R Z5036 u106 106),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2398 45),(R Z5846 u106 106),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3335,Z7356,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3671,(R Z7733 u104 104),(R u65 Z127 65)⟩,⟨Z1160,(R Z4651 u106 106),Z1160,Z1160⟩,⟨Z1858,Z5427,Z1858,Z1858⟩,⟨(R u113 Z2616 113),Z6541,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z353,Z3881,Z353,Z353⟩,⟨Z1332,Z4826,Z1332,Z1332⟩,⟨(R Z2055 u39 39),Z5558,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6798 u104 104),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z570 16),Z4106,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u84 Z1450 84),Z4961,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u60 Z2259 60),Z5701,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3068 60),Z7105,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u84 Z920 84),Z4422,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u88 Z1647 88),(R (R Z5215 u79 79) u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2484 u80 80),Z6008,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3417,Z7386,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,(R (R Z7545 u64 64) u104 104),(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z4514,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R Z1760 u106 106),(R Z5241 u79 79),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2517 113),Z6192,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3738,(R Z7772 u104 104),(R u84 Z184 84)⟩,⟨Z1190,Z4736,Z1190,Z1190⟩,⟨Z1930,Z5463,Z1930,Z1930⟩,⟨(R u113 Z2720 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4006,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,Z4853,Z1362,Z1362⟩,⟨Z2197,Z5602,Z2197,Z2197⟩,⟨(R u113 Z2939 113),Z6853,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z607,(R Z4219 u79 79),Z607,Z607⟩,⟨(R u93 Z1490 93),Z4987,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5743,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R Z3237 u61 61),(R Z7166 u64 64),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3585,(R Z7689 u104 104),(R u1 Z44 1)⟩,⟨(R u93 Z1070 93),Z4539,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1820,(R Z5263 u79 79),Z1820,Z1820⟩,⟨(R u113 Z2550 113),Z6380,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z263,Z3801,(R Z7805 u104 104),Z263⟩,⟨(R u88 Z1242 88),(R Z4773 u79 79),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R Z1972 u104 104),Z5499,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2786 u126 126),(R Z6685 u64 64),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u78 Z502 78),Z4031,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1401,(R Z4884 u106 106),Z1401,Z1401⟩,⟨Z2229,(R Z5633 u106 106),Z2229,Z2229⟩,⟨(R u60 Z3002 60),Z6881,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4251 u79 79),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5011,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2334 45),(R Z5797 u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7286 u64 64),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,Z7716,(R u1 Z92 1)⟩,⟨(R Z1121 u24 24),Z4588,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1836,(R (R Z5297 u79 79) u106 106),Z1836,Z1836⟩,⟨(R u49 Z2588 49),Z6508,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z308,Z3861,Z7840,Z308⟩,⟨Z1309,Z4808,Z1309,Z1309⟩,⟨Z2041,Z5536,Z2041,Z2041⟩,⟨(R u103 Z2829 103),(R Z6747 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z554,Z4078,Z554,Z554⟩,⟨(R u60 Z1423 60),(R (R Z4930 u79 79) u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2246,(R Z5665 u106 106),Z2246,Z2246⟩,⟨(R Z3048 u124 124),Z7028,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4347,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),Z5042,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5859,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3352,Z7368,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3677,(R Z7741 u104 104),Z139⟩,⟨Z1167,(R Z4659 u106 106),Z1167,Z1167⟩,⟨(R Z1865 u104 104),Z5434,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u60 Z2633 60),Z6564,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z360,Z3885,Z360,Z360⟩,⟨Z1342,(R Z4831 u106 106),Z1342,Z1342⟩,⟨(R u109 Z2121 109),Z5572,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u88 Z2870 88),Z6812,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u16 Z576 16),Z4120,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1462 u124 124),Z4967,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2275,Z5711,Z2275,Z2275⟩,⟨(R (R u60 Z3075 60) u64 64),Z7125,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z934,Z4435,Z934,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5221 u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),Z6020,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3460,(R Z7391 u64 64),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3471,(R Z7493 u104 104),(R u1 Z5 1)⟩,⟨(R u84 Z967 84),Z4450,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5226 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),Z6065,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z163,Z3708,(R (R Z7747 u64 64) u104 104),Z163⟩,⟨(R Z1173 u24 24),Z4691,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1871,Z5443,Z1871,Z1871⟩,⟨(R Z2651 u20 20),Z6580,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u16 Z371 16),Z3976,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1349,Z4838,Z1349,Z1349⟩,⟨Z2145,Z5583,Z2145,Z2145⟩,⟨(R u88 Z2879 88),Z6836,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4200 u79 79),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1473 29),Z4973,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2291 u106 106) u124 124),Z5719,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7147 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3536,(R Z7587 u64 64),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z4520,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R Z1787 u39 39),(R Z5248 u79 79),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2523 49),Z6244,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z194,Z3761,Z7784,Z194⟩,⟨(R u88 Z1231 88),Z4741,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1945,Z5469,Z1945,Z1945⟩,⟨(R u62 Z2749 62),Z6648,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z455 u77 77),Z4012,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1375,(R Z4861 u106 106),Z1375,Z1375⟩,⟨Z2211,(R Z5610 u106 106),Z2211,Z2211⟩,⟨(R u60 Z2960 60),(R Z6861 u104 104),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4229 u79 79),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1500,(R Z4995 u106 106),Z1500,Z1500⟩,⟨(R u109 Z2318 109),Z5757,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3254,Z7182,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,Z7702,(R u65 Z65 65)⟩,⟨Z1091,Z4555,Z1091,Z1091⟩,⟨Z1825,(R Z5272 u79 79),Z1825,Z1825⟩,⟨(R u113 Z2555 113),Z6412,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3826,(R (R Z7816 u64 64) u104 104),(R u78 Z281 78)⟩,⟨(R u88 Z1247 88),(R Z4779 u79 79),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u103 Z2015 103),(R Z5514 u106 106),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2796,Z6704,Z2796,Z2796⟩⟩,⟨⟨Z522,Z4046,Z522,Z522⟩,⟨Z1408,Z4893,Z1408,Z1408⟩,⟨Z2235,Z5642,Z2235,Z2235⟩,⟨(R u60 Z3007 60),Z6982,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u16 Z784 16),Z4319,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1556 29),Z5017,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5806,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3318,Z7323,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3647,Z7724,(R u1 Z104 1)⟩,⟨(R u88 Z1133 88),Z4603,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1844,(R Z5306 u79 79),Z1844,Z1844⟩,⟨(R u113 Z2603 113),Z6524,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3874,Z7846,(R u103 Z330 103)⟩,⟨Z1321,Z4816,Z1321,Z1321⟩,⟨Z2046,Z5546,Z2046,Z2046⟩,⟨Z2840,Z6766,Z2840,Z2840⟩⟩,⟨⟨Z562,Z4086,Z562,Z562⟩,⟨(R Z1434 u20 20),Z4953,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2251,Z5675,Z2251,Z2251⟩,⟨(R u60 Z3055 60),Z7057,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4355,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u16 Z1612 16),Z5053,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u16 Z2444 16),Z5989,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3373,(R Z7375 u104 104),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3493,(R Z7531 u104 104),(R u65 Z19 65)⟩,⟨Z979,Z4466,Z979,Z979⟩,⟨Z1729,(R Z5231 u79 79),Z1729,Z1729⟩,⟨(R u113 Z2510 113),Z6096,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3716,Z7760,(R Z167 u20 20)⟩,⟨(R u88 Z1180 88),Z4696,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5450,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u84 Z2673 84),Z6596,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u88 Z385 88),Z3990,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1354,Z4843,Z1354,Z1354⟩,⟨Z2157,Z5592,Z2157,Z2157⟩,⟨Z2893,Z6841,Z2893,Z2893⟩⟩,⟨⟨Z589,(R Z4206 u79 79),Z589,Z589⟩,⟨(R u29 Z1480 29),Z4979,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2298 45),(R Z5732 u106 106),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7152,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3564,(R Z7607 u104 104),(R u1 Z36 1)⟩,⟨(R u84 Z1035 84),Z4530,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u103 Z1796 103),(R Z5253 u79 79),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2527 49),Z6272,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3767,(R Z7790 u64 64),(R u65 Z227 65)⟩,⟨(R u88 Z1235 88),Z4746,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1949,Z5476,Z1949,Z1949⟩,⟨Z2772,Z6664,Z2772,Z2772⟩⟩,⟨⟨(R Z480 u14 14),(R Z4022 u106 106),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1384,Z4867,Z1384,Z1384⟩,⟨Z2218,Z5616,Z2218,Z2218⟩,⟨(R (R Z2994 u124 124) u126 126),Z6869,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4234 u79 79),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u29 Z1505 29),Z5001,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),(R Z5770 u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3261,Z7241,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R Z7707 u104 104),(R u65 Z69 65)⟩,⟨Z1112,Z4571,Z1112,Z1112⟩,⟨Z1829,(R Z5279 u79 79),Z1829,Z1829⟩,⟨Z2574,Z6440,Z2574,Z2574⟩⟩,⟨⟨(R u78 Z287 78),Z3830,Z7825,(R u78 Z287 78)⟩,⟨(R u93 Z1281 93),Z4800,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2022 103),Z5522,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2815,Z6720,Z2815,Z2815⟩⟩,⟨⟨Z533,(R Z4055 u79 79),Z533,Z533⟩,⟨Z1412,(R Z4922 u79 79),Z1412,Z1412⟩,⟨Z2239,Z5653,Z2239,Z2239⟩,⟨Z3037,Z6989,Z3037,Z3037⟩⟩,⟨⟨(R u16 Z794 16),Z4327,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1566 29),Z5024,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2386 45),(R Z5838 u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3328,Z7347,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3654,(R Z7729 u64 64),(R u65 Z118 65)⟩,⟨Z1140,Z4608,Z1140,Z1140⟩,⟨Z1852,Z5422,Z1852,Z1852⟩,⟨(R u113 Z2613 113),Z6536,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3878,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1327,Z4821,Z1327,Z1327⟩,⟨Z2050,Z5553,Z2050,Z2050⟩,⟨Z2852,Z6776,Z2852,Z2852⟩⟩,⟨⟨(R u16 Z566 16),Z4101,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u84 Z1444 84),Z4957,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2255,Z5693,Z2255,Z2255⟩,⟨(R u60 Z3062 60),(R Z7094 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z904 u20 20),Z4386,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1639,(R Z5211 u79 79),Z1639,Z1639⟩,⟨Z2473,(R Z6000 u104 104),Z2473,Z2473⟩,⟨Z3395,(R Z7382 u64 64),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R Z7542 u104 104),(R u65 Z23 65)⟩,⟨(R u84 Z1018 84),Z4495,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1750,(R Z5237 u79 79),Z1750,Z1750⟩,⟨(R u113 Z2514 113),Z6156,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3733,(R Z7769 u104 104),(R u84 Z177 84)⟩,⟨(R u88 Z1184 88),Z4718,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5458,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2705 u61 61),(R Z6612 u104 104),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u1 Z408 1),Z3999,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1358,Z4849,Z1358,Z1358⟩,⟨Z2161,Z5598,Z2161,Z2161⟩,⟨(R u113 Z2928 113),(R Z6848 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z600,(R Z4212 u79 79),Z600,Z600⟩,⟨(R u93 Z1486 93),(R Z4984 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2303 45),Z5738,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7160,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,Z7625,(R u1 Z41 1)⟩,⟨(R u29 Z1050 29),Z4535,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1815,(R Z5259 u79 79),Z1815,Z1815⟩,⟨(R u49 Z2531 49),Z6360,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,Z3795,(R Z7800 u104 104),Z247⟩,⟨(R u88 (R u84 Z1239 84) 88),(R Z4770 u79 79),(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨Z1968,(R Z5493 u106 106),Z1968,Z1968⟩,⟨Z2783,Z6680,Z2783,Z2783⟩⟩,⟨⟨(R u78 Z496 78),Z4027,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1394,Z4872,Z1394,Z1394⟩,⟨Z2223,Z5621,Z2223,Z2223⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6875,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R Z4239 u79 79),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 Z1528 93),Z5006,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2330 45),Z5779,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3300,(R Z7269 u104 104),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,Z7712,(R u1 Z89 1)⟩,⟨(R Z1118 u24 24),Z4576,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1833,(R (R Z5292 u79 79) u106 106),Z1833,Z1833⟩,⟨(R u49 Z2579 49),Z6500,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 Z293 78),Z3858,(R Z7832 u64 64),(R u78 Z293 78)⟩,⟨(R u93 Z1293 93),Z4804,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5532,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2822,Z6742,Z2822,Z2822⟩⟩,⟨⟨Z546,Z4066,Z546,Z546⟩,⟨(R u60 Z1417 60),(R Z4926 u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2243,Z5658,Z2243,Z2243⟩,⟨Z3044,Z7016,Z3044,Z3044⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),Z4336,(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨(R u93 Z1580 93),(R Z5037 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2409 109),(R Z5849 u106 106),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3339,Z7360,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,Z7734,(R u65 Z128 65)⟩,⟨Z1161,(R Z4655 u106 106),Z1161,Z1161⟩,⟨Z1859,Z5430,Z1859,Z1859⟩,⟨(R u113 Z2617 113),Z6544,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z354,Z3882,Z354,Z354⟩,⟨Z1333,Z4827,Z1333,Z1333⟩,⟨Z2083,(R Z5567 u106 106),Z2083,Z2083⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6805 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z571 16),Z4107,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1451,Z4962,Z1451,Z1451⟩,⟨(R u60 Z2261 60),Z5704,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3072 60),Z7121,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u84 Z922 84),Z4426,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u88 Z1650 88),(R Z5216 u79 79),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6012,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3422,(R Z7387 u64 64),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,Z7558,(R u65 Z27 65)⟩,⟨(R u84 Z1023 84),Z4515,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1761,(R Z5242 u79 79),Z1761,Z1761⟩,⟨(R u113 Z2518 113),Z6200,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z185,Z3739,(R Z7773 u104 104),Z185⟩,⟨Z1200,Z4737,Z1200,Z1200⟩,⟨Z1936,Z5464,Z1936,Z1936⟩,⟨(R u113 Z2726 113),Z6632,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4007,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1368,Z4854,Z1368,Z1368⟩,⟨Z2198,Z5603,Z2198,Z2198⟩,⟨Z2942,(R Z6856 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z611,(R Z4220 u79 79),Z611,Z611⟩,⟨(R u93 Z1492 93),Z4990,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2313 109),Z5746,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3242,(R Z7169 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,Z7692,(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),Z4540,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,(R Z5264 u79 79),Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z6392,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3820,(R Z7809 u104 104),(R Z268 u14 14)⟩,⟨(R u88 Z1243 88),(R Z4774 u79 79),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R Z1973 u104 104),Z5502,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2787,(R Z6688 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z509 u106 106),Z4032,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1402,(R Z4885 u106 106),Z1402,Z1402⟩,⟨Z2230,(R Z5634 u106 106),Z2230,Z2230⟩,⟨(R u60 Z3003 60),(R Z6882 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u16 Z731 16),(R Z4252 u79 79),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5012,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z5798 u106 106),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7291 u64 64),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3641,Z7718,(R u1 Z100 1)⟩,⟨(R u88 Z1122 88),(R Z4595 u106 106),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1837,(R Z5298 u79 79),Z1837,Z1837⟩,⟨(R u49 Z2589 49),Z6512,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z314,Z3864,(R Z7841 u64 64),Z314⟩,⟨Z1311,Z4809,Z1311,Z1311⟩,⟨Z2042,Z5537,Z2042,Z2042⟩,⟨(R u103 Z2830 103),Z6753,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z558,Z4079,Z558,Z558⟩,⟨Z1425,(R Z4931 u79 79),Z1425,Z1425⟩,⟨Z2247,Z5666,Z2247,Z2247⟩,⟨(R Z3049 u124 124),Z7029,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4350,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),Z5043,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2420 109),Z5865,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3353,(R Z7369 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z141,Z3689,(R Z7742 u104 104),Z141⟩,⟨(R Z1169 u24 24),(R Z4671 u106 106),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1866 u104 104),(R Z5436 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u60 Z2636 60),(R Z6568 u64 64),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R u16 Z362 16),Z3886,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1343,Z4832,Z1343,Z1343⟩,⟨(R u109 Z2122 109),Z5573,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2871,(R Z6831 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u16 Z577 16),(R Z4194 u79 79),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1468 29),Z4968,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2277,Z5712,Z2277,Z2277⟩,⟨(R u60 Z3076 60),Z7126,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z936,(R Z4442 u106 106),Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5222 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2493 49),Z6024,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3462,Z7393,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3472,(R Z7514 u104 104),(R u1 Z15 1)⟩,⟨(R u84 Z968 84),Z4451,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5228 u79 79) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),Z6068,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3710,Z7748,(R Z164 u20 20)⟩,⟨(R u88 Z1175 88),Z4693,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u45 Z1879 45),Z5444,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u84 Z2664 84),Z6584,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z376 u24 24),(R Z3982 u79 79),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1350,Z4839,Z1350,Z1350⟩,⟨Z2150,Z5587,Z2150,Z2150⟩,⟨(R u88 Z2881 88),(R Z6838 u64 64),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u16 Z583 16),(R Z4202 u79 79),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1474 29),Z4974,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2292 u106 106) u124 124),Z5720,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7149 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3538,(R Z7589 u104 104),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R Z4526 u106 106),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R Z1788 u39 39),(R Z5249 u79 79),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2524 49),Z6252,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3762,(R Z7786 u64 64),(R u1 Z195 1)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z4742,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1946,Z5472,Z1946,Z1946⟩,⟨Z2750,(R Z6652 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z459,Z4014,Z459,Z459⟩,⟨Z1380,Z4862,Z1380,Z1380⟩,⟨Z2212,Z5611,Z2212,Z2212⟩,⟨(R u60 Z2962 60),(R (R Z6862 u64 64) u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4230 u79 79),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1501 29),Z4996,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),Z5760,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3255,Z7186,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,(R Z7704 u64 64),(R u65 Z66 65)⟩,⟨Z1095,(R Z4563 u106 106),Z1095,Z1095⟩,⟨Z1826,(R Z5273 u79 79),Z1826,Z1826⟩,⟨(R u113 Z2556 113),Z6416,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3827,Z7820,(R u78 Z282 78)⟩,⟨(R u88 Z1251 88),(R Z4780 u79 79),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨(R u103 Z2016 103),Z5516,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2808 u39 39),(R Z6705 u64 64),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z525,Z4047,Z525,Z525⟩,⟨Z1409,Z4894,Z1409,Z1409⟩,⟨Z2236,Z5643,Z2236,Z2236⟩,⟨(R u60 Z3009 60),(R Z6984 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z785 16),Z4320,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u29 Z1557 29),Z5020,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2382,Z5807,Z2382,Z2382⟩,⟨Z3319,Z7330,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,Z7725,(R u65 Z115 65)⟩,⟨(R u88 Z1134 88),Z4604,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1846,(R Z5309 u79 79),Z1846,Z1846⟩,⟨(R u113 Z2604 113),Z6528,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z332,Z3875,(R Z7847 u64 64),Z332⟩,⟨Z1322,Z4817,Z1322,Z1322⟩,⟨Z2047,Z5547,Z2047,Z2047⟩,⟨Z2841,Z6770,Z2841,Z2841⟩⟩,⟨⟨(R Z563 u79 79),Z4087,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1440,Z4954,Z1440,Z1440⟩,⟨(R u60 Z2252 60),Z5676,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3056 60),(R Z7060 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4356,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u16 Z1618 16),(R Z5208 u79 79),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u16 Z2453 16),Z5992,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3385,(R (R Z7376 u64 64) u104 104),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R Z7539 u104 104),(R u65 Z20 65)⟩,⟨Z988,Z4474,Z988,Z988⟩,⟨Z1730,(R Z5234 u79 79),Z1730,Z1730⟩,⟨(R u113 Z2511 113),Z6128,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z172,Z3718,Z7761,Z172⟩,⟨(R u88 Z1181 88),Z4706,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 Z1905 109),Z5454,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2675 u124 124),(R Z6600 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u88 Z391 88),Z3994,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1355,Z4844,Z1355,Z1355⟩,⟨Z2158,Z5593,Z2158,Z2158⟩,⟨(R Z2916 u61 61),Z6842,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z593,(R Z4207 u79 79),Z593,Z593⟩,⟨(R (R u29 Z1483 29) u61 61),Z4980,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2299 45),(R Z5733 u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7155,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,(R Z7609 u104 104),(R u1 Z37 1)⟩,⟨(R u84 Z1039 84),Z4531,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u103 Z1798 103),(R Z5254 u79 79),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2528 49),Z6284,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3773,(R Z7795 u64 64),(R u65 Z232 65)⟩,⟨(R u88 Z1236 88),Z4747,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1950,Z5480,Z1950,Z1950⟩,⟨Z2776,Z6668,Z2776,Z2776⟩⟩,⟨⟨(R u78 Z486 78),(R Z4023 u106 106),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1385,(R Z4869 u106 106),Z1385,Z1385⟩,⟨Z2219,(R Z5618 u106 106),Z2219,Z2219⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z6870,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z715 78),(R Z4235 u79 79),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5002,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2325 109),(R Z5773 u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3263,(R Z7257 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,(R Z7708 u104 104),(R u65 Z70 65)⟩,⟨Z1114,Z4572,Z1114,Z1114⟩,⟨Z1830,(R Z5280 u79 79),Z1830,Z1830⟩,⟨Z2575,Z6444,Z2575,Z2575⟩⟩,⟨⟨(R u78 Z288 78),Z3833,(R Z7826 u64 64),(R u78 Z288 78)⟩,⟨(R u93 Z1286 93),Z4801,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5525 u106 106),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2816 103),Z6726,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z536,(R Z4056 u79 79),Z536,Z536⟩,⟨Z1413,(R Z4923 u79 79),Z1413,Z1413⟩,⟨Z2240,Z5654,Z2240,Z2240⟩,⟨Z3038,(R Z7011 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u16 Z795 16),Z4328,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u29 Z1567 29),Z5025,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2394 45),(R Z5839 u106 106),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3331,Z7351,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3656,Z7730,(R u65 Z125 65)⟩,⟨Z1146,Z4619,Z1146,Z1146⟩,⟨Z1853,(R Z5424 u106 106),Z1853,Z1853⟩,⟨(R u113 Z2614 113),(R Z6537 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3879,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1329,Z4822,Z1329,Z1329⟩,⟨(R Z2052 u39 39),Z5554,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2861 u64 64),Z6777,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z567,Z4103,Z567,Z567⟩,⟨Z1445,(R Z4959 u106 106),Z1445,Z1445⟩,⟨(R u60 Z2256 60),Z5694,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3066 60),Z7096,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z906 u20 20),Z4402,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u88 Z1641 88),(R Z5212 u79 79),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R Z2482 u104 104),Z6001,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3405,Z7383,Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,(R Z7543 u104 104),(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1020 84) 88),Z4496,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1751,(R Z5238 u79 79),Z1751,Z1751⟩,⟨(R u113 Z2515 113),(R Z6168 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3735,(R Z7770 u104 104),(R u84 Z181 84)⟩,⟨Z1186,Z4719,Z1186,Z1186⟩,⟨Z1924,Z5459,Z1924,Z1924⟩,⟨(R u113 Z2708 113),(R Z6620 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z429,Z4000,Z429,Z429⟩,⟨Z1359,Z4850,Z1359,Z1359⟩,⟨Z2162,Z5599,Z2162,Z2162⟩,⟨(R u113 Z2933 113),Z6849,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z601,(R Z4215 u79 79),Z601,Z601⟩,⟨(R u93 Z1488 93),Z4985,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2305 45),Z5739,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7164,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R Z7626 u64 64),(R u1 Z42 1)⟩,⟨(R u29 Z1051 29),Z4536,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1818,(R (R Z5261 u79 79) u106 106),Z1818,Z1818⟩,⟨(R u49 Z2532 49),(R Z6372 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z250,Z3799,(R (R Z7802 u64 64) u104 104),Z250⟩,⟨(R u88 (R u84 Z1240 84) 88),(R Z4771 u79 79),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z1969,Z5494,Z1969,Z1969⟩,⟨(R Z2784 u126 126),Z6681,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u78 Z497 78),Z4028,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1395,Z4875,Z1395,Z1395⟩,⟨Z2224,Z5624,Z2224,Z2224⟩,⟨Z2999,Z6876,Z2999,Z2999⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R Z4240 u79 79),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5007,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 Z2331 45),Z5785,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3310,Z7284,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3632,Z7713,(R u1 Z90 1)⟩,⟨(R Z1119 u24 24),Z4586,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1834,(R (R Z5293 u79 79) u106 106),Z1834,Z1834⟩,⟨(R u49 Z2586 49),(R Z6501 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z296,Z3859,Z7834,Z296⟩,⟨Z1304,(R Z4806 u106 106),Z1304,Z1304⟩,⟨(R (R u103 Z2028 103) u104 104),Z5533,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2823 103),Z6743,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z547,Z4071,Z547,Z547⟩,⟨Z1419,(R Z4927 u79 79),Z1419,Z1419⟩,⟨Z2244,Z5659,Z2244,Z2244⟩,⟨(R Z3046 u124 124),Z7019,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u16 (R Z799 u14 14) 16),(R Z4342 u106 106),(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨(R u93 Z1581 93),(R Z5038 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5853,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3341,(R Z7361 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3674,Z7735,(R u65 Z129 65)⟩,⟨Z1165,(R Z4656 u106 106),Z1165,Z1165⟩,⟨Z1860,Z5432,Z1860,Z1860⟩,⟨Z2626,Z6548,Z2626,Z2626⟩⟩,⟨⟨(R u16 Z355 16),Z3883,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1336,Z4828,Z1336,Z1336⟩,⟨(R u45 Z2084 45),(R Z5568 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6809,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z573,Z4118,Z573,Z573⟩,⟨(R u84 Z1453 84),Z4965,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u60 Z2262 60),Z5708,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7122,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u84 Z923 84),Z4427,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1655 u80 80),(R Z5217 u79 79),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6016,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3427,Z7389,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3527,Z7559,(R u65 Z28 65)⟩,⟨(R u84 Z1024 84),Z4516,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1762 u106 106),(R Z5243 u79 79),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2519 113),Z6208,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3756,(R Z7774 u104 104),(R u84 Z186 84)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z4738,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1937,(R Z5466 u106 106),Z1937,Z1937⟩,⟨Z2734,Z6636,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z446 65),Z4008,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,Z4855,Z1369,Z1369⟩,⟨Z2199,Z5604,Z2199,Z2199⟩,⟨Z2946,(R Z6857 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4226 u79 79) u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1493 93),Z4991,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),Z5749,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3244,Z7170,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,Z7694,(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),Z4550,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,(R Z5267 u79 79),Z1822,Z1822⟩,⟨(R u113 Z2552 113),Z6396,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3821,(R Z7810 u104 104),(R Z269 u14 14)⟩,⟨(R u88 (R u84 Z1244 84) 88),(R Z4775 u79 79),(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨(R Z1974 u104 104),Z5505,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2789,Z6692,Z2789,Z2789⟩⟩,⟨⟨Z512,Z4034,Z512,Z512⟩,⟨Z1404,(R Z4888 u106 106),Z1404,Z1404⟩,⟨Z2231,(R Z5637 u106 106),Z2231,Z2231⟩,⟨(R u60 Z3004 60),(R Z6900 u64 64),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨Z750,Z4314,Z750,Z750⟩,⟨Z1553,(R Z5014 u106 106),Z1553,Z1553⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z5801 u106 106),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R Z3314 u126 126),(R Z7312 u104 104),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3642,Z7720,(R u1 Z101 1)⟩,⟨(R u88 Z1124 88),(R Z4596 u106 106),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1838,(R Z5299 u79 79),Z1838,Z1838⟩,⟨(R u49 Z2590 49),Z6516,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z317,Z3866,(R Z7842 u64 64),Z317⟩,⟨Z1315,Z4812,Z1315,Z1315⟩,⟨Z2043,Z5541,Z2043,Z2043⟩,⟨(R u103 Z2832 103),(R Z6756 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z559 u79 79),Z4080,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u60 Z1426 60),(R Z4932 u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2248 60),Z5667,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3050 u124 124),(R Z7030 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4351,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1594 93),Z5046,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5968,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3355,(R Z7371 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z154,Z3691,(R Z7743 u104 104),Z154⟩,⟨(R Z1170 u24 24),Z4675,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1867 u104 104),Z5438,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u60 Z2639 60),(R Z6572 u104 104),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u16 Z364 16),Z3973,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1345,Z4833,Z1345,Z1345⟩,⟨(R u109 Z2128 109),Z5576,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u88 Z2873 88),Z6832,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u16 Z578 16),(R Z4195 u79 79),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1469 29),Z4969,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2286,Z5713,Z2286,Z2286⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7127 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4443 u106 106),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5223 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2494 49),(R Z6028 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3463,Z7395,Z3463,Z3463⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38578 ok38578)
