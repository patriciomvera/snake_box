import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s16991 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117659421818926) (lf 57349) (lf 57349)) (node (lf 8412670170696942895236) (lf 129751902421006) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7315742763) (lf 3539325)) (node (node (lf 3020005381) (lf 17046683712) (lf 3020005381) (lf 3020005381)) (node (lf 8707800064226900869260) (lf 13288276038) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 141303419314385) (lf 963886881576763476)) (node (node (lf 319523) (lf 1269782) (lf 319523) (lf 319523)) (lf 122060220809414) (lf 3187075) (lf 112159850332176)) (node (node (lf 133052920774802) (lf 127550328307720) (lf 133052920774802) (lf 133052920774802)) (lf 1990887) (lf 3547567) (lf 442408))) (node (node (node (lf 1089541) (lf 123151745286196) (lf 1089541) (lf 1089541)) (node (lf 57729259987013) (lf 13153894422) (lf 57729259987013) (lf 57729259987013)) (lf 7315497005) (lf 94568939094056)) (node (node (lf 9961448974183116652550) (lf 8855401035659521736776) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 114912724066449) (lf 130857453863016) (lf 114912724066449) (lf 114912724066449)) (lf 7852564533) (lf 8855148803294062952464)) (node (node (lf 1026915284114751620) (lf 15838961772) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1810635) (lf 3211529) (lf 1080950779504033822)) (node (node (lf 1564827) (lf 13288128520) (lf 1564827) (lf 1564827)) (lf 16443580645) (lf 3424597) (lf 783720896652492844))) (node (node (node (lf 2617319431) (lf 1080980466318344244) (lf 2617319431) (lf 2617319431)) (node (lf 57729796874249) (lf 11006574628) (lf 57729796874249) (lf 57729796874249)) (lf 69826572574767) (lf 112155286855744)) (node (node (lf 14026940559) (lf 123159664394326) (lf 14026940559) (lf 14026940559)) (node (lf 14295916691) (lf 140750642413636) (lf 14295916691) (lf 14295916691)) (lf 16577781975) (lf 783705503489703952)) (node (node (lf 3154485291) (lf 1130533261996294212) (lf 3154485291) (lf 3154485291)) (lf 1826911) (lf 3359007) (lf 963857187447685150)) (node (node (lf 8523341871) (lf 140750776483848) (lf 8523341871) (lf 8523341871)) (lf 7986798631) (lf 3514795) (lf 963864884029161516))) (node (node (node (lf 9740205152082650513412) (lf 17046683702) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59928551710733) (lf 17181229094) (lf 59928551710733) (lf 59928551710733)) (lf 1144045712696983726) (lf 1008918479804039244)) (node (node (lf 1302683) (lf 10402594824) (lf 1302683) (lf 1302683)) (node (lf 134155184283858) (lf 1062963868517204048) (lf 134155184283858) (lf 134155184283858)) (lf 3113068) (lf 79169132609552)) (node (node (lf 1062952877763674252) (lf 138004547862616) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 193520556818512) (lf 3457325) (lf 116558836432926)) (node (node (lf 1663171) (lf 91268860657676) (lf 1663171) (lf 1663171)) (lf 13282160193960349040712) (lf 3309935) (lf 918829986595913774)))) (node (node (node (node (lf 1106053) (lf 7896161322331974303790) (lf 1106053) (lf 1106053)) (node (lf 12027736542807803314182) (lf 140747018534926) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16040943819) (lf 3506559)) (node (node (lf 112711552835717) (lf 1008923970718318656) (lf 112711552835717) (lf 112711552835717)) (node (lf 1712209) (lf 13959364688) (lf 1712209) (lf 1712209)) (lf 1153054011731837136) (lf 1080987066810892384)) (node (node (lf 1368227) (lf 11141341222) (lf 1368227) (lf 1368227)) (lf 53332287348821) (lf 3260675) (lf 117657408552976)) (node (node (lf 65424633258007) (lf 11006148616) (lf 65424633258007) (lf 65424633258007)) (lf 1990851) (lf 3342661) (lf 524328))) (node (node (node (lf 4630585349) (lf 1080973869248479284) (lf 4630585349) (lf 4630585349)) (node (lf 44535120453641) (lf 16509747222) (lf 44535120453641) (lf 44535120453641)) (lf 130307900154029) (lf 116561319460904)) (node (node (lf 96217938911367) (lf 131955086458956) (lf 96217938911367) (lf 96217938911367)) (node (lf 132506252353737) (lf 135255768875116) (lf 132506252353737) (lf 132506252353737)) (lf 16443547861) (lf 79168327188496)) (node (node (lf 56628540203047) (lf 16846323828) (lf 56628540203047) (lf 56628540203047)) (lf 1827019) (lf 3178765) (lf 94568603549726)) (node (node (lf 2056363) (lf 15972810760) (lf 2056363) (lf 2056363)) (lf 15906676933) (lf 3211609) (lf 94562295382060))) (node (node (node (lf 4764917767) (lf 112155286831158) (lf 4764917767) (lf 4764917767)) (node (lf 128107132035271) (lf 134151425392676) (lf 128107132035271) (lf 128107132035271)) (lf 140203907735787) (lf 123158389325888)) (node (node (lf 115460667555987) (lf 139653010145376) (lf 115460667555987) (lf 115460667555987)) (node (lf 1744981) (lf 1153051260133146692) (lf 1744981) (lf 1744981)) (lf 17249001705) (lf 7527055287578597376016)) (node (node (lf 15772000427) (lf 1130517868967493702) (lf 15772000427) (lf 15772000427)) (lf 8523604055) (lf 3195173) (lf 900806791725056030)) (node (node (lf 17114325151) (lf 140751447654408) (lf 17114325151) (lf 17114325151)) (lf 15638257863) (lf 3228003) (lf 8855355984270085161004))) (node (node (node (lf 5033271307) (lf 13422362688) (lf 5033271307) (lf 5033271307)) (node (lf 12249124497688531386436) (lf 8560226090190170095654) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 62129856913489) (lf 1144026468625399884)) (node (node (lf 2326548) (lf 138004547862536) (lf 2326548) (lf 2326548)) (node (lf 1761367) (lf 140753058463832) (lf 1761367) (lf 1761367)) (lf 141304358953199) (lf 1143993478645465104)) (node (node (lf 61026049777679) (lf 1130537662458789992) (lf 61026049777679) (lf 61026049777679)) (lf 17248821471) (lf 3359031) (lf 139648580960286)) (node (node (lf 97926681079912863791333380) (lf 134149814779916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13282160193960348811304) (lf 3228021) (lf 1144009971319881774)))) (node (node (node (node (lf 1138823) (lf 4295409716) (lf 1138823) (lf 1138823)) (node (lf 1035945575462789314) (lf 720916) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7584194667) (lf 918813493921603600)) (node (node (lf 918828891447050372) (lf 7822338331533634011208) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62127843418129) (lf 134154378182736) (lf 62127843418129) (lf 62127843418129)) (lf 7718199347) (lf 6346391609265000529936)) (node (node (lf 88255274378863047984037892) (lf 13288824902) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1549291054346977364) (lf 3416479) (lf 8855391997673941401616)) (node (node (lf 11437512784544503578646) (lf 1062939679260966920) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 7047258181) (lf 3342663) (lf 13690830888))) (node (node (node (lf 2483200005) (lf 1080976068271767604) (lf 2483200005) (lf 2483200005)) (node (lf 48933703852101) (lf 140751447654422) (lf 48933703852101) (lf 48933703852101)) (lf 130307497500845) (lf 918841537910636588)) (node (node (lf 783713206245908614) (lf 9371909871923351961676) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1008921229187940496) (lf 7674737355146901635140) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 69826975162455) (lf 9664004112)) (node (node (lf 126455515504802) (lf 2097403) (lf 126455515504802) (lf 126455515504802)) (lf 1728667) (lf 3178773) (lf 95668115193886)) (node (node (lf 4362592311) (lf 936856480001851400) (lf 4362592311) (lf 4362592311)) (lf 15369543845) (lf 3359067) (lf 1144008871808237612))) (node (node (node (lf 13355835527) (lf 13422362678) (lf 13355835527) (lf 13355835527)) (node (lf 127557309112518) (lf 1062939679261392932) (lf 127557309112518) (lf 127557309112518)) (lf 140203907735727) (lf 963880284506996808)) (node (node (lf 10182981059645083369476) (lf 8855446079352376918102) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 64327403610133) (lf 8560226107782356140102) (lf 64327403610133) (lf 64327403610133)) (lf 2105589) (lf 79168461504528)) (node (node (lf 59926403964941) (lf 140750777180230) (lf 59926403964941) (lf 59926403964941)) (lf 17114603743) (lf 3162407) (lf 1144001175226941470)) (node (node (lf 21475369022) (lf 1062977062656868360) (lf 21475369022) (lf 21475369022)) (lf 16040911015) (lf 3178857) (lf 123156845821996))) (node (node (node (lf 11476787339) (lf 13690830912) (lf 11476787339) (lf 11476787339)) (node (lf 130305886871749) (lf 8707908129171172032550) (lf 130305886871749) (lf 130305886871749)) (lf 132507192107241) (lf 14362001475)) (node (node (lf 1288081174635470862) (lf 936833944040112140) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 48934106488855) (lf 1153056760107286632) (lf 48934106488855) (lf 48934106488855)) (lf 9445881521099197104318) (lf 954842291477413904)) (node (node (lf 855780147877691534) (lf 891789696731021320) (lf 855780147877691534) (lf 855780147877691534)) (lf 1153045214564942032) (lf 3506491) (lf 9371954882630858309662)) (node (node (lf 112713432342661) (lf 936825694213242892) (lf 112713432342661) (lf 112713432342661)) (lf 15638257865) (lf 3187075) (lf 1080959575597252654)))) (node (node (node (node (lf 1204363) (lf 109955995140148) (lf 1204363) (lf 1204363)) (node (lf 1035945575395639430) (lf 129749620555796) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7584194605) (lf 1008913528579162128)) (node (node (lf 17043571204103) (lf 131954818023496) (lf 17043571204103) (lf 17043571204103)) (node (lf 62128917192721) (lf 16375513176) (lf 62128917192721) (lf 62128917192721)) (lf 16309182643) (lf 7379409277394614468624)) (node (node (lf 94569074278532) (lf 1269848) (lf 94569074278532) (lf 94569074278532)) (lf 778315) (lf 3358983) (lf 86865042800670)) (node (node (lf 1548459) (lf 91265370996744) (lf 1548459) (lf 1548459)) (lf 7315693605) (lf 3342667) (lf 16107044904))) (node (node (node (lf 13221798021) (lf 15033172020) (lf 13221798021) (lf 13221798021)) (node (lf 48933166948361) (lf 1153012775078117412) (lf 48933166948361) (lf 48933166948361)) (lf 1080994217999302828) (lf 1597492)) (node (node (lf 44531361898505) (lf 117661971955796) (lf 44531361898505) (lf 44531361898505)) (node (lf 1728595) (lf 8707800059272789360708) (lf 1728595) (lf 1728595)) (lf 17114783987) (lf 7527046280379342618640)) (node (node (lf 57727112241189) (lf 1130517868833275972) (lf 57727112241189) (lf 57727112241189)) (lf 15101305045) (lf 3391773) (lf 10603626526)) (node (node (lf 4228309039) (lf 140750642249736) (lf 4228309039) (lf 4228309039)) (lf 7047274535) (lf 3318163) (lf 900814488306450476))) (node (node (node (lf 40134926016521) (lf 1144026463994478646) (lf 40134926016521) (lf 40134926016521)) (node (lf 13758980235) (lf 114360350015526) (lf 13758980235) (lf 13758980235)) (lf 9372026984762366017710) (lf 963882476215304227)) (node (node (lf 47830836371463) (lf 138001863180296) (lf 47830836371463) (lf 47830836371463)) (node (lf 134704470319301) (lf 1153049061244076102) (lf 134704470319301) (lf 134704470319301)) (lf 2089211) (lf 9664102416)) (node (node (lf 130303739076749) (lf 1044949473161969744) (lf 130303739076749) (lf 130303739076749)) (lf 17114587295) (lf 3326247) (lf 112160789856286)) (node (node (lf 614467) (lf 140753461166088) (lf 614467) (lf 614467)) (lf 9076870068535266164902) (lf 3178861) (lf 95661135921198))) (node (node (node (lf 3020005387) (lf 14227767360) (lf 3020005387) (lf 3020005387)) (node (lf 130306960629957) (lf 13154058308) (lf 130306960629957) (lf 130306960629957)) (lf 141303419363537) (lf 15033983072)) (node (node (lf 1843345) (lf 747682759824424974) (lf 1843345) (lf 1843345)) (lf 103367511432038939215151126) (lf 141304358904033) (lf 109960827043856)) (node (node (lf 1071961176664227982) (lf 9529573384) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1925349) (lf 3440961) (lf 4295393320)) (node (node (lf 117111747289221) (lf 140746884317196) (lf 117111747289221) (lf 117111747289221)) (lf 16175145161) (lf 3416479) (lf 112161863598126))))) (node (node (node (node (node (lf 90117) (lf 123156980039726) (lf 90117) (lf 90117)) (node (lf 8412670172895966150788) (lf 17181032462) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449960523) (lf 3359103)) (node (node (lf 5167751181) (lf 1008922871206674496) (lf 5167751181) (lf 5167751181)) (node (lf 8707854109071898132620) (lf 127556637229126) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9445818464107210014928) (lf 1008922877850550356)) (node (node (lf 352291) (lf 138004279394326) (lf 352291) (lf 352291)) (lf 135254830145746) (lf 3195139) (lf 8855355968876922372112)) (node (node (lf 64324987412501) (lf 129749619998728) (lf 64324987412501) (lf 64324987412501)) (lf 1892547) (lf 3195205) (lf 131948911968296))) (node (node (node (lf 872488965) (lf 131948912050228) (lf 872488965) (lf 872488965)) (node (lf 40136939708425) (lf 13288128534) (lf 40136939708425) (lf 40136939708425)) (lf 110016382146554406048989228) (lf 109955995164712)) (node (node (lf 96216999387275) (lf 116561923440716) (lf 96216999387275) (lf 96216999387275)) (node (lf 132506252353741) (lf 134155988795496) (lf 132506252353741) (lf 132506252353741)) (lf 7852433461) (lf 9371657637358869921808)) (node (node (lf 30239724216359) (lf 15973179502) (lf 30239724216359) (lf 30239724216359)) (lf 2056413) (lf 3260681) (lf 1144001175226744862)) (node (node (lf 2056383) (lf 13959299080) (lf 2056383) (lf 2056383)) (lf 15638241477) (lf 3539285) (lf 783720897457799212))) (node (node (node (lf 4764803079) (lf 1144030862041055284) (lf 4764803079) (lf 4764803079)) (node (lf 57730333745161) (lf 127554355527716) (lf 57730333745161) (lf 57730333745161)) (lf 69826438324271) (lf 524323)) (node (node (lf 14026940557) (lf 131955757547606) (lf 14026940557) (lf 14026940557)) (node (lf 16309215443) (lf 8707908145663846449220) (lf 16309215443) (lf 16309215443)) (lf 1144050111280365782) (lf 783705503623921680)) (node (node (lf 7181033515) (lf 140750642962500) (lf 7181033515) (lf 7181033515)) (lf 6510338135) (lf 3408159) (lf 1008893184392478750)) (node (node (lf 8523341855) (lf 114355115524104) (lf 8523341855) (lf 8523341855)) (lf 6912794663) (lf 3539297) (lf 109962706092076))) (node (node (node (lf 9740205152083120300038) (lf 1080987063388209206) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 44535388872717) (lf 882796792335859750) (lf 44535388872717) (lf 44535388872717)) (lf 1974385) (lf 1080976068271767587)) (node (node (lf 1269907) (lf 16845045768) (lf 1269907) (lf 1269907)) (node (lf 134154714497220) (lf 140751447720016) (lf 134154714497220) (lf 134154714497220)) (lf 25502318700) (lf 900799095143579664)) (node (node (lf 1062952877763625100) (lf 17181139032) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 193520556769360) (lf 3359023) (lf 117658348077086)) (node (node (lf 1728707) (lf 114358605185036) (lf 1728707) (lf 1728707)) (lf 13282160193960349040680) (lf 3408241) (lf 11677384750)))) (node (node (node (node (lf 1138821) (lf 9371900848231422787630) (lf 1138821) (lf 1138821)) (node (lf 98531217821732469624815622) (lf 180244) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040943787) (lf 10939293736)) (node (node (lf 774698310208405636) (lf 1080981565829988416) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 53331750395977) (lf 127557308317776) (lf 53331750395977) (lf 53331750395977)) (lf 1153054011731804368) (lf 1080987068958376032)) (node (node (lf 1400995) (lf 16845684774) (lf 1400995) (lf 1400995)) (lf 48934106603593) (lf 3293443) (lf 123154966773776)) (node (node (lf 65424633159703) (lf 882795691481792520) (lf 65424633159703) (lf 65424633159703)) (lf 8929278100447367282850) (lf 3162439) (lf 116553870213160))) (node (node (node (lf 1409392645) (lf 1144024264971190324) (lf 1409392645) (lf 1409392645)) (node (lf 57730333745223) (lf 2097174) (lf 57730333745223) (lf 57730333745223)) (lf 132507057823949) (lf 123158389325864)) (node (node (lf 711647915559436422) (lf 139651667968076) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 123709085524113) (lf 134156391448686) (lf 123709085524113) (lf 123709085524113)) (lf 134706416615636) (lf 79168461406224)) (node (node (lf 56628003266567) (lf 16510050422) (lf 56628003266567) (lf 56628003266567)) (lf 1826971) (lf 3162383) (lf 8855211861385427648542)) (node (node (lf 9224227824150015983770) (lf 16375513096) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 15906676901) (lf 3277145) (lf 11543150636))) (node (node (node (lf 4765048839) (lf 524342) (lf 4765048839) (lf 4765048839)) (node (lf 1044949476249747652) (lf 135250937036836) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 132507192090799) (lf 918844280247222339)) (node (node (lf 3556941843) (lf 139654083887216) (lf 3556941843) (lf 3556941843)) (node (lf 64327135158293) (lf 1153055658179723332) (lf 64327135158293) (lf 64327135158293)) (lf 2105591) (lf 95667175669776)) (node (node (lf 15772016811) (lf 108862053744710) (lf 15772016811) (lf 15772016811)) (lf 6376054815) (lf 3260709) (lf 918821190502973470)) (node (node (lf 21475369022) (lf 127550328864776) (lf 21475369022) (lf 21475369022)) (lf 15638257831) (lf 3260771) (lf 9371864818334892130348))) (node (node (node (lf 5033287691) (lf 954873077803057216) (lf 5033287691) (lf 5033287691)) (node (lf 12248998395249496195084) (lf 1044926379995103270) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 62129722695761) (lf 14227767363)) (node (node (lf 2326540) (lf 17181138952) (lf 2326540) (lf 2326540)) (node (lf 65426915254355) (lf 140753326932056) (lf 65426915254355) (lf 65426915254355)) (lf 9445881521099734106334) (lf 900799095143661584)) (node (node (lf 11142328842320922066958) (lf 140753058881640) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 15101305041) (lf 3424567) (lf 9371900839435329765406)) (node (node (lf 97926681115941660810297348) (lf 17181016076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13282160193960214593576) (lf 3252619) (lf 918829986595995694)))) (node (node (node (node (lf 1204359) (lf 442420) (lf 1204359) (lf 1204359)) (node (lf 963880284776317062) (lf 107758045659156) (lf 963880284776317062) (lf 963880284776317062)) (lf 7315742797) (lf 9664225296)) (node (node (lf 918828891648401540) (lf 116561655005256) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 62128917192777) (lf 135253889826896) (lf 62128917192777) (lf 62128917192777)) (lf 16577896691) (lf 6420178585559972954128)) (node (node (lf 88255274414891845003001860) (lf 16845946950) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1549287205854937160) (lf 3482023) (lf 9371900831738748370960)) (node (node (lf 516139) (lf 140748494503944) (lf 516139) (lf 516139)) (lf 7047258149) (lf 3162443) (lf 14227767336))) (node (node (node (lf 4630683653) (lf 1144026463994478644) (lf 4630683653) (lf 4630683653)) (node (lf 57729796874309) (lf 129749620555798) (lf 57729796874309) (lf 57729796874309)) (lf 1080994218402152652) (lf 11544059948)) (node (node (lf 1187857) (lf 8855446073854818779212) (lf 1187857) (lf 1187857)) (node (lf 1080978823225868432) (lf 1153030369411907652) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 69826975031351) (lf 1143993478645350416)) (node (node (lf 126455045701766) (lf 891820488761327684) (lf 126455045701766) (lf 126455045701766)) (lf 2056395) (lf 3277077) (lf 7822203200455068467230)) (node (node (lf 4362592303) (lf 107758045659144) (lf 4362592303) (lf 4362592303)) (lf 9003074085041038983332) (lf 3391835) (lf 94562295398444))) (node (node (node (lf 13356032135) (lf 1080973869248479286) (lf 13356032135) (lf 13356032135)) (node (lf 127557309112516) (lf 140748494929956) (lf 127557309112516) (lf 127557309112516)) (lf 140203773485231) (lf 13690830883)) (node (node (lf 30238650327059) (lf 9372026976508780085344) (lf 30238650327059) (lf 30238650327059)) (node (lf 64327135043605) (lf 1153035867104346182) (lf 64327135043605) (lf 64327135043605)) (lf 2007273) (lf 79169132593168)) (node (node (lf 59926403915789) (lf 140754334302278) (lf 59926403915789) (lf 59926403915789)) (lf 15101321375) (lf 3211559) (lf 7527172388865490616350)) (node (node (lf 2621505) (lf 140753058463752) (lf 2621505) (lf 2621505)) (lf 16577781959) (lf 3211625) (lf 131952938975276))) (node (node (node (lf 7453250302387237781643) (lf 954875276826345536) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130306155323589) (lf 1153049059096592422) (lf 130306155323589) (lf 130306155323589)) (lf 141303419363565) (lf 14362894422)) (node (node (lf 999903581552459918) (lf 1130517865075179532) (lf 999903581552459918) (lf 999903581552459918)) (lf 65426915254295) (lf 9408965512754617893054) (lf 1080943082922835984)) (node (node (lf 1071961176664260774) (lf 76971719622664) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 843877) (lf 3350935) (lf 918828887084204072)) (node (node (lf 125908377215173) (lf 1153035863212032012) (lf 125908377215173) (lf 125908377215173)) (lf 16175145189) (lf 3219847) (lf 1144009971319963694)))) (node (node (node (node (lf 1597579) (lf 112155286831156) (lf 1597579) (lf 1597579)) (node (lf 1646665) (lf 140753058463764) (lf 1646665) (lf 1646665)) (lf 62129722466349) (lf 10603749406)) (node (node (lf 25840603766799) (lf 139651399532616) (lf 25840603766799) (lf 25840603766799)) (node (lf 12396716465226405969936) (lf 16509747288) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 9224480056519836713138) (lf 7526983229984559317008)) (node (node (lf 125355869642914) (lf 2056280) (lf 125355869642914) (lf 125355869642914)) (lf 190221820510282) (lf 3383707) (lf 86865713889310)) (node (node (lf 1548443) (lf 1062940778772611080) (lf 1548443) (lf 1548443)) (lf 7852564549) (lf 3457357) (lf 17046683688))) (node (node (node (lf 1105927) (lf 16107044916) (lf 1105927) (lf 1105927)) (node (lf 57729259970569) (lf 107763145932836) (lf 57729259970569) (lf 57729259970569)) (lf 1957999) (lf 116561319460916)) (node (node (lf 44531361882121) (lf 123159530176596) (lf 44531361882121) (lf 44531361882121)) (node (lf 5839167571) (lf 1153035866970128452) (lf 5839167571) (lf 5839167571)) (lf 16577880279) (lf 94567664025616)) (node (node (lf 57727112241161) (lf 107762542116932) (lf 57727112241161) (lf 57727112241161)) (lf 15101305037) (lf 3473693) (lf 1144001175226843166)) (node (node (lf 4228309023) (lf 936857579513495560) (lf 4228309023) (lf 4228309023)) (lf 7986864231) (lf 3375457) (lf 918828887084367916))) (node (node (node (lf 9740061023700435124228) (lf 14362001462) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1053954476615417994) (lf 11140792358) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1080995317913796782) (lf 963882476215304259)) (node (node (lf 47832447049751) (lf 138001997414408) (lf 47832447049751) (lf 47832447049751)) (node (lf 134705007206597) (lf 1153051260267364422) (lf 134705007206597) (lf 134705007206597)) (lf 2056435) (lf 954842291477315600)) (node (node (lf 846771849111306380) (lf 1130531063778312272) (lf 846771849111306380) (lf 846771849111306380)) (lf 1843297) (lf 3457321) (lf 7896125284738862252062)) (node (node (lf 680003) (lf 140753863868424) (lf 680003) (lf 680003)) (lf 1908841) (lf 3244397) (lf 11677368366))) (node (node (node (lf 1140957189) (lf 14362001472) (lf 1140957189) (lf 1140957189)) (node (lf 130305886822541) (lf 127556503011396) (lf 130305886822541) (lf 130305886822541)) (lf 141303419347177) (lf 17046683715)) (node (node (lf 15033680016) (lf 10403037198) (lf 15033680016) (lf 15033680016)) (lf 135804116164807) (lf 17248952545) (lf 7822320286348798918672)) (node (node (lf 3691421747) (lf 163848) (lf 3691421747) (lf 3691421747)) (lf 1990885) (lf 3473729) (lf 426024)) (node (node (lf 8412670172896167502018) (lf 1153049057351761932) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1080992019110461640) (lf 3441021) (lf 7896125293534955274286))))) (node (node (node (node (node (lf 548871) (lf 131953073193006) (lf 548871) (lf 548871)) (node (lf 1630279) (lf 1153029266276384782) (lf 1630279) (lf 1630279)) (lf 16040960235) (lf 3383707)) (node (node (lf 81000834017446539126980612) (lf 1080980466318344256) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707854107422429315212) (lf 135253218738246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1153054011731837160) (lf 1080980471888609364)) (node (node (lf 417827) (lf 11007123492) (lf 417827) (lf 417827)) (lf 135254360342726) (lf 3219847) (lf 9371864802941729341456)) (node (node (lf 64324987297813) (lf 17180033032) (lf 64324987297813) (lf 64324987297813)) (lf 1990891) (lf 3260741) (lf 139646432886824))) (node (node (node (lf 1409359877) (lf 139646432968756) (lf 1409359877) (lf 1409359877)) (node (lf 48933703852103) (lf 13959299094) (lf 48933703852103) (lf 48933703852103)) (lf 132507057873101) (lf 1335336)) (node (node (lf 96216999387271) (lf 117661435084876) (lf 96216999387271) (lf 96216999387271)) (node (lf 123709085556881) (lf 17181769832) (lf 123709085556881) (lf 123709085556881)) (lf 13724904574675183108148) (lf 774698303698042896)) (node (node (lf 56628540153895) (lf 16846274670) (lf 56628540153895) (lf 56628540153895)) (lf 1810587) (lf 3293449) (lf 7379472335485979164702)) (node (node (lf 2056371) (lf 720904) (lf 2056371) (lf 2056371)) (lf 15638241445) (lf 3490135) (lf 7527055302971760164908))) (node (node (node (lf 1543626759) (lf 1144031961552699444) (lf 1543626759) (lf 1543626759)) (node (lf 114912455614661) (lf 129753378816036) (lf 114912455614661) (lf 114912455614661)) (lf 69826438291503) (lf 548928)) (node (node (lf 114358941237388) (lf 139652339056726) (lf 114358941237388) (lf 114358941237388)) (node (lf 14430134419) (lf 1153049061109858372) (lf 14430134419) (lf 14430134419)) (lf 17249001717) (lf 783705504295010320)) (node (node (lf 90068884478223274941366282) (lf 140754334285892) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 8523620447) (lf 3490079) (lf 1080950779504148510)) (node (node (lf 12819226783) (lf 1044949469739221000) (lf 12819226783) (lf 12819226783)) (lf 16040927463) (lf 3162467) (lf 112161729380396))) (node (node (node (lf 9740205152083120300036) (lf 1144037459110920246) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 59928820162573) (lf 8707745999584586399782) (lf 59928820162573) (lf 59928820162573)) (lf 62129856946281) (lf 1080976068271767619)) (node (node (lf 1269899) (lf 127553751547912) (lf 1269899) (lf 1269899)) (node (lf 1098999269653364932) (lf 1153056758496673872) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1720444884563509310) (lf 9664118800)) (node (node (lf 1433647) (lf 17181925464) (lf 1433647) (lf 1433647)) (lf 141302345490641) (lf 3277107) (lf 123155906297886)) (node (node (lf 1613893) (lf 127552744914956) (lf 1613893) (lf 1613893)) (lf 108807456308923179341512744) (lf 3457393) (lf 954858784151748654)))) (node (node (node (node (lf 1204357) (lf 8855401021365870575662) (lf 1204357) (lf 1204357)) (node (lf 127008023060679) (lf 11006148628) (lf 127008023060679) (lf 127008023060679)) (lf 9224444023324234301610) (lf 89619861667856)) (node (node (lf 918813498284261508) (lf 1080987063388209216) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 62128917192781) (lf 129756331606096) (lf 62128917192781) (lf 62128917192781)) (lf 1153054011597586640) (lf 1144037459110920227)) (node (node (lf 1466531) (lf 13154607172) (lf 1466531) (lf 1466531)) (lf 53332287348809) (lf 3326211) (lf 131951059927056)) (node (node (lf 11437260579116744491030) (lf 891802890870751240) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7315726437) (lf 3211591) (lf 13422362664))) (node (node (node (lf 2483134469) (lf 13690830900) (lf 2483134469) (lf 2483134469)) (node (lf 48933166964745) (lf 1062957271447273494) (lf 48933166964745) (lf 48933166964745)) (lf 132507057823917) (lf 94562295316515)) (node (node (lf 783705509597364358) (lf 8265096220299510841420) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 132505178546321) (lf 17181818990) (lf 132505178546321) (lf 132505178546321)) (lf 2023543) (lf 79169132494864)) (node (node (lf 88859811084653856798556166) (lf 16846340214) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1728715) (lf 3244303) (lf 783713200205316126)) (node (node (lf 1548460) (lf 2097160) (lf 1548460) (lf 1548460)) (lf 16443547845) (lf 3293529) (lf 1008900880973856812))) (node (node (node (lf 79187223900077411688054791) (lf 116553870213174) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 114362699792580) (lf 17181212708) (lf 114362699792580) (lf 114362699792580)) (lf 140203907735783) (lf 13422362659)) (node (node (lf 3556941829) (lf 9371909876321398472788) (lf 3556941829) (lf 3556941829)) (node (lf 64327403610181) (lf 1153056757691367492) (lf 64327403610181) (lf 64327403610181)) (lf 2023657) (lf 7822203192758487072784)) (node (node (lf 8633859947400709554314) (lf 138001997561926) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 8523603999) (lf 3309861) (lf 10603724830)) (node (node (lf 21475369022) (lf 129749620555784) (lf 21475369022) (lf 21475369022)) (lf 16577847527) (lf 3309923) (lf 116559775957036))) (node (node (node (lf 9597722763) (lf 1080973869248479296) (lf 9597722763) (lf 9597722763)) (node (lf 12249124497688531386380) (lf 1062940778773020710) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1657386792662171728) (lf 14228676692)) (node (node (lf 1302559) (lf 738675560435449868) (lf 1302559) (lf 1302559)) (node (lf 48934106587159) (lf 140753998102616) (lf 48934106587159) (lf 48934106587159)) (lf 9445881521099734106302) (lf 918813493921579024)) (node (node (lf 11142328850567594819598) (lf 9395339272) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 17248821469) (lf 3359035) (lf 8855401012569777553438)) (node (node (lf 117111747322053) (lf 882782498684698636) (lf 117111747322053) (lf 117111747322053)) (lf 16175145191) (lf 3342711) (lf 11677466670)))) (node (node (node (node (lf 1335431) (lf 131948911968308) (lf 1335431) (lf 1335431)) (node (lf 1035937878814244998) (lf 1044942872669356052) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7584194661) (lf 954870333050617872)) (node (node (lf 1171471) (lf 117661166649416) (lf 1171471) (lf 1171471)) (node (lf 53331750363153) (lf 17181573200) (lf 53331750363153) (lf 53331750363153)) (lf 16443662547) (lf 711647909451644944)) (node (node (lf 88255274414894044026257412) (lf 13959913552) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1549291054346977352) (lf 3514795) (lf 9372026932528314974224)) (node (node (lf 172627486720042) (lf 11140382728) (lf 172627486720042) (lf 172627486720042)) (lf 7852630117) (lf 3244363) (lf 14362001448))) (node (node (node (lf 11074117765) (lf 14227767348) (lf 11074117765) (lf 11074117765)) (node (lf 44535120437257) (lf 91270471270436) (lf 44535120437257) (lf 44535120437257)) (lf 1080994218402152620) (lf 11677491246)) (node (node (lf 9346855575561) (lf 9371954907919625748556) (lf 9346855575561) (lf 9346855575561)) (node (lf 1080987069898653840) (lf 936856480538820676) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 65427854778423) (lf 774698304234946576)) (node (node (lf 1035923583015338118) (lf 1130512371275055172) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1663131) (lf 3277079) (lf 7895990176750040891422)) (node (node (lf 4362592287) (lf 1044942872669356040) (lf 4362592287) (lf 4362592287)) (lf 7986815079) (lf 3490139) (lf 900814488306368556))) (node (node (node (lf 22541129293831) (lf 13690830902) (lf 22541129293831) (lf 22541129293831)) (node (lf 12175328511995280900106) (lf 8707908128071660404772) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 140203773452463) (lf 13691805772)) (node (node (lf 47830836371475) (lf 1269768) (lf 47830836371475) (lf 47830836371475)) (node (lf 12544308436063486623764) (lf 1044943972181147718) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2105577) (lf 900799095143563280)) (node (node (lf 1351139264859291684) (lf 114359611883600) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 17114587351) (lf 3260711) (lf 109961766567966)) (node (node (lf 565315) (lf 1099008059235991560) (lf 565315) (lf 565315)) (lf 16577781927) (lf 3309929) (lf 139649520484396))) (node (node (node (lf 1155085) (lf 1080976068271767616) (lf 1155085) (lf 1155085)) (node (lf 114912724033677) (lf 108864805060676) (lf 114912724033677) (lf 114912724033677)) (lf 132507192107217) (lf 15033172003)) (node (node (lf 1302673) (lf 85221547114508) (lf 1302673) (lf 1302673)) (lf 65426781003799) (lf 17249067249) (lf 1143993478645547024)) (node (node (lf 1071952929991475342) (lf 1044912086343319560) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 106994141370981130044981282) (lf 3375425) (lf 11677319208)) (node (node (lf 117111478853765) (lf 1044912086343942156) (lf 117111478853765) (lf 117111478853765)) (lf 132506789388489) (lf 3375485) (lf 109962840309806)))) (node (node (node (node (lf 1597587) (lf 524340) (lf 1597587) (lf 1597587)) (node (lf 44535120453701) (lf 11006148630) (lf 44535120453701) (lf 44535120453701)) (lf 7315693645) (lf 13087522846)) (node (node (lf 25840603750411) (lf 8855392028460266979400) (lf 25840603750411) (lf 25840603750411)) (node (lf 123709085556937) (lf 2097240) (lf 123709085556937) (lf 123709085556937)) (lf 2007157) (lf 86871082516496)) (node (node (lf 1026915284114751620) (lf 15570526312) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1827037) (lf 3490055) (lf 918821190502776862)) (node (node (lf 2056381) (lf 140748628738056) (lf 2056381) (lf 2056381)) (lf 7852564517) (lf 3490125) (lf 1080980466318344232))) (node (node (node (lf 1006706695) (lf 17046683700) (lf 1006706695) (lf 1006706695)) (node (lf 57730333810761) (lf 108862657576996) (lf 57730333810761) (lf 57730333810761)) (lf 69826572574827) (lf 548918)) (node (node (lf 1225023080250851340) (lf 131955623329876) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 14430150867) (lf 1044942872669519940) (lf 14430150867) (lf 14430150867)) (lf 17114783975) (lf 8855211853688846254096)) (node (node (lf 57727112224777) (lf 138001863344196) (lf 57727112224777) (lf 57727112224777)) (lf 14832804045) (lf 3490077) (lf 900806791724974110)) (node (node (lf 8523341879) (lf 108857557303304) (lf 8523341879) (lf 8523341879)) (lf 7449927719) (lf 3408225) (lf 11543248940))) (node (node (node (lf 9740205138888510980100) (lf 15033172022) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1679437) (lf 127554489745446) (lf 1679437) (lf 1679437)) (lf 1144046262788374702) (lf 963882483530252364)) (node (node (lf 47832446984199) (lf 114359611817992) (lf 47832446984199) (lf 47832446984199)) (node (lf 1098999269653364932) (lf 1153056757825585222) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2056427) (lf 1080943082922737680)) (node (node (lf 1062952877763674276) (lf 127553751547992) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1585320401457315920) (lf 3244331) (lf 8855355976573503766558)) (node (node (lf 1614019) (lf 140753998102536) (lf 1614019) (lf 1614019)) (lf 62129454243881) (lf 3244399) (lf 95661807026222))) (node (node (node (lf 3020038157) (lf 15033172032) (lf 3020038157) (lf 3020038157)) (node (lf 8707854109071898132676) (lf 17181474884) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132507057856721) (lf 17047249022)) (node (node (lf 1335331) (lf 1269780) (lf 1335331) (lf 1335331)) (lf 135804653068487) (lf 141304291786976) (lf 8855337954478412857360)) (node (node (lf 92487031301390908245950482) (lf 107756703088648) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1876163) (lf 3506497) (lf 4295409704)) (node (node (lf 7822338331541218279556) (lf 91268994875406) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7449976939) (lf 3473789) (lf 9371864819434403758126))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139649654702126) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56630687883271) (lf 1062927584633487374) (lf 56630687883271) (lf 56630687883271)) (lf 15906726059) (lf 3408255)) (node (node (lf 112711552868493) (lf 1144030862041055296) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707854109071898083468) (lf 17181491270) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1085498367919587536) (lf 1144030866671910996)) (node (node (lf 1351843) (lf 16845668388) (lf 1351843) (lf 1351843)) (lf 135254830145734) (lf 3227907) (lf 116557896908816)) (node (node (lf 1387172460461703188) (lf 129749620015112) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1925315) (lf 3293509) (lf 112155286831144))) (node (node (node (lf 2483101701) (lf 13422362676) (lf 2483101701) (lf 2483101701)) (node (lf 57729796874311) (lf 720918) (lf 57729796874311) (lf 57729796874311)) (lf 132507057873069) (lf 548904)) (node (node (lf 96217938911371) (lf 123158993305676) (lf 96217938911371) (lf 96217938911371)) (node (lf 132505178579089) (lf 130857722298476) (lf 132505178579089) (lf 132505178579089)) (lf 16443662549) (lf 783705503087001616)) (node (node (lf 30239724199943) (lf 16375832692) (lf 30239724199943) (lf 30239724199943)) (lf 1827027) (lf 3326217) (lf 7527046288075924013086)) (node (node (lf 1400987) (lf 15570108424) (lf 1400987) (lf 1400987)) (lf 16443613413) (lf 3178841) (lf 94561624293420))) (node (node (node (lf 2617434119) (lf 1144046255204073524) (lf 2617434119) (lf 2617434119)) (node (lf 128106595147973) (lf 130852890460196) (lf 128106595147973) (lf 128106595147973)) (lf 13503521126143666995246) (lf 1597504)) (node (node (lf 1543675923) (lf 131956428636256) (lf 1543675923) (lf 1543675923)) (node (lf 16309182611) (lf 9003074065242245660740) (lf 16309182611) (lf 16309182611)) (lf 2023669) (lf 7379481334988652527632)) (node (node (lf 11745468587) (lf 936857584546742342) (lf 11745468587) (lf 11745468587)) (lf 6510338079) (lf 3178789) (lf 1144001175226859550)) (node (node (lf 17114325167) (lf 1062963868517138440) (lf 17114325167) (lf 17114325167)) (lf 16577798375) (lf 3195235) (lf 7822338316140471222316))) (node (node (node (lf 1006739467) (lf 918844280247222336) (lf 1006739467) (lf 1006739467)) (node (lf 59928551661581) (lf 1153029267886997542) (lf 59928551661581) (lf 59928551661581)) (lf 62129856946257) (lf 1144026463994478627)) (node (node (lf 19059081228) (lf 138004279394312) (lf 19059081228) (lf 19059081228)) (node (lf 134155184283844) (lf 1062977062656868440) (lf 134155184283844) (lf 134155184283844)) (lf 1720444884026638398) (lf 1080943082922754064)) (node (node (lf 61026049810447) (lf 1130533264412213352) (lf 61026049810447) (lf 61026049810447)) (lf 15101321425) (lf 3424565) (lf 131951999451166)) (node (node (lf 97926090784102505085681668) (lf 130851279847436) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 13282128667113555558440) (lf 3482023) (lf 1008901980485500974)))) (node (node (node (node (lf 1597573) (lf 9372026949020989390894) (lf 1597573) (lf 1597573)) (node (lf 118210990497927) (lf 13959299092) (lf 118210990497927) (lf 118210990497927)) (lf 1941613) (lf 107212047810576)) (node (node (lf 918828891648401546) (lf 112163608428616) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 53331750395921) (lf 130855843250256) (lf 53331750395921) (lf 53331750395921)) (lf 7986913395) (lf 711647908646338576)) (node (node (lf 29140078370853) (lf 16845930564) (lf 29140078370853) (lf 29140078370853)) (lf 53332287332425) (lf 3350935) (lf 139647641436176)) (node (node (lf 11437512784544503578662) (lf 90165859352584) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 7852597349) (lf 3260743) (lf 1144024264971190312))) (node (node (node (lf 4630618117) (lf 1008918473160097844) (lf 4630618117) (lf 4630618117)) (node (lf 57729259986953) (lf 140750776483862) (lf 57729259986953) (lf 57729259986953)) (lf 132507057627309) (lf 918828892922937388)) (node (node (lf 783713206245908618) (lf 9371900864724097204300) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 132506252353681) (lf 17181884534) (lf 132506252353681) (lf 132506252353681)) (lf 69826975260759) (lf 918813493921382416)) (node (node (lf 88859811120682653817520134) (lf 2097307) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 2056403) (lf 3408145) (lf 7527055295275178770462)) (node (node (lf 1564735) (lf 891820483057057800) (lf 1564735) (lf 1564735)) (lf 16443547813) (lf 3342681) (lf 1080958476085526572))) (node (node (node (lf 11208351879) (lf 123151745286198) (lf 11208351879) (lf 11208351879)) (node (lf 127556839325892) (lf 8707745998485074772004) (lf 127556839325892) (lf 127556839325892)) (lf 132507192058031) (lf 13423370312)) (node (node (lf 5704687637) (lf 8855446078252865290324) (lf 5704687637) (lf 5704687637)) (node (lf 48933972254741) (lf 936857580050448454) (lf 48933972254741) (lf 48933972254741)) (lf 17248985321) (lf 8855220860888101011472)) (node (node (lf 1417261) (lf 1130531063107223622) (lf 1417261) (lf 1417261)) (lf 15101321431) (lf 3326245) (lf 1008893184392560670)) (node (node (lf 21475369022) (lf 17180590088) (lf 21475369022) (lf 21475369022)) (lf 16040911047) (lf 3342691) (lf 117659287601196))) (node (node (node (lf 11476770955) (lf 1144024264971190336) (lf 11476770955) (lf 11476770955)) (node (lf 114912724082885) (lf 140748629147686) (lf 114912724082885) (lf 114912724082885)) (lf 1657386792662138960) (lf 14362001443)) (node (node (lf 1288081174635470870) (lf 10403020812) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 65426915254343) (lf 1153055660595642472) (lf 65426915254343) (lf 65426915254343)) (lf 9445881521099733975230) (lf 9664200720)) (node (node (lf 131403384971407) (lf 882782497342062600) (lf 131403384971407) (lf 131403384971407)) (lf 17248821457) (lf 3391803) (lf 9371909846634584522782)) (node (node (lf 125907840344261) (lf 8560172032700990390284) (lf 125907840344261) (lf 125907840344261)) (lf 132506789404873) (lf 3449251) (lf 954858784151830574)))) (node (node (node (node (lf 1597575) (lf 139646432886836) (lf 1597575) (lf 1597575)) (node (lf 8486466154191170060422) (lf 127550328864788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7584194637) (lf 963849490866397200)) (node (node (lf 17043571204107) (lf 123158724870216) (lf 17043571204107) (lf 17043571204107)) (node (lf 62127843385361) (lf 15570108504) (lf 62127843385361) (lf 62127843385361)) (lf 16577880243) (lf 711647910256951312)) (node (node (lf 125905692565637) (lf 16846028880) (lf 125905692565637) (lf 125905692565637)) (lf 1549291054346960968) (lf 3547567) (lf 86864908582942)) (node (node (lf 1564861) (lf 936839987327189000) (lf 1564861) (lf 1564861)) (lf 7315693637) (lf 3293515) (lf 15033172008))) (node (node (node (lf 13221601413) (lf 14362001460) (lf 13221601413) (lf 13221601413)) (node (lf 57730333745221) (lf 8707610890496253411364) (lf 57730333745221) (lf 57730333745221)) (lf 1080994218401956012) (lf 548916)) (node (node (lf 44531361898509) (lf 9372026965513663807564) (lf 44531361898509) (lf 44531361898509)) (node (lf 1080987069898621072) (lf 8560226106682844512324) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 13798700558169410289718) (lf 774698305040252944)) (node (node (lf 22542605918217) (lf 936856485035114564) (lf 22542605918217) (lf 22542605918217)) (lf 9224371956932425629850) (lf 3375389) (lf 9371729702649489375262)) (node (node (lf 8523358271) (lf 1062957271447273480) (lf 8523358271) (lf 8523358271)) (lf 7047274567) (lf 3539291) (lf 11543167020))) (node (node (node (lf 40133315338247) (lf 1080976068271767606) (lf 40133315338247) (lf 40133315338247)) (node (lf 15772262603) (lf 1153049058962374692) (lf 15772262603) (lf 15772262603)) (lf 1144046262788374758) (lf 954875284275494988)) (node (node (lf 30238650327047) (lf 2056200) (lf 30238650327047) (lf 30238650327047)) (node (lf 12544308434414017740820) (lf 140750776631366) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 140753999134952) (lf 918813493921480720)) (node (node (lf 1351139264859291660) (lf 138002668650576) (lf 1351139264859291660) (lf 1351139264859291660)) (lf 14967038111) (lf 3309863) (lf 8855337962174994251806)) (node (node (lf 581699) (lf 140753326931976) (lf 581699) (lf 581699)) (lf 15503777959) (lf 3342697) (lf 8265096202707324796972))) (node (node (node (lf 1140957195) (lf 1144026463994478656) (lf 1140957195) (lf 1140957195)) (node (lf 130306155323533) (lf 114362363281476) (lf 130306155323533) (lf 130306155323533)) (lf 132507192074449) (lf 15033172035)) (node (node (lf 1843359) (lf 137998105247756) (lf 1843359) (lf 1843359)) (lf 65426780905495) (lf 17249067233) (lf 7527172381168909221904)) (node (node (lf 1071961176664260750) (lf 140746883694600) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1892581) (lf 3408193) (lf 3624304680)) (node (node (lf 125908377247941) (lf 1062926485121859596) (lf 125908377247941) (lf 125908377247941)) (lf 15638241481) (lf 3391869) (lf 8855337970971087274030)))) (node (node (node (node (lf 7158066364012550996100) (lf 116553870213172) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 48933166964805) (lf 11140382742) (lf 48933166964805) (lf 48933166964805)) (lf 7315693613) (lf 1008913529518686238)) (node (node (lf 25840603750407) (lf 9371900862525073948744) (lf 25840603750407) (lf 25840603750407)) (node (lf 132505178579145) (lf 129757942218856) (lf 132505178579145) (lf 132505178579145)) (lf 7852679221) (lf 7822131135164449013776)) (node (node (lf 125355399856260) (lf 16846225512) (lf 125355399856260) (lf 125355399856260)) (lf 1810643) (lf 3178761) (lf 10603528222)) (node (node (lf 1564843) (lf 13153894408) (lf 1564843) (lf 1564843)) (lf 15906709733) (lf 3178833) (lf 1144046255204073512))) (node (node (node (lf 1543577607) (lf 963886874261880884) (lf 1543577607) (lf 1543577607)) (node (lf 48933703852041) (lf 114360215797796) (lf 48933703852041) (lf 48933703852041)) (lf 69826572574823) (lf 123151745204259)) (node (node (lf 9731956877) (lf 139652204838996) (lf 9731956877) (lf 9731956877)) (node (lf 16309199059) (lf 1062957271447437380) (lf 16309199059) (lf 16309199059)) (lf 17114783959) (lf 9371720687753653223440)) (node (node (lf 1333122667058085896) (lf 1130531062973005892) (lf 1333122667058085896) (lf 1333122667058085896)) (lf 123160135106764) (lf 3522845) (lf 10603642910)) (node (node (lf 4228243487) (lf 1044943972181000200) (lf 4228243487) (lf 4228243487)) (lf 7986798663) (lf 3490145) (lf 954857684640202796))) (node (node (node (lf 79791760605864921497911300) (lf 16107044918) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 44535388921869) (lf 129753513033766) (lf 44535388921869) (lf 44535388921869)) (lf 1144046262788341934) (lf 1008918477656555596)) (node (node (lf 10256777044238822162438) (lf 138002668584968) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 120960574963908) (lf 1044949469739286608) (lf 120960574963908) (lf 120960574963908)) (lf 3113076) (lf 1143993478645448720)) (node (node (lf 1062944631225090188) (lf 138004279394392) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 193520556818520) (lf 3309867) (lf 9371864810638310735902)) (node (node (lf 1630403) (lf 78074720927756) (lf 1630403) (lf 1630403)) (lf 62129453998121) (lf 3285391) (lf 900815587817996334))) (node (node (node (lf 5167521805) (lf 16107044928) (lf 5167521805) (lf 5167521805)) (node (lf 8117504253868195217548) (lf 114362497499206) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 141303419347153) (lf 963886874261880867)) (node (node (lf 303139) (lf 2056212) (lf 303139) (lf 303139)) (lf 1108007568553951430) (lf 3162371) (lf 9371846788543219826704)) (node (node (lf 16308920467) (lf 5905743880) (lf 16308920467) (lf 16308920467)) (lf 1925351) (lf 3522881) (lf 112155286749224)) (node (node (lf 8412634141899923931268) (lf 114358739402766) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7315742795) (lf 3506557) (lf 116559910174766))))))
set_option maxRecDepth 524288 in
private def p16991 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14362b9850c8a4f15cc293455d8b721572285c5b90a1516b62dc85ac8b37179c2cd455b8bce156a2b7c5f90add14762fc851c8b2718142c9404d8c0a01322b4c6050ad105f62ef817c8acb17ac2b245198bd614622afc5f10abd13fe2f884fe86eb173c1ba45998b9a0dd22cbc5cb06e916562e48374863716dc18d45938b620c6a2b8c5b5063515be2d9831a84ab166412a45658b2a09522afc59304a915762cb8254832b15c40ca451d8ade06520bec56502f905162af81448a3315740a2404d8a320132284c51d0099001e28480068a0f141c00344ff89fe001a285c50b000d1436286800696cb0f3c1084b49845a2e6a10ac1df04290486083812082230e640884b4781c22d92278c1dd169108660ee82188193038c064449b89b6126a0a6c10b029913ae26c84ea89df1364277440d89b213c2098c1090261096e0f0825a823f041c08f411b820e046a08ec107023907f60ee81fc84070774101421789ba10320c0c1df042d0436086818081e7038407941ff83ba07fa0fdc1dd03f5024e26c80929667014c599419983ba2d1a0b1c27503fd057e0af819902c52e1e023810101be2e1c5c44b8d846e2e32019c03317192eb61e78b4097232e4410445a9875216a25d5c35505b51636281858c826704240994b8d83aa0e445c64ba980520182076c0ed01f52e9e58c81ca967f075c59f41eb83aa07aa097c101025d2e9605a805e974700940304b3f85e2082a59ac051166d04ce1ea81328baf014c59a4433880a10ca17ec5d70a4d0bee17e82fa965b014405545dd867a0b822e3c345167d14ae2f8852a8adb17ac2ee45598c0a15b40ca4385870a116a25bc10916590b9e25b85c70ab10b8e171831f05cd08060ee8200973f0de422d45f3833205c22d4c1dd006e2e7a2c1c583059e17cc2d4831697430ff421140df818e037a5cfc27b03fd0bee17d8336973b12e41c54b9b80860efa2f6c24707f5171e2b985ec80cb17cc2e3837480c70424099400180c600040324b99880a116a5cbc471078a116a5cac5390a852dce5b98582860f00a41834b9382020f040c5812e877f075c1df82ef04152e46597858c87370e1422c430783aa0e6c16681ea860b0c141938306967b014c59e4b8f857a0c0a249c493075a0e2a5c6c2cf03d515460ee85509717062c5c545258b7214925c5c101171114b62f5852c97130ee4023812e8423077c1084b878aaa14d62ef8534842b014410a4b85960603ba596c0531659279e1ab83028233041c01a811893cb06d41a38b62887327944f1846913cd10de21c8379086d2e0e2fe85618bce1582090c3b102412e06036808a96ff0ddc1bc84588baf15cc2eb411181fe00b40a98110963b2c740d5849703012a3e5468a8f08ca2a2a2f7c1dd06720cec101456b8bde15aa5bec06d01192dee072808c815701b40554b6f80862dba5bcc16508b508260eb820896ef075c025820a96eb117428f4b738be614825b8c45d0ba12dbe0eb820900be162e2c585f10a3d2db6120822711b516862f785a08bef06542ba86050ad914462fb85110b7a0d7a0f4c1d503d12dae2f8858a96d303fc088449589b612525b3c1d5072208cc0f44495892a0cda5b2c35701e5024e1ac81c909e1023e047800b01252d8e5ab835e96c30cf40f6827e96bf06cc0e84b5d884213825adc34316b30d845abc1d116ab16fc2e0857c96a70d7c16880e88a0b0b1400e801306060c041e982148a07001c2828502967f0d84510c4e71417180c2dd42db838e13ca10cc3a303f5015e1c98110800b00fc0218a23017600fc512803f0082287c1eb81df007e0104021803b167e086412282e9144e288401f8057000a282a16cc2d905b60cda5a8c35b01f52d3e19e828289e713642794b4d83ba041c01c801e96970af419b4b49875209e41014b47876200e40ff4005859e00125a2c5a90a9317cc2a44b438492153e1e48b408a1f143c2a7407381ca01ca002c07f000916ae2ef85aa8427077c1094b4183be085259fca2303be2d0259ec1df167d150659e85408a37146c2a0413589b204d41e883d509e52d065118a1f167f0f5c10a4b3d8c0a16ea59dc14702ed2ce619e82de966f077c10c45a58b4a0d8259ac1df07ae0862599c10907ae04d2299c5df0a65176e2f585da96630cec13f4b2f8be6160a596c3d702652cae29c85bc8a37146c2dd83608b4b2c3c2de45878b8216920f3c5870b721532002c0050002079c594c313164f160c2f985a889db13642764b258b0617cc2e94b0186ea2c042ec4435880a10d22b3c5670bde17ea591c14702e52c861bb837908ad179628a85fe8a27144c2f24b1f8c0617d258ec10b021a06aa58dc14702c106460d88190963315dc29cc5f90a712c5e3ef81cc962b07840f1833685f30aec17c4b13893a0b82588c41909c11f7e58785768b8b06cc0d887de832305ec0c84551875a080222fc54708bb17c42a840b188ba0dfc22f40af815e0044058457f8aea073228bc5170afd140628085c506e9158e30285628bc70af4170446d88da13842f18b0f8bf217da586c1b503a22c2e0788b098aea2c1e3028540960b03c4581c6090a8b17042a246038c0a180a580c5f10b892bfe0e88afd8c0618142ba4afb83a22be603e8af78afa14f607585158a2a14f2297c07d017b03ac05e85390bf214ba57ac347036a03ba579c25704f9) (ReplayFast.packedGroup 6 0x23ba00ac22f076e012402e8b6e800b00540028053071e068402881a702e2002402e8921005e05a407e890882d3091431740fd924603f4002803b009205a42ab852500be0eae1eb891c82d30ef4096816911f50e3e0d0800500a2069c0298171007601744908015005e0824491890d121223ec48e88ef0476179a104c245041100be20283cf08ea116a00ac1a1000a01440d3805302e2005402e8921121223ec48e88ef120224541dc8023048217ac30289230a42147c2928405079e2cbc22e85d5005e2e2c486892b0926249c1c783e508c61164274892e866b1694270420984e6066202ec921072e235419a8209023a0014029805d11a9082648e813d120901761cb8503122224745f2813d076e2414104811d0b22012447785270046017208ec0350756056408e40df808a037a476c27716f519461e6845a8a670e740c2853288bf117c5b4462181c603940848053003d182e10d805c8b1f0d340784503923a08bc48843d78476090c49d4335921204ec48e432b8a7e18042704287960e15fa0f5c3d701a1066e25f82fe80930014477804911f602d446a40498076014402788d512222424480802302020f0c48c822d00ee012406388fc826710145cb40fd804e008c476402d83ba077c1274005800a0e5c48e8335123204cc5f5890101c6039446a88fd007e031c016801f03ba077c488824f05e21942016c8ef11aa008c48e81a70336041c07e810902b624144848139050e188430581ea800b23bc1cb891d066a24640998beb1202069c071819b065603945f1801f020e03f4084815b120a24240168139008e235447e80050c42182c06381eb8a4201e4281413392320e5c48e88ef06560cc45f38909026624ac480830303d6086c1158181122107ae1798be911aa1f1c07180e5027a24145a6890d11fa07ac593858e97d31f1c5f48ba297d7086c11b823d121a2454317c3a90c5d2f9e5f3824311a92f9e5f383b90f8e23bc1f38be980421754292800511a92f9e09d88d497470ed41f347c787220e4c4868039120918be13981fe872f135449743358c5e24844778335121a235448c8397043608b412187c6872f235401c890500420e5c09e8137123a24241e58062872f2e8c088433591de24843178021072e0cd446a88fd123208e40f585890a4e01f402e8be5807e24023e3cbe512390cd6192833503ca0a14477892104ce066c0d3816111fa079419283310f8e24625f2c54f1221000610d80008f8f0b7c16787c697ab0d1c5ea4633807e037a317c19b034e058419a80e3064a039449088ef17ca24140a9862f050a0774319801e8c5f24140a980e301ca18bc133890d03ba007c084890911aa04dc3104be58336069c0b080e301ca0474083837d003d18c60da81ce8c5f038c072862f0c62007a215c08301d51096212842b07152f8e0f181df060115e61d483a705b915ae2b5857888131374204833697c30d142b74bdf83ba078413e4bdd84a609341e48b3697b728dc595835e97b328dc5ebcb2b06c10fbe1f7820d04950ca6196832906052f560788a558a820d7a51bc07d01d51d461a283470ea126464c88a55027628da5e9c1c702f312fc1aa84ee82eb05e40cf817497a313e45e7c45117952f361a884f71797071c2064afd839a2bf42724bc987aa04c22fdc31f06050b5616a85fa8b43070c1a684e687370e041cd411b8756046a0c3c4a3030d0b562d082d4978f142c2cc4bc5885a109c1c54bc3893a137a5e0c1b709c92efe25184de977b051c0e38176977711042734bb986520a0a5dbc5710bfd2ed658b84de976707343ef84e08ae70b84196828284d315cc1344187830e137a5d8c3ad03fd0f461e8813094bb04dc52e4baf82b60eac08f4ba5881e13825c1c2bd06012c16027801e82ab2e0c0aa4ac783862c14272456787a608420c3c567030d166e25984e484d7166c13545fd879604c22cdc59b0a75161e2c386088ae715cc2ff426d8bfa166c13645ed874617b21d0c3a107462b1a5d1c54d0a4a0016002806097370d442774b8d80a22eb25c4c47707f52dce0128ba316e62e321c2c381070907ae012823903d517e61d885f8967f00dc0fe4b25876200e41014a478aee073a205c40b02991816011803d1749001600280008bf300e410045338a66044a0b1c03702c5173e1d185ce8bbf0f242ef45e7877a008c05a85e68be3095c10b45338a6603422f5c3bd008202e42f3c16900be2dd409645df849208522e7c24703fd14a627f80858a5202122e6c3af023d172e18e83028b1b0ddc5a041eb859e07aa2a5c3b1023d075e0cf81608093075c2c680488a6714cc2a545c9877204ec0964287808204ec5d1428185020c8414345c1885e121a2dfcb6b041101260248b3e8b730d7c2b785bc8b6f11a45234473813620021d9c4c508e60eca037c40b00de05321f0cb2507c1163e1678312877f0efc177858f0b560c522dac3cf166d160e2c1803284c70ce416f402f805e098a2d9ca4105e6292a296c0a10a5a141a1f5c33d07d30b7c196827e86e70fac1b983e88b630d64079426384c62d9a2c0c32705c10f5e299800683030f5c0c04135821204d20b1c1dd02c5124e0ee849280af03fc02b411581fe0452089c0ff0225082e0eb820a825b04040964033846e00ca29fc5810a7d15c62e085708a131704284459d8b8216fa2b9c5c10b39)) (q (ReplayFast.packedGroup 6 0x12aa2b5c17b03621a2c2b5818e98132c243454c07881e1274601c5dd065a006619e828518060a0a009c019002602b2602c4bf171d300e0f682b68937103c0af449989320b1408642c7858e126a600c1b715fe0eaa14bc2b7052e2a525ffc17f03552ff60db817297cf2f9c26f4bfb895a0c125fcc53902492fde09285e5177d2fd60588aac97e723245f8c8030882231a5f7c5f50a6e03a40c184de91a70d5c5c748d191a60eac4684bed836206dc432415182a215625f5c3c907152fa600480ac97cf12742f14be58a7224224f5c5770251102e0b7840a8a1b032c066850c806b057401a816d874a047a08cc9eb023229320b5c16d032605aa5f1c1f705c92f1e1d2815e9777103c14043dd96960cb45b0413f8952129c22a4125819e03a202ac5950a0e0f740928055027d2ee60fb82e2830f033c0c34bab8aee1a2a5d3c1130bca157a2c1c1bb0b05152e29c857703a621f201cc0390a952e7e254838a8b9b05840ae80350b992e760f181dd05b914ee29d857488ab114c22a4b97869a070c077458f8386163a172c33d050a0cb41724297918e0a5c44b4b91841a09425c5c43b012a05d25c2c2bd169707b459c417395fe139a085c10b021205ca4bcc2bd067a07b416e4189837a0d341de818901dd25b619e8b4a881701c4205466192da25e405a80b913c5197e32f8661003d2dee20b84e2832b15140ca4b7982a214720a6c14d035514ee30183bc82af14ec0ab4129836e0742093c129024e2f1a52ec44d09d928d6197832305bd26564ca8a4314ba269a4cac995027604f451a4b73935a298409b8a4c932b262409c899496df024c26584f295ef070c1a68b850b4114f603a853c93ff048c4ca49df95ee26b24bcc97913be02ec4ff496d92f225b405b89a296d3103c4934b05960a26725b3c34b03860eac06d8b84960706fc5814b4d87a22f242764b2f84360f9a581c44111aa2c0c2d04b2785a2137a58cc26509c12c5e5e48b3306092c164c9813913a515ce19e8572809f0d640e4804e95f312b41de4af793d602d45014ac787f20942224c42f02bd02ae04984490155282e04d8a02929706cc2cd494786962c322c4c58903a524ee25b8304926717e4497c31f065a0a121eac1b5174d09660a381c708a203f412c83d5164524ae0db8b16924f01d4491c4e10bca03aa48ec31d177123561a688d492332e9c07449158396244658480ee921b06fc07845618ac203a2480c0a9120115862f284de8a77158429d49098aee074a09ac40502b9013e09a804f012124161bb8b9e8be3093c2f882509203029c00f468b83620742344c6890d160e2a47ec4bf1755159619e81ed0aca0b7247dc12313f9145621084e10bfe145421548f980122cdc128425982e623d40bb414d84ae09640a64037806e094a476c1b311d923de0d8859a91eb013c03148ef87f213d424548ed83621f9a46ac09b01e11f1e57b81ce8c5f14e40754621806e080a306c12314c118160f6827c8be307bc15a45ed80e20532279c359039213ca22ac455071517ae0a485f08bcf06c458b45c989be16fe24e82e28b532be40e945a5836a03c22cdc1cf0b1315dc29c8112842f052410b458381b60d2c0774565865a09f22afc41709c115760f682e2889f2c442f28a368897112c227838a876713241d9404b8486012a2a6c2370b05151e0e08bba82d30d0c0b44049873a012228fc34d158d05f6082817c828b040c0a2451982061462287c1d90ac909560ec82548a0707642ae44ef83b2157a1dec34d07790eae0de83aa87430e7c1d04307879217b20c0c239060d014e0298180824300e4090445b851a0d8222cc1cf163210aa1f2c1990b52056a1f0c60107af145c5af43bd838613921d5c3490b350e5e19d82a306e10e3e1a2835e85f30d0c1af427988a209de27a809283d723dc47a833683d3019c01581ea83cf0d7c0d3ca0b09c905a618482f8825b0d640e484ee80db05cc0bb806d1609044e03f80ea81fb071c22884ec817f12f45ce40ab83920d6404984ef089a2e72048c1c90b61017e1388279066d017602085c880970e441f0830680930614089403b80122d02017c35b09f900a60f68252800b001446a40218042252c4a3823112650086010893b044a24da010c21f043a255200ac3c3009611745bc812c800b0e5c4908005002a086c2d483aa802b24740028015001200dc02e890d11fa008447d803d16e62462010c0bf01c202aa00ac005002a0124014802103be188402e809100be00f401d402992420394059808b0052079c017403b8076017a048c9210a422cbc017403b81c6039401d8041003e23e405f860c809300840ef8621002a001402e80e501222dec0a780b30092015c2a6852500be010401e80bf11f1012649080e5012205644824015800a00544904021800a017449080e51222010c1db8021002a017c2908525165e15242ea8029005e02443e383e508c610da017c25d04ee09ec48a8b67121900a602e8921029e056402b8904802b039400a40218086248407280b3005e0084014808d04f62432017c0b300ba2484072802f011a23b4045825d04f624540a78159121a2d9c48285890a1e015a017c0b3076e017401a8905005e00dc48687c7076e09745c881e8805f023c0a780570b7e151a00ac0210052009c486890504f605640484005800a244448e80150046) (ReplayFast.packedGroup 6 0xda458a41eb83c2078c0f589f106ca27e2142c615174e1a12133c1dd03c62ce20cdc1df03c6066a131c26104c619e2130c389050a099c130824b03ba16f429c8b0f11b203ac26f84e100ea127420782e50cd9099e12582cb0b7a14e458780eb04ce1382165c389050b0d841a082fe84c30e24142836106820982142c24b03ba16f446c88e284c3077c0f1836106860d1432e819b0cd1092e1c4858503ba098412585c90b7a0b2c33c426b80fe09aa125c28504fe098412583890b0a193c341865705fe1a241b086850b7a0ab429c81130c290a1613f82610712161432781e3050a137c2ff859d16961a0c165c2ff06c10a1613f849d0cda0cf45ce427f97ee18e2130c38903c2077418e834104fe0d842dd85bd0a722c3c07480eb09be138403a840f050a0cfc165859304c2195219fc1e103ba0d041c4831d04fe0d842de8b0f09c2103c29c80eb00ea0a1432785c90496195c03f86890c2a0ab4342427f8712161433c424b8712161433c838903ba2aec125833f04fe0c7417f8bbb06c10bfe0ef81e306860d14339819b0cf9092e1c4864f03be07740f185c9049616f4264836106820d0c17f433f8712077449b89390b0a0cfc58a834106c216ec2de8539161e03a407584df09c2240c1308593059619b2481c4df01d20e240ee865705a22ad2471c5c90cad1a2661c855f082e0c6413445858d120dbc1b585848d13077455d8939126e237a1c3c29d070d0e26327828903be07741264387867609fa1c1c38707060df41c48619174e1a2246fc36906da2c5246dc539161e2c6407545c9961e172246cc539161e03a416984de84c707740f1826284ff07840ee8bdf16d209fa2b0c2cd059e15822c2c1dd128625141b38b14816b2a6c17b8a2680b702d402d417f82fe305a0d1c2df17620b820c0c913125a0bbc48d402f807200ba0b1c467174100be0178c43123e00bc0b188d7096e242c09d8c3e805f00bc489404b967a068a017c4db00960f14017893f11ce246c0b18969059a06042c285ab16ee240a017c90f09b600bc025c3af146a12aa017c91b076e235c26c892911fe012c231854d005e24c217fc2ff0ce50f1626a893087630f145c4416382c600e446d420996da237c1178948833b0674104894d043a255a104c231043e25220cec9351272089449e4163833a058a0d4c23d123506760ce8c43123d0676121895f007224f20b1c95f11b2086c62188e711c6237c09083b103520674104816302c1257e4af82371235257e621895f11cd310e08383a517d5238e11e88e281cf14fc0734c3f877201044878391187e0f9a0d1c4dd0352068c26c83cf171a05c42304c4186de255a5f5c4dd09b6077c5f54c3f8baa14945d4c23b1751257e11c895e91b7236c471894d044624f246dc8db11b208b449a48db843e08e446d4c3d8bf20a745924c3b875a307261cc28d082e0cd2381c41908421c0a61bc3b907cd2a0e0db8a82986b11042e34c338532026c2a04c31836a0d1c5ac4c2f88320cd22a0c3470a8130b61a38334985715dc2be8539161e16741cecb5309bd0456018839d0229309e6138c2b15ae08a45714c2b845a08fc5694c27939e272411289c09567309c5698ab304622b5a613cc27158208745714c27840a08946134c2981ee02ba5bbc2f106250f0e1e18b76984f2aec10f8ad2984b128c5da4c23836e246257ec30905f126360db834915f91f7e1a287df1781262e4c5821f13190b76196832105b930861a78b82834f0d140d34c1f867a0b7216ac2bb019e0b521aecb2b06b9307619c85e2977716f429c8b0f01d6138403a8bba95072d5c1c74a2188322eca276c1c709d91f761e4821085ab2efc25182d4858f07040f3417f950608ec1178a74809300c4024410b82fe0b1a036c10b00d906f60de87dc87c30f845ae49b3868a28841af47e9836e06cc0d887e8846726cc11989ca8ca3026c3284c1b868a0d1c3514c1981362432045c0110012022a310c27b0c4129a609e813714d12a0e53d82231505305e4d3899f0442268260ac32d06420b823efc7df0c11069e0d3836098270d145e04be9868a2e7e0db8b58972b0d8c5aacb5503a52c760db85c6959f08ec55a4aad8bf20a0252ac88d090d27fe1d1820091eb21dc03f86f491a306dc5da41e7868a079a467c539085522ce5678adf045e270a446c3a903f518861d4862090c70d1c52a80ee8fbf16741b046758fbe074a2a0c3610a8203c2328c1bf17a917c602c89fe8b6304945ca85828ab7129c5cf449b836e06d43b844978a722c3c07584e100ea126a229c547163e157a14bcb1f09c101562058b1c805b02cc07d80b300aa1e5c049812d079a125c0e48179012213344ca81070ab6114c0548b37052e00b42f880be852f02cc14b455b8ca20de408f854b80162fa224bc1c911ea16c21d3c497021904661d384aa80ab232441c8863155a059408c814f10ba152c43e81bd02f61e5c0e885750aee15ec33a8677161e156c07480eb09c2137c2ac80cb019a01dc20a8411093e146402a4863911a22cc0db81d115fe2fdc2bb88cf161e0cf426f849d0bc6234443148b3911a22cc0db859a982304ec5304bf18272271246ac1c111a9046641c87d10f2e043c03e81188bdb101c2f64aad81622fc455641a5897613045e240c9858a03240d28336981f06ec0e18864981b2c3c2af4c0b892a))) (q (q (ReplayFast.packedGroup 6 0x240ff421587a608521f4c1fd03f600242c642dd83da0fa424e856505ba103c4938b608e071274270840f0ac9144619d85108d7b145c31846b9869a19ea344c35109ee0dc2343c56f0aee18c2342c35717050e0e402809b0ecd04be0c5812e81e70e0c07941cd82820732341c2cb0d032cac089453d83b2076c2b743e9867a137c2ff853d07d118ee1fc829f04a51896139888c8b0b06cc5ac432b8afa16742ba8603036e0d142c28bb2820f13dc195405b820e016a299c10717d5003e083800e834b041c0d24387820e0e1a09fc107027d0e0e08383828157041c05540bf820e02fa1bfc10706fd0df6083837c84ff041c13f4493820e124a104c1070411007e083801e8213011c5c941078a661894083810909aa26522e4c5c9065a2d2a299c63b0c4900c616880310a6519f625f84f28273264409c8a71026e274209cc13d0272266a33cc417176505565ae842102a919d64bb815313ad0aae1558b05147204ec52b4673869e179a336c28f16b519a619c82a906e1197e1a382868cbb0a64617465782f61472206c1c708190f461e88bc909d51236245840509191956063804509fd14b602280670a5917a62ed85e88a67031c29945818b020dc20b9c1b7068a05ca327c15f0bd700e414045c9867a172214bc4fb052d0e2627d838880370ce400d4115830a0452093c4290bd504060808126815713d40554449810e1122324c07f1245073e0e784970aed17de2fb86308c8f06d41a38c3103a202dc585463b8212041c5b94639868e2c32315c5390b7a116a206c351081918a60da859a82eb11d40ba43758942127c1ba4623861a0be230fc49d183917ee2fd83708c3b13dc0bc46198366288230ac1b51441183e33a8b1089f30d4427c460586a22f422fbc575160e180c2e945e789f60e5a2f1c5e709bd13e627c83968ba7163c5c585a08ba30d1c0e787c70aea15f403a8b070b3a03c41b080950512031229dc53b0251173e20c82930669172614f86048b0b139c23383608ac30d3c19c82bd0bc6131c181455b892e2eaa14bc2a9052d061e0bd81868a230a741b844c586aa301224ac347069a232223cc6f908bf0a54149870c88ab1c0c35c84170d79112e008800901190a1e0da8287183110960da8afe87cf0c3414a8362878b0d1c60c43c3961e2f9a1dfcb0f1626137a097c027026e010422f812e87230e44020813b17520bf461b438b80a2084a02dc405079e082201ec49505b212aa011c03d0046016a1c4c3f909ad07a607481e901d5003e007855a834b003c0d24387801e115209fc00f027d0e0e00789008157003c055406d801e01b205fc00f017d0dfe0078bc486fb003c225427f801e1092104c00f0715007e007801e83532d041bf825a83032d0c00485ce80cb0d5425f84ea80bb0d1413f404b90562fdc44f4015802a06a2024c043045a0efa00ac0491262005448588d709960df4104813d125a246c1218ba30ba22dac5a48b3d122500561be80ff041213641dc813911ae13442658929125a246c24782430c461e3c1f385d30ba2019422e801500ba110c492401596d613740258479122600541e183cd03010df60178906841300bc1c98906839b17dc0e6404992620f14104804883530f1448f4049923e245c0d4891f005e241c1c9890b02720ee426883e71252174c2a4804911fd08261e28209005e247c483878d027a235a104cb3d0412256c4738229129d0dae0da87c686cb2d7c58488d486bb0a645ac433f85320d8a195c35109d50bfe14c82e5838230d2165c34500b10aae5828137027a29ca14bc3f9091509fe28884e084cf0a5c2d04221812a07ae03a80c483c730242c141e1981a15da0efc35d024905de0e3817683bb233c2de419d839205e20bbc45102ed066e1fc848c816b2fe42de4059851e0d82010c4ad1825007605a8a8080370d3c1b84017898a024a007c1eb001e005c0ef81dd003a006c010828906de0d9410f8950803b005c0ef81dd033a0a241b7833f043e254a00dc1df03c207740f188df15660dac1b38336802f077c0f081dd03c616141448ab306da0da40ce8021066d003e0ee81df001e005c00d81eb003a08c453a401d83be29fa00dc1eb03ba089410f8a76802f005c0f5801b043a077c540401b801e2a2200bc1dd14f1003e0ee827f03361a0c3158267001e03d430f8649036a1724523400f801e007400d80170cbe07ac0ef81dd0c320e0c046807f00b225c44bb896f044212044ba4267833609fc133868284d30cac074419b84fe0a240ee82ab033616f429c8b0f01d6137c2708075093a103c1728629051209fc155819b0b7a14e40758075161e138420781dd09be127417282690c2a07ac02c800f03d614e458784df01d20df40ef81dd0c76047c0c2898b131d066e0f5836306c20c341a0834504ce1a040cd8686855709a40f5821b056109ae135811284d30a2407a8268850b040c082851c84d31874618864684c706d45ac4261837e30ca125c26909c107ae13086790c9e07ac0ef81dd055609320f5c64f070e098c1258389001e006c04681eb0596158432b8615050a01fc154836d13e50b2e1b5836d15c507ae007801b0c9e0e1c046824b07120b2c2b081eb05fe19521b2c95506de258a19fcc4112c90bfe5fb807f0c1d0b2e007801b0c9e0e1c04682630712195c30a828500fe0aa447889f311e6) (ReplayFast.packedGroup 6 0xdf45a386450af6309a1bec357022e0adc30d819d00962b8c18781c50cd6172a08bc2b706ae1c0c10a82c3058a19140e280f30af60c140d284c9090e193c1be81170d020eca322c2b7033a19140254703833a012c5a381c50c89199626583048c8b199421786450cd72fa433546658b9619161878b948b9719143328128833b13d40ce421586ae279c10a830080972fa402542b7856e117e22f829911310ade1ad82b70b9613f454a46bd8956135a340cb3f02bd19fe35e85c28cf721ac5fb88188cdf221c5fb88248cd7012c14a8843101606cc48c8bb5030a1f1c51f8075155917c63c585f11099196632c87128ccb0d142be859d06c20b2c14a8c2b1121193e044864e8cb70494369465997ee1b7a0ebc19703ad191645788871296202a2e5c4bf0b951906386828d0e01172e18284f3171a0242218c3470eb10c7e18f85ca885310c421482088c6b0a6414788a8837b07040de4627851e22aa30dc42d034a0c0c161837f09560fb426b40f3838a03ca308c2c3060517a618783628813102409345ad857a003c31381f7183d166614a828f111d15ee59e8b8d1645144e40e8bbf10f1056e0a3815a89db0a3c4384473817e13b2237c1b715f50f7e25c8386871f0e543b74059878a2c1c2dd834700b10cfe207892e86270c4c19f838f10f60f7c38480f70cca2ecc5da81d1081e0e542ba85770a7203ac074866b00ea01dc03d83fd08de230c2f382a3123911be33281d10aea19ac58388c50c061d8c21f858f172e0ef43378099018e1036247867a87bf1c2407b86650b362ecc5da81d111621d6c32c83950aea15dc1a68425160e14e41de84e701e203bc07580e9091e0eec1fe8099012e01ec340438f8c0a13dc206843b01ee21ec2f4865b067618ec344828903a215ec28988c308de22541ef8794806f00dc5be433f862621ec38480f70c8a07442bb853901d601d423980af14060dbc3304313918203ec43d870906260cfc0db88c4867f2ed40e8859b093a15f42ce86110f1e229414a88b90aba2252189c31304f221ec19f81b110b50cfe3848bb3176a0744207849d0aee15f429c859d11860cfc33c891901d6229416880750e050c4e460887b0e121904189864503a215d45838763078a2002189c70906261cd457d87ce86271c2439a814f176a2ecc0e8849d081e15dc29c859b01d601d43a0863503a215dc29c80eb00ea2ecc2078bb5093a0c4c19e8c150c360a24141431383a21e3c48c857d0b3a15d43018bb3176a0e543c68809119a19fc41f8295068a0e3c273849f0626111422185ad0b311e3e5fb8c2b068a21123c6cbe906c60b444664741815620dc4528bf717c622e231ac6350e811dbe3258ba08c83190443d474197d222c2320c6410e6b06cc40046418e1219045da8bb31232074424e840f0aee15f429c859d01d601d4461833f05a21c0e60188b88c8319044a588a4831f04040c746b9963e2efa343c5030b311a06063867b8a1616620eec1dd06c119de34083608ce32d34306451b868e1d8a28cc5190b2911ce2398762883b0d1c28d83c488270d340da867917662ed40e8841d082615d43018bc10b420eec247856d888e15b42ca466b8c0623142d087628ccb06dc0da876e8cb707442bb8b0f1186157c45245e9836a17a232ac4230c97176c2ca406580ca1952296c0650a590dd6032837483d301940f4450d80ca1432080c0650201141e0328506800f019400344ff80ca13fa2cac0650b29166603285988b2f01942cb450180ca1402285c0650a15191e15486888c8b06d40d987348c8320345d387fa89c7128c271463b86760a74344463786de2b0231ac065051e1fec458865903662d7c1a288d1176615d41ca860309ce1394222844302c6123c580461b97d2231230bc075003118461b08345118917a60d88740894b2e842f484a48bff1c0c26f436b8c8e0daa2b9c60315f114fe0db8aff0a8d14f604e85298a722c3c03280e901d6157c063802b0a5106260e18b070c0606242ac432b865604a20edc1dd08b507661e9863483ab0b0c10440658c7619ec032866b17ee18da032c06503b60764262853f0bfe07541a185930a6f14dc2dd85f501d62c641b041d583aa14f407a86168a7f019429f806503b607642c985370b7617d4075836109be138403a8289093a103c2b945ff8a7a01940ed81d90cb60d0c2dc8593061a16ec2fa864b06c2137c24e82e303e602ac332829901ea184229fc3430ce114f629e861a83ab019414781d48a7b01941a381db03b2190418d85710a7a14fc2ff85bd09be2d4c335464183b2076c03283470ae217fc5e1864103b2076c03283470ae217fc5d2464180ca0d1c0ec81db063614fc0758075182a14f42de8361051215c42ff8b4f09c201941a381d903b60c6c29f80eb0a7a16f41b082650c8207640ed8065068e1a1a31ec3ad03f518ee322806503b607645f089ea8c6b2cdc02880908c4f130425d82088c3f0af41ac830286930d245fe461385420f722c6c1ed0c750196032867684d707245a3402d89fa00b2032c0650c8907560ea81d904d5158e0c58b868427095c1044179961e187c26f406581f201920b5c2f30779019607b861302d601942ba416b8c62186a032c63d0c36076c0ec80650d72164a032cb070b0619c42b184f700ca05e421d81c70c6a026c0b581230c4d0846108821306ee)) (q (ReplayFast.packedGroup 6 0x232c14c870e901b0a4c3b348098912122c1f6827e8ff70d1c30c47e38a2a1ef23ecc0210a2a1ada0f4c1bf068e2f541af88630b7a190c29c81e88f4306cc33c4795851a1d6220ccc3910e1099e20c82668b2f165c433478f82461e223c6c7670f070a4c3aa46c785ba1b1a39bc3f90e6d1dbe147867683d301140f480e88eb70d1c5838af501e21f1c61180d3005614b22b2c56510391d1e14c883a85ef28ac54382f7155d1b060ec85b509e51ad61848878867f03ac2708075067d12ce259878289870c245ed4333838a130a0a6c333029919561ca86548acb03d42b242a185420b72109c075042518663e38bb304ca2d622c3c3450fa905a625983ab0b0e05a22f5c34317b115962b286190be20d0c2f586c1187206cc5b185850dae0c3418482890daa0b7436d45eb853217ac5ad81b10fb118662b287470d6a186436047478aca1d1c22787a08e8f06cc51087aa8e8306c41ae45eb86860a642c244a5836e2a0c5f48309051e12922b2c7db0bd617c436c834303661d045ad8bb517662d8c1448295051e12742078309105220c42b288408e831d04055842d068606cc5ad8bb516c60a2414a828f093a0c24413882d0aca20d23a0c343029e06cc5ad8bb517662d8c1448295051e12742078309094a210c419856510551bfe16e86fe894b0d0c0e88bb5176615d43018395131a139c25784a48bd71b645af85770a7228dc3d54449854e021c21785eb08910c0e1aa84bf060515fe156825282a315fc5d981510f8d1cde15682508e6b2e641bb843484270a045a781f7042508ce16982328e2b024c26484f28e2706b40d542d38e260b4c3404713846208f411f89b48e072714459822b137508ce11989c28c8b2734573813b14d915ce1c28905095502160328084894715cc322418d894604942f28b7a820305ec065849f094214740c681430201041608181050ab1097e58c825f176d099e2208266839b06cc0bd81cc8d0b07fc005800903511a0655b8adf0472271233dc253079209320f4c0c703d119ae27b8bd2820f12fc08345a389ea04b22cbc42b0f71039e07385a284b313d412c445982fa165a20dc42b0d6d064e0db81b50ebd055e20d84590326055a322c603160e24ec2e94641851a1d9a0abc42b0106055a23cc28b051e1be21f7c3450ed1038e27686ee8193038c064439b87360fba22fc45f08f118d631a86408c3706d40ce45f180420c4a01ec3ad0079178e0da89148b9706cc0d887e08b5b06cc0db81b50e6d15ee313870e8a2721c414588688a0b10ac3de449990fe0a344384421818e14b2136c3470e9907760ee8b5d08420c64136446d855a066a204c44110fd0fd638084210d750fbe5bf805a872308ec1c843e5827a29321ecc4c107b105760cc83e502b904be1e0812e82931c541468704826b052409a43c790760ece5fb88bc873f0e7c5e3420d841a0f1c182439d863e0b8208fc379023d05860098b46806b00d40b0400f801e135a198cba70ebd0cbe198832e86fb150c5838539161e16ec1ce432f865e12640d5430f861e077a169c243046e26c2162c6c50de61bd437682b7851a0b92158c29510d109f614c887e811b02343a64215836206cc36141d5853e07bc1fa8252838b0f4c1e38250833b06dc0d88746822f0a645f440bd8a722c3c59380e8809706c40d987e28043008437780210db2012c05e81170dca2e140d887010f8e09945d940bd80421b645fb87068043012c01080bd033a1d341a381c50a7216f41b08b8509d907160898b8510e1067605e802100962e144388683174e22040ce887e817b02f401081bd97ee21e205ec81d0043012c05e828f00420dac39c875917ee2e143b04021838a0a3c14c828903aa0af426281bd036e2bfc01089e6837b0a641448627037a232a0eacbf7114622f40ce842f117e06dc0b98aff0876304c09384ad060a0c7c4f38329041a0b0c13e81ef041107161478299051220ec416819d037a20f441a8345185604a20dec42f06ae038415e856503da0cf420483ef001d02f61ad80fb037a012c5f480bd098a21840d885e3093a166c4bc88aa817b02f45fb88be817b12fc135819d09e6025421d8bf7117a2e9c05e846d114601d420789e7060a0ca418f892f048a0a0a0dec04b037a07440d88812837b15dc2be8539161e167408980e906c620b426f849d05a225e441a404b80961bbc02581bd0db2071434586e4838b15dc29c80eb024a2c3c38383c316320cf438041bd80961b6408bcbf70e0e1b94345857d0b3a13141b083450e1d012e1ad804b01f5023604d87ec81130224469404b80960af41ab80e1042a279c34284c116820044004811706b60ac40468660822f0cf42048089898216b2025c04b052a209c5fb889280970adc1ad8117056210bc0ce8089009619bc0ea81c5037a171c21d8484838b0adc0ce811706b60ac4025866f068a0d842dd86030cf60224217851306fa09d41a281bd09ca12b41828b3d09a207141878a9914220b4c53c41c58be21fba025c42f033a012c16281d5076502262178357038a2d1c10a850506fa022407941d587e60fb4266847713ce049c0ea43b3890a10ec58e8a9d061e22fa162c19d085e0d5c28982c506fa022407983b28a27132c4f343b380ea1fa43e3437d9266057a08bc117056e0674337834506c216f45878512822f0adc0ce81170096) (ReplayFast.packedGroup 6 0x4c3a6404581521f4c038819d008a02a4056810d067a20145af88c3078615da086c30d05422262056c80507c222a2054c0a9033a01c4056815704d6098c3e18b850f9d02b630a80a8808b02a402280ad0fa620ec086851510ad02b602280a9033a01c405681eb098a230a0f5c2a103c60c3442940ad82ca232c040885e808b02a403882c9015a01140abc1b5068e2d5c22d87c4808b05940da8347016601140ab8631123215d42bb80cd01962c1c29c8af501e203ac329852c815b02a40388165015a07ac131c3470526098a135c30d03d70a843e140ad836a0d1c16480b3008a18c461889190aea15dc1448293019a032c583853915ea03c407580750a5a0f7432640a9833a01c400980ad01520cf41508757061a1db415e83bf06060242056c0ad00e2004c0b08a2103d609ac262851b0b9d09ae00982a10ea907ae0db81ea833b06744f2801304d61cac3ae842b0a7215dc345874484d7004c1358727051a0d8c60685bc84d7055c0eec0130eb106764f2807103ba004c0ce82a10ead0676009819d05421e0a0f5c0130ed106761b185bd0a720774009819d0eae03ac03a861283bb004c4068b94833b0d8c2de8b0f16220586009872880e301c40b0887882df2c1c301816b82d62e5a0b0c0710a6105365fb882281031a2c0408574821b06d4071c17b02a101c603886310aee30c429c828901c307ac07540ad802602a63b3875902ae1ca2053c0130e7102462bb819d03a101c60098739002601565fb8760802f2fdc3b54013814e038c0e4835909b203d419780e1002609ac15e830102c2187c02883a7015a01c43894013814e005c07180f5035a0154009863480ab03d40718313035a029c05480138122004c02a85a28153005c07a808f01c60d6c15a8437151a2a2454a89e308aa198404a80a9021a13a454982f31449043638a8a8e815301fc29787c8814f038c13c832f01c6131400b80f50c6a0d6c15a809101520cbc0d680e306261b0408680a9014e072426c80e117ba2dbc0fa81f302de007c5ff8386821b0d0c00b80f506c220fc2de85c309aa145c421810c81230244071410d8a72165c345852b0f6900662828870802f038c1978019002d040e5aa8360803302ac2548bb8802f005c00c406f950e2a741788a2a803303d41ad832f01c601bc0d681c909b2038404880130a962e041d3814d035617b400c401781c60cbc081835901e604fc00b4103867a13cc09f82e305c207dc15f838680ab072426c80e100aa09da079c33d05c20b8c16081f901e501be27981ad039213640708735070a01bc0488013021901be0d5814d00de0062071c32f04fa03d41898357171e0ffc0ee80e302060a3c276846f0f89040e256834506c21f7c2de853917b2040a071c3ff065e09f407a831306ae2e3c25681dd0836038c6098607161e0fd4270441b87fe0cbc13e80f506260d5c5c784ad03ba1f7c3ec86ec83bb03d41ff857b0cba07742c3841a83bb01f40ee88aa87ff0cbc13e80f50626022619e80e106ae0af41808b8f0112137412b82fa84fb09f41ff85a90d760a3c3e245a987fe09f42d485b9051e11bc43845b984fa145407a87008b530ffc07a827d0af5130e34586e887ff0ffc13e834301ea106c1a180f509862fa42dc44c3973e1ada20dc6bf0cee1f2a1ffc34317b209f407a83610b7a14e420d842b17d21c1213ec32f098616a413e8289052a0b743e1427d8686130c1b085bd161e14e42dd85a9065e0cf412e827d08c603ac03b84e109be0efc1ca82b90b260ffc21184ef0bb116a626185eb0b5211bc144832f05630b7415845a9898617ac14a8289065e16a416e886e8bd717ac26146bb81ea1aea261c0f5065e197437f828905ba1b9460084c30c461baa37fc65d01ea19f65f486ee8cbb03d4387465b86c2188c14486fe8b731a0c3dd427d81ea0d0c13e86e510be19743db427d81ea0d0c2dc865b1026300413e465b97b20d842e185170d161ef22dcc34309860d844098c010ddd130e2dd85c30c06145c1d5868b0de9107e3a386d888170a3c451432f865e21e419780f50e0e16a43e6432f8986107c13581c9097e19f40d6840b065e279a261c0f50b720c4c1a18afd0b7a14e409284c28b7316e420f80f506260d0c1848afd0b7a14e40928bdb0aca09e43d387410f5d16e607a870915fa16f429c865b01ea1c2457e85c30a2e16f429c81250d161b4220fc5b9083e21e22dcc41f0b72107c07a8706883f107c298cbf71039130e18986d309861ea220fc0f50a622f9420f4531836e30940db86d915f61eaa20fc1250dbe28dc3d841df8612077a0b4c0db02d101ae02e841f00d5076e0ed88708a572c3c29c8a3716221b9a081c6b702261eea068c63506c1028627a8bce81030dac0da875b02060622022c36b036a0d1c0e889190aea15dc583853915ea03c40758045018e020403c80d1014214ac298486b961e2c443b34867836a1742430c68717c1178e06d85e2908b0d1c1f74843861a22ca2dcc8bf08de1f322cac8770756212220dc41b0dd9079e5188ae505e62b8a035c35f0b762c1c2de81c31366079c2c78b97050a0ff41dd84af05ea16542dc806b0a1d116658784e109be0a142ac839507fa1162420c61b03a1146e1a1851a84ff0afc13f483f95c628c41788ad2906b08a456a4833954a0f961f289ac905726b46088aa49027)))) (q (q (q (ReplayFast.packedGroup 6 0x27e02a8045068e0d841af80a704c6222a04ec33d068e212c5b38085012b0d84053887e810b16f41e1887a801f05ac02a800f02422204042849901220fe427a8b2510661e22042c055008a0d1c07080b306c202a42dd85bd160e14e4587808501d613840df809d013e01d420780ef020a0254294887e801f05ac02a812101420a2424c809107f207cc44084f511de123422680bf001d028602a8045068e0d842dd8b071102212c2c184c510f5025602282ad08da031427a809501421502090c16b00aa01141a38121055a0fe40ac817710e2168446d85370fda150c2c781670312212a0bbc60711b621c20acc01303860d1c1b085c70a8216f421d8095092e121c0ac80c48243070c090416b80aa01141a3851302a221a443c830f10390546022834700aa144c1b081510b79000e29480eb000614b207ec77b17ee1e4a02ac867008b03f407a804500aa004c07a819d027f0cf429c8b0f092e0efc01c833e808b05ac02280f5027e1d643b38761031a1ce209fc7590ece190420b8c390632211428d824b11fa079409f82e282d7004c07a84490e9a004c02280f504b221140b580f50eb2236c484416b8026096407a83610c362d5a0a8cb0f0026125c26f81990b7d0116022815101ea1d340b5851b098a015602a873882d705ac39885850f1a1ce45fb82a10ec105ae0b584310e621e843b3416b8e621d9c3ca858482af16f45ab8539036204943f2415181ea1d3407a8845008a1cc43b4853f0ecd011600984490026055c07a84f5008a02441fc8737166620ac01c871b0ab61c62022c15701ea1d3407a816b02a20d8428d84310eaa1314022876082d7170c28b868b0e5a06cc5ab4157802611240ab80fc82c321a4186887a82af004c3f48157012200e40e7415781ea21140a885ad16b105463ac828b0ea9052e11080ea824312642e384090fd903f607a874c81c70ce42c040a1836a0282070c14f002502f60dc818e815b0b740f6828906c216f429c8b0f067e0efa052c28905ba18d2051c28f17ad02461fc857e8103070c5ea82f30a3d01ae23c836080cb12dc4ca4045851617a200cc403088e140c2f04017816a2bf2009c013002e0242009c01306b603ec0328017003202b4022806b01c21ef2035c081008b005c00c8065015a01ac022801700320194056833d054e025405180a51102163c2a1853901d601d41f581f9003e0b041df40ad80ca005c0228095017a06f405640bd802e011404a80bd0cde02060408018817b070c2c78bd50a862c1c29c8b0f01d602f409287bf17de2de427040bd817a207a056c347103e1f6c1be890c81530d1c2a08361037e16f429c80848143070c0df87f28033005c009826d014212641b085bd0a720062050c01710fe019400b8045012a20745fb8879014e150405081bb0f65029e14482dd02ad028600b801304da30ba042c7db024a1fba032c0a9002f004c1ad80fb008a025431c801700261ca400981d30aee14e415a4017810a005c0568161014e004c032858d04ee1314050857d0b3a188c3b1406580ca15dc05040658a7203a40928733036601945da40ad8026021400b8739015a15dc29c81250ec20cf413581db07861d8a056c01301432d7c3984017810a011404080130e52029405180a7002602842bb853901d601d41538017067a0fac09081f9003e1c7c160810f05c2134452640178a7203a45878017036e019426f40a180262102042c0130e52004c042886b0aed021600980ac810313d4153845101fa12e440440798c56044a038c6070a8616f40b5835e808b004c1ad804501f501960c18150808b0194048807901020194022807101660974050858d098a03843e081eb01090386164858d098a03843f6884b10f606fc0a0817b032a160a070c7db103209f40f440a180e20114050808180ca0204048c7e310e102060098071008a0194040874d00d7163419e825d00261d4444087ed0f7a21a40a0806b10f6212c0c485f517cd0206032804500e201e43de833d04ba004c3a8858d110221a4035887b0786181c2a185d3077a2cf45fd406b861a01aa03cc0130e9a0196022807101c20204048814b00ca06d43fd40658f8a038c0da834708c602cc5af8c31123215d42bb882d0ca60334583862f15ea03c403c80650b3e0a6c10d81cc81c706d43ed87a501c61f820a5c0810296004c39883e10e51052e07081dc8123020407080130b5a17443ac809101061ca2040c04500e20204050c1770296114405084f5064e0c7423983f30af21212040c04501020ab406280750026219c048c0eb0a720242040c0e1051a0d1c04087c50cfe0d8414587c2810314540b288ab01022152146c0130e520fbc14682bf0a2a1d4a15fc28b0eb10a361b0828d0b790ad62158758851b14e42158be90ebd073626289e5039a225413fc1e310a10736186880110b607343e7427d861a20da13bc7250b8a038c39e426b854e07b433d85c904fe2d2a0edc3ef0b5a1d541868b6281c301140ed82a707aa03820edc2a70026038429c819d8aee02b6345873e808b011443f819d015a01140ed419d808a21fc02287bd015a01140388347033902161a3835f0b7a14e431687a301d603a40df802b17aa218c04e808484c70c34150886c83b71ef41a381da83d70c343dc419d8542173c4344157852621a2086cb070b06212a056c0450153) (ReplayFast.packedGroup 6 0x4a4426404d808a012c17c8b550cdd005e00b804b8026003c2f840178096005c0078343009a01c40db805900f22d5c1b083e705120b743fa4079868601345ab83610c460a243634059809a024402c4071809a1fb202cc04d0d95012e0268045100d005e025804d0aca005c3ff404d80e20134059804b0aca004c2f8807916be15f42ce82cb00b101e605980130be2190c341801710e221e419e808105120ac2038c0710096159402681c1068a004c00785f100f2005c3838b570c460d8414482dd0df101e600781c1068a18643804071801e1bba02ec00f002617c400b86f0809b003c00985f101c20134025856500ba06cc054800f002617c41a180450cb22d5c32d404d80961594022800f017e0c4c0708343009e06cc0388b5f0b0a0d742ba85770a2e2ecc5da8b63051e14e424f84a10cce246407580cd0196060c03b80bb016e15640a184230bb213fc28084ef0256081c18d82ed009901c6022800f0e1d013e022800f009e1bd202ec0451101013e022800f11ea21dc05180ea8097003c02587310096004c2f8804f00ba01c412e80590e9901c600985f10d0601643a5405d80961a7202cc1c106862d7c4c68b630aee12bc25882eb02e62f8422180c4809f02d4025c04f068e012c23180130be201e402c87db010e070c5b3807100ba2c3c16583e706c20a243f085ff0fe9016603c80130be2013c1a381bf078a016404d85430a8a182404e851f09ce12c425784430ca20bac2b780c5961e14e407584df09c20a14090409d878a2c1c2dd83e7008a1074144809d05ba226a03cc0130be201e4050cb670dc901c61a3807080bb0d1c2dd85bd0c0605bc0828b0f09ce139402e84df096212bc1fe84a10ad9027602c80450cbe21da043c04506d61fca027c04f010e0dac04e4087809e194404380a1002603142f8412180ee0e5434340c58cbe2d9c42640a1808a0dac443408786120282027c04f0fb62fdc366404f8e0e013c00981c30be22bf40b483090b7616f45ea8863058e26cc06a84b1095e059c00b8458809f011432c404b8096013c3b3408183820d141b085c7034e16f42228443095e14e458783bf01d6137c15c807709422182027c0a10686021c040804f05320d6c1b085bd0a722c3c075807509be301c2704087810e028205ac0450ed1021e027804b010e0bfc3ed80170e65021e1a18299008a1dac0ef873a81030114027804b06620bfc341872e809f02840228c1b00961a8434986a30a8e18242ce8607161e0adc34d8afd0d3e0b9414482930bfe1a62025c081100a028402780870102012c12e829903861f6c1a38361034e15042e385bb0b7a026404b843d160e2e5c17a859304aa029e29c80e9050a1432043c081008a012c027880f010e202c022880f05320d1c1b085bd0a7230b4207833d06b60482043c7db05320d1c05a83608103013c1e285450c12021c2d0809b0a3e2c0c2a1804b083a0a540538443088a038400985f1095e0a2458780810bfe20a2040cb0f037e097426f84e1050a0202053c3c516062c1c2dd80130be22bf445e4087810e0114465408784c2013e36580a100f21c340df83470a8e1104133860715ee0a140274079808a1c3a025c04b010e01e4048c6830ff101e61a380450ffa01e44074087817e01141e280590136150c2a28b0f0c120984189841d116e20c4331851f0b42038425784b10886137c27080818942192c0b1404b868e012c3678c390d91013e04080d90a79012e05f8709068e012c027853f0bc61b9a027c04502921612025c2c5008b013c022804b04f21592025c00f009e004c12c80450fb6012c043865f0e71021e02286d8809f003c009804b008a17c41a1841f0205012e40e8045818a0724009800f004217c41a180a709ea02ac13c804500aa0dec216804f0122021c5aa83610512012c56387c704261662043c0170686021c1b083e7081607544494091802617c400b8343042a2d5c3e38bb517660d843118265093a0a2456386f717721bea043c5c307ae055a027c0ab002609e402784f507e6003c2f88343002e021c3b7887909520b8c04881f705561e1a043c00f002617c413c84f5009e005c01080550d8a1b843568123010e0c3453740a7814e004c00785f1068604fc09683b2827f003c00985f10686005c09f8707025b040c052c0a508bd029e43f8141001e004c2f8834306b6054419e80a7066a04b41b04151801e004c2f883430831050600780130be2005c43c413f8532040a096c5bd081e14e4090c3bf01d60cb430b410f8de61dbc43a410d98721bb2080c113109103160078b50817f008400940a9836619b41a181b316be0d742ba85770afa2ecc5da8b5b16c614e4250849f123203ac08280cd0196060c03b80bb016e14740a184230bb213bc28084ff0b26081c09582ed0a1102862f88012813f06e408040958282055408786b0810f02ac1f986eb0de207cc127408594d6298c11d899880ab07640964045897a2972007c0850026025400780870c25003e0098055008a0d1c007849906c216f4587849709be1274048c03905c5003e04a8013001e015412c88810e6e0244009800f008a00e425b84970c0e150c2e9409580260154022834702a2112409f85bd012902763ed8bf70fdd003e007808580aa14c443c400f802601140078449067a015404e8881098a027c2dd810d0109)) (q (ReplayFast.packedGroup 6 0x2cc04b827f0625025e335804c811b226c03dc82702fa21440db8bf700f603540268c010d16166c1898577069e05e404685e7112101ee06c80d50df21d540db81d10aee2c3c29c8575020a180c583834d0b4a03bc1de85a10132025c21f843d01d603a427084df00f6031c20a840c82fb035437c4177809a03dc3aa40d981ee013206ac0f9009902364508179113902161a785fa8067021401989ef047225d2019c033048625ba042c97313ea27b41c8808480ff01fc046824304722852046c981046e25f203fca1712fe08ec50940678f2201fc046402b89f21be444788f710a1004e27b801310a206e444786791131004e19d8689054a03dc0b280af0df2282c3aa4007869606d44a3867903a224645d98bb50aea15dc2088b07020a14e407780eb01b20354033802b000e14a4285850700260514287851d0ade12440c1817c82eb07fc61d81fc82e31b8437881870da505a609285e509c5014602885b482c7051c06080c302ea075c0b84161857a12ec253839c82b305640b1816102d226f20b9c5b71485012e390879f00961e720b6caa308d22aaa0b5ca9f08ce2a82081c21914a9033e4eb846513b100ce1678032816b044c07480b5019e040a0abc0ad17ee0402007c46309fa003c5fa40f182ae0d34078416982c6089c4e54167947e29a45f8899682c705640b0823d044a26fa0b0c241047e20d20acc7031166090c1168ad082af0d34229415583c218c2078c41701e105463bc8bf70f1503c62af8269124617d40158b07020a03bc21080f082930694308837e822b0b4408a8b45024500ce11b8b290065050e1fe838e801f003c5f9402d801e00b20a0c00f093504fe0078c0e8267003c5f64131801e23b2096c00f0a9904ae007863e824f003c3464123801e0c42090c00f0629045e0078316821f003c3f3410d801e213a085c00f10c9040e00788ac8203003c44140f3801e2302070c00f1111036e007874281a3003c3a740bf801e1eb205ac00f105d02b600788208153003c3eb40a5801e1dc2051c00f116902760db87c68127136c26e8208809303dc02483f107ee0274098863b07f203e404986b109ee183437240958246036c50f4093813a1b2436786c30d26105c0dd8bb30d89023635486af0d4a0254353404980920fc41fb809d026213dc31d83f9014602340e4809308661fb405286710f0d029643f8789082e048c52f408d814a01241fb809d09ee18ec1a880b3015e0fe404687eb0fe2105c5008133099a13aa052c0a300920fc41fb809d0262029405980af0e36023447d40a5814601241f883f7013a04c405980af01361e3c4fe40a38092212a03ec07d00fe1dca024c0b307ee027461483f7013a0fe427b8049140603dc1c1404987ee027427b8a9d0c760294051800f049226b454384cd00922aba051c4f7152a0a4405140a580ea02cc1fb809d09ee30a44ef40a38b961f1a04ec4f7013a071c5cd409d87be2f32048c00f0f2d021e03880348103003c3e84079801e231a038c00f01f2230407a80f90042078c00c406d80c22fdc00788ba80d7003c4534069801e200a030c00f1071017624a85a480b309d459f404f84660b4c0278681046a2af2027c241159d0136007889680971ae41de4045801e1c2a01ac00f10f9008600787648033003c42e401784360182009c34b050d003e007802101c2012c00c801708c6004c2528034802f012c1a18013008a16ec29b8afd0c461b5c36d80170da9011600980190096180c1d586d08043004c070804b008a013401084a510450086022804d00960d0c009829906c216ec30183ab00410136022804b0686013400986d30dba2fa461c828905261b5c16e86d4808b012c1a18013008a1b7c423882506ba06c440b404d8032004c20f804d078e045c40e404d8cfa006201ac0131039008640886d1022e205200cc045107a004e0078012802f0cf40564013809a013c00c804b0686005c009814700420164217805d036e05cc57f8b5709ca10ec1b084ad024e0a24244864f0b820fb41f984cf006a05b4104819702be042c036405d809a0174038816080b301640258309068601a40db811716ae0d8405288bc80d3012c1868343002e017419e807110da0a641b085bb0b7a05bc58783bf0e92137c193849d01e5017635a804a80b3012c186830900960d0c0098059036e30040b98b5708760d84144832b00ba17041fc86e280bb1c4403886fc80b3017403886ea8033013c00c868300960164600885480b3013c00c868300960d0c02284ed06c216ec301859480330134027804b061a0d0c00c86f70dd606dc5ab806a8033005c02c8463009a013c025834302ca0fe437781b702e62fa457f84e508760a241dd82eb090e103c27089230bea097c2c9806900310166027804b068601640db8b5701a10166086810e809f013c026804b061a011402c889b00e30cf4025834301590166026804b0612011445f404f80960d0c02c804f00960d0c0228627020501660258343008a15ec1b085c30a2e0162026c00f009a012c17c85bb0c0601c41d585bd0a722c3c00b835b09be2a0c24e86e100f20402038c04b05f216f429c85c30a2e2c3c1a1801706b6137c24e8059022601c403cc5dd064e03cc07d4071808a013c345885880b3011426186f4809b01341a2835f0b7616f42e186030a72145c02581250756) (ReplayFast.packedGroup 6 0x2692030c00306de02b202ec0c7030e267a024c0b5011a01fc0638a88808b000c1a7801b09922e3a015c24f005500d600181d909ad00b60a38baf163500860df8002801f06ec007810714e9000e01680450152000a00cc4d516e5003e0dd810700262682001c00300c20082001c02d008a000c02480350c6215d42bb8b070a72052c02e400380f2003c01a806b00c200640108165092a01e401680610c2a074431880d701a615d42bb8b07020a14e4001805c80d70264030c02d038d011e0c6819a805b00d405980ed00c200b4231809f039615dc58785390aea15a405380b300da01ac09380a50216028c08980e901d628dc27084df0112195c0668077072a127c1898401008e12d40e0406b805a118c04f81cb0aee2c3c29c80b300d60c4c600898d069212c4257812b022628dc270814309bd01ae016809f039601b42bb853902260f0c19e806a814f00b404f806d039615dc29c80a7015612a408982e303ee01aa053c02d016600cc189809f039615d458380190b06008204fc133036a06cc0d8810f04f2036a023c53901d2032c32b856b0322100402384230bb6141a016c03500c2006401680b3062601e43458577161e14e42ba8569036205ec26f84e1089e03a407581050a3a127c2508411019a032c03b809f01ba029c2858375028a12d405e409f819a128424f817b036214740c8809f096a1462061c4a700b5030654e8a7d002626b205fc0c700ce268a05ac9a7151605fc54b40ad8122025431b818915d102560638013158902460b589ce807f00fc54e408782fe053406c89ae81030674347406980d202044ac80c711b902060bf806711c901a60ed88e080ab28bc1798adc80930abc153806b0a2a0abc04080c301820124043805508a2068a02ac18d054e030c024815f033201a459e85fd00550126060818d00d20abc153847508fe021c02a8bbd00922d34193831d032e067c0ae82de80d3058c1578069012203d41578021055e00640438095006603ca048c2af0121026609f814101a1021e04382af00d9021e04c82af01860a9c05a80870122063405680bf057a0b7c17184c7063d02fe0c08199132902b60c680ad0332057c23e842d084e0f640b08208815b0634015847d073e058405640b58132030406182af054e063459e80b5162e021a05ac18d0346056c23e80b48133063415380c308ea057c0cc8099167a2eb41e781630012047c23040b5833200aa056c3ed08ee082410b832d06420b7a038c0bb13550156038805501f501c6019805500e20434068810101c216c405640a98066021a04cc47700550156019815701ea0c4c02280ab04f204c40e585770a7202d451b80eb03aa01d402a80bf02fa02a202ac099085e077c140818d09ea00cc02a81c283bf10bc01c815e813302cc07d402d806600b200ec01d013107764ed8013159506e61e081b88233046455a89b102ee2ac20ddc1bb1501073617d85668233268c08c8a7e830703640c189cc80230ddc0e680111681076e4aa807f12b907661b7804e83af2dd401141d383a62afc0638ac283a706240098ae683a3244442041cf830605fc55f41cd86f207dc12d41c983922b045718183139d07260e48abb02fe26e20e4c0d9002627220e3c0f50089070e53e8a87023226b20dfc04d06de045c0df817702f22ba20e0c4df09c228dc32a41bf93822b640638ad68377269408c8a78820f05dc083899e8343065c2f9418d85520a7c03582ad055200d42c4804482e70bf400b416b93a6061c4dc415b82b6065c59d4121813a1c8a08bc9cf13a605ac4e040bf817e0b5405440a38266166c051403f935a05fc54a40259312290401280c7007e290a012c025007f135452640259312283401281bb147a287401f8a41148604b451d8245147e04842d98065002e148c29285ab0baa045c0c682d108d605cc52481a1148904864c48a0d004a06ec51e8a1d007e290409085af0a4e019400b41bb837626220dec34f12d906ee5208177149a132c02182051482292c1778b490b22149c0dd80b30c16009450641bb860a0c4a0d0c405034106e6084818b05cd069e25b82aa834b17bc34441a383ae2cea0d0c3cd09250676356853b0d65065619c81a28243086c09041178436045a0c7c21b0415063610d8372802708e400941898476004a0c3c2370025060e11a801282ff08fc009417d8616004a0bcc22f002505de116801282d708ac00941598452004a0a6c225002504661118012820f087c00940ef843a004a063c243002501fe120801280cf08f4009404997960f4201ec365082500ce063866b020e13dc1aa80ef06e200cc0248477120a0ec2019c14d0026131406384bf09ee135c1aa80ef06e218740d0819f032e19ac08382e909b2026c18283290ae600f435e811916662eb433982af075e01fc22585cd132a019c019414d818e13dc25f84d701de131433581070c8e15ca077c4bf063d0366118801281ab053444240c7898a01b204dc4bb0c21007600e82f105de28a204cca23003a0bcc54240978e3e026c3ba407b951e01ec0b5408d9346269c23489a880f72a3c234846b154d013e0278253002500be01781990bf209bc4b6404d84a20564009402b82fe004e434807b11360234015846300260132046c0970fe900ae06a808d013200ac0264099812e013404680130fed025e0bb808d02fa))) (q (q (ReplayFast.packedGroup 6 0x265402281208063032c32c85f700cd00b602780111642080a00dc04d079e186c0278039096e032c0088661010a1c344ca805a800b01e403b80a7013e013c0268011000a2c8400884b700a2006c1e780390406021402883cf019600442da80b108ae022c0d0813480370ea4310839b086a0684016400581960c4c0278039009a12dc025840f000a032c00d4005881e001402783a9040609c460586210072013425b801100e22654012807d087200c4046407d907605a43ce404b802201ec41d8995009612cc3cf406180b6166c3c8405b8e021a3c07886b280ab015456b40478022016a001c089000600763ee81c2802300441fc818d04a600441fc80ab00c200740c68ac7096e00e402381ef0556021a023c011031a2b1c03e8091021602542c6809707022cd40558061003a00440c6804704f6198204bc011031a01f4255833301b502560488011031a2b1c055820301c6011c06180e8812300441fc818d00fa23e40fa8381038a12ac06d40878166021a030c07d01960c4a00ec0cb0dde0074008892b07f202ac0c684e1081e120c21d8348803b02ac00e86ef00c2160c3724061814e004435180bd01c203cc349869f0366309434a401d814e1bbc5838575003a1a8c0708b5f0d25007658385750c621bba008c0cb00fa0c4c008807d0fba133400e401180fa0044052802104220182043c7890f221ac447b8780802302ac03e80110fba021a008c0ab00fa0044026407d80fa0404048809701a202545a084c1171d025e15e8009020d02560868091820201f40488219004201f408083e9012301f405580c080fb063400680ab008d019e34b809d0d45011631885750f362c1c1a684a3012e169200fc045003e22a438080a70eb2019c31885770a7203ac05b894700660c4a022c045014e1d9c3868629003d0116148801f014e0112033c29103261d64455834d1766109423384e6808b1c0438681550d3900ee1da83e316e20422017c0d1013100465b2848a8017002c008808915b605dc57540118112275a005c00b0022060c4e3801315c10046044800b13ae004c575400b80222a7c017800b002200ec49087dd0a9e00244ff8053020900be0088ac3079228b43ee82e9005e2cf4532800b00d600ec4908045014a014c17d8aa907f60e941d08a4f091e04dc0dc4053899a0ca2022c053005d002e008803b005e24840058ac3008a014e0e78ab8808b032c15984811591002e10880d101ee002c0048b4103520ddc0fd82d901b100ee4b38941074614ca017c011136e27441d183c9005e00ec0ff402f874623a449087dd0a9e0024100810504de0112008c92107b600444db88e90196273403389c700fa27544c1809501222cf4554899b00a60ba4068802f0272158c4c34095875a18f40ff800b001208440d480ee80fb273403389c711d2248403e8aa9012702441e985671682002407b409180d609bc0e6407d939a019c4e380cb07b6248459e899b00a60ba4068802f027201f44c3405386260bcc4c34011812201fc06383db15c20044029864500a629b42b38211071628cc5548275140e04240eb89f68023031c03f8ae112c22484068802f14a204f404980cd057a0cdc13780110d09024e1f48b3d14da0ba44b0892100d609bc17d8aa91466062c08485550a6a18cc50c409187b6074a043c08715c6273c0ac8ad6810f021c0bf817715a5021e4e0814d13910216141825708ad0206082838a80fb123c0dc4073812202545748189158101a602e8a7b152e004c4d3405f8232021c056403d8d561dfc3c28719007a1df202dc0cb0565012607382d6803f21c4377829110fd006e27086010a2e1bbc09486310d45003600d811f003e029c06580d1015603b456380dd01360fe40a48099010a06b408d84b7009e0c8c19284f10752003410483a7080e06ac0d7803301020aac03e87c702a1006e00f80d10036013c07680dd1119006e00f80d108f611c400d80d30206072200fc0d1024e01ac04c84d5003e013c065810f002a049c03483a9009a034402f82c300b60124386401f8196043c38680d1024e01ac0538b85023e04ac027804d04e20ea413d81f1041e0324049801f01ca017c17d82c30412016c214840700e602bc16d806302e219642fb860f0d2104ae068812700d6135404c410f81a2049c03580990136134426a8665009e12dc1d4803900b62654027827b0f320094046810f087200c605d8030824f029c065840f00660374095812681ab22a406a861b0b3504ae0958649103605a4439412b8c362eca093c7010e1a19640b881b70cf1020625684cd099602040d3804c823f08345c840319512283c0188a2480e327a40388a90821f05b454840ef81a20b62056ca81151203bc53c4003815a000a086cc210005042e0d28002820f06540014105837a000a080c673000503ee598800281f3144400140f782ea000a042c085000503d6344800281e719a400140e381c6000a076c5e7000503a614b800281c31814001401b8036000a06ec5610005036e1c4800281b3307400140d7987a000a069c397000503461a78002819b0ce400140cb81f2000a05ec351000502ae27d800281530d4c00140a781ee000a052c2a30005028e14e8002813f13dc001409986e2000a044c36f000501e61b6800280ef0da4001406d86ce000a035c33b0005017602e8a790312) (ReplayFast.packedGroup 5 0x5e456b8963002d002600780090026045c063817715b1004e0098073002f0054049401391d6031c4b54009801e01cc0658a2b002e0bcc18980d1060a2e3c06b862500b2002c009863d0aa2009c0048b3d175a00644e9899d019e0e3401d4019818e295c4fd8a730732054c0974013802e0bcc009401793ba031c57840138026031c4ed8993130a19d408a401395de295c4fd8a1b02a60452007ca9d001e08140658a2b05e2004c189400f8196003c0098313099a0152009c4cd0609003e00780091685003e54e8017001e134c009801d01a200440e1809b05d223ac06580151456077416681230b4e11741598b3d00d6014c001899d05f604244ee4017950e27fc3ee80d1099a2e3a007c01101960acc0e185df140a28ac4dc8943002a01ac59e87dd14ce0ba4068805305f6026c19b8acd00060ae4084818b037215542ab848f0a6a16ac29280df0246008c024400d81a203e2001c00d001e028c00b80390005003e0018039001a003a001c021099a00340018019019601ac017802b85ee0c4a00cc4d50041000e010800d0032133418280a30005006600880a307460fec1e580188043003402680a300410036006803100c900360158247079200c4051806b07ee08245798019001a175a018c0390056028c02780a300d60f2412383a50412095c579811d01f500ae0138069167a1f741e480d100560e9400c402b81da0fea013c02b0fba0344013402b80722cf44ca402781da0c1a012c0310169005e126805e80030f6c065802b0082010c022804f002e00e401289950726009c0008035006d000638080010a4214942a485d50726009c59780570772053c041808f13c1005e25b8016806f296405c80bb13fa00dc4f040458112005c0208245096e010c530839114f9010e01580cb0022010c00f89a2808726940208017048a267c096897a808300ac0658011056600c605f89a500fe2a22015c031002e0f6c25b8039004a26541c9802b153a26b453080c7004e00d61dc804102e62cba018c3db00ba028c027402b89a2132c00b84b707b6022401a8039004a265401580bf0aba00160f8800502a100ae52d8a9b15322844513818b030a1dda00bc03105d20f6c010804d014600ac044810d164a00941f28045004e2a1c1db8043031e162c00b404587b6013404489ac80630f6c0268089019601bc189402d8196004400f401b8e2e1c6434585770a72044c092871d03da1d82002c04f0072013425b8011000a003400d807b107626545fb879c803700140068079014e027c02680cb00220f3c016801b165a021200dc09f000a013400680a700f2013c01c84b70022006c03a80b10062)) (q (ReplayFast.packedGroup 4 0x1454a806b005900060038000800b001404c40018012022400040098196011c0448249099a0c1401540078112001407c8008800b032c00280a90d3a0014054874d0196001c06883130682002c0db8129131a166c2ba85770afa12c4257860309ce10f4065800501a20c4c0548341063a0c9c06283bf0ae20aec3b0400b817a02a40028768800f02a40088767000b02f40028011119602f400288810196001405e870f0196034405e8005062618c42ba8577160e14e42c18007146e1f52003c14f000d001606580d10626028406580d106260d0400286310aea2c344c6816f095a01dc03681e70172273a002c0cb01a20c4c5b3884a8003000455240038196013425b804f0072000c189800b0022001400f8a3f02ce03fc00680cd01ea029c01e87890d62078c00d400d800a032c02684b7009e00e4008801f02ce03f2002c04d096e013c01c800b0052265407e400381960044068809b001a007c0018004801b00cc0058011009e01345c8820f00c600e40b380050196029c06e87890c36018406a870c800b013c005800d00520012005c00b01120022005c02509aa002601f80151456003c039800912c6273c574817915ae004c576804704de09cc13a8b3d001627e4537813b0212154c2ab85490a4a04440118a531412020406b4013939e) (ReplayFast.packedGroup 0 0x509aa000400140058002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16991 : (runProg 6 (evenMask 217) (s16991,get4 s16991 0) p16991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h62 h64 h76 h80 h88 h92 h103 h108 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u76 Z1449 76) 92) 124)
  have u90 := (R u124 (R u92 (R u76 Z1455 76) 92) 124)
  have u96 := (R u124 (R u92 (R u76 Z1458 76) 92) 124)
  have u84 := (R u124 (R u92 (R u76 Z1459 76) 92) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u14 Z1510 14) 29) 62)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s16991 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5560 u39 39) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1762,(R (R Z7113 u24 24) u88 88),Z1762,Z1762⟩,(R u49 Z2688 49),Z3879⟩,⟨⟨(R u14 Z264 14),(R (R (R Z5731 u39 39) u96 96) u103 103),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1973,(R (R (R Z7653 u24 24) u88 88) u108 108),Z1973,Z1973⟩,Z2883,Z4652⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z6246 u24 24) u75 75) u88 88),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R (R Z2237 u75 75) u108 108),Z3318,(R (R Z4868 u39 39) u103 103)⟩,⟨⟨(R (R Z1304 u90 90) u91 91),(R (R Z6758 u68 68) u74 74),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,(R u113 Z2512 113),Z3620,(R (R (R (R Z5355 u39 39) u84 84) u91 91) u103 103)⟩⟩,⟨⟨⟨Z35,(R (R Z5603 u90 90) u96 96),Z35,Z35⟩,⟨Z1821,(R (R (R Z7333 u24 24) u75 75) u88 88),Z1821,Z1821⟩,(R u62 Z2754 62),(R Z4254 u84 84)⟩,⟨⟨(R Z323 u39 39),Z5775,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z2069,(R (R Z7674 u24 24) u88 88),Z2069,Z2069⟩,(R u62 Z2964 62),Z4780⟩,⟨⟨(R Z934 u90 90),(R (R Z6474 u24 24) u88 88),(R Z934 u90 90),(R Z934 u90 90)⟩,(R u109 Z2315 109),Z3352,(R Z5204 u84 84)⟩,⟨⟨(R u93 Z1491 93),(R (R (R Z6820 u24 24) u68 68) u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2550 113),Z3710,(R Z5418 u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5634 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1837,(R (R (R Z7505 u24 24) u88 88) u108 108),Z1837,Z1837⟩,Z2796,(R Z4519 u96 96)⟩,⟨⟨(R u80 Z388 80),(R (R Z5823 u39 39) u103 103),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u109 Z2116 109),(R (R Z7753 u64 64) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3033 124),(R Z4813 u90 90)⟩,⟨⟨(R u29 Z1044 29),Z6552,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2382,Z3460,(R Z5252 u91 91)⟩,⟨⟨(R u29 Z1568 29),(R (R Z6855 u64 64) u68 68),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2590 49),Z3763,(R Z5458 u96 96)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z5686 u39 39) u91 91) u103 103),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1934,(R (R (R Z7577 u24 24) u64 64) u88 88),Z1934,Z1934⟩,(R Z2839 u103 103),Z4604⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z6002 u68 68) u108 108),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z7798 u108 108),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z4838 u91 91) u96 96)⟩,⟨⟨(R Z1145 u88 88),(R Z6636 u108 108),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3531,(R (R Z5285 u39 39) u103 103)⟩,⟨⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6959 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2649 u60 60),Z3824,(R Z5523 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5566,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1788 u39 39),(R (R Z7157 u64 64) u108 108),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2719 113),Z3885⟩,⟨⟨Z292,(R Z5738 u96 96),Z292,Z292⟩,⟨Z2030,(R (R (R Z7660 u24 24) u88 88) u108 108),Z2030,Z2030⟩,(R Z2890 u88 88),Z4694⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6402 u24 24) u88 88),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2243,Z3323,(R (R Z4877 u39 39) u103 103)⟩,⟨⟨Z1376,(R (R (R Z6794 u24 24) u68 68) u88 88),Z1376,Z1376⟩,(R u113 Z2518 113),Z3641,(R (R (R (R Z5365 u39 39) u84 84) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5613 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1825,(R (R (R Z7341 u24 24) u75 75) u88 88),Z1825,Z1825⟩,Z2770,(R Z4288 u84 84)⟩,⟨⟨Z343,(R (R Z5792 u39 39) u103 103),Z343,Z343⟩,⟨Z2073,(R (R Z7680 u24 24) u88 88),Z2073,Z2073⟩,(R u124 Z2986 124),(R (R Z4786 u84 84) u90 90)⟩,⟨⟨Z954,(R (R Z6484 u24 24) u88 88),Z954,Z954⟩,(R u109 Z2319 109),Z3372,(R (R Z5214 u39 39) u103 103)⟩,⟨⟨(R u93 Z1497 93),(R (R (R Z6825 u24 24) u68 68) u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2554 113),Z3726,(R (R Z5432 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5654 u91 91) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1850,(R (R Z7509 u24 24) u88 88),Z1850,Z1850⟩,Z2815,(R Z4536 u96 96)⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R (R Z5831 u39 39) u103 103),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z2136,(R Z7762 u64 64),Z2136,Z2136⟩,(R u124 Z3083 124),Z4817⟩,⟨⟨(R u93 Z1077 93),Z6572,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u45 Z2394 45),Z3489,(R Z5258 u96 96)⟩,⟨⟨(R u93 Z1595 93),(R (R Z6862 u64 64) u68 68),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2604 113),Z3769,Z5477⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z5709 u39 39) u96 96) u103 103),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1945 u46 46),Z7606,(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2846,Z4620⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R Z6012 u68 68),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z2189,(R (R Z7822 u64 64) u108 108),Z2189,Z2189⟩,Z3242,(R Z4848 u91 91)⟩,⟨⟨Z1167,Z6664,Z1167,Z1167⟩,(R u80 Z2471 80),Z3572,(R (R Z5291 u39 39) u103 103)⟩,⟨⟨Z1735,(R (R Z6979 u24 24) u88 88),Z1735,Z1735⟩,(R Z2653 u60 60),Z3845,(R Z5531 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5587 u90 90) u91 91) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1812 u103 103),(R (R (R (R Z7231 u24 24) u74 74) u88 88) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u62 Z2736 62),Z4015⟩,⟨⟨(R Z298 u78 78),Z5754,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z2046,(R (R Z7664 u24 24) u88 88),Z2046,Z2046⟩,(R u49 Z2913 49),Z4769⟩,⟨⟨Z906,(R (R Z6458 u24 24) u88 88),Z906,Z906⟩,(R (R Z2265 u12 12) u60 60),Z3331,Z4885⟩,⟨⟨(R Z1383 u28 28),(R Z6801 u68 68),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u49 Z2525 49),Z3651,(R (R (R Z5382 u39 39) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5621 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1829,(R (R Z7376 u64 64) u75 75),Z1829,Z1829⟩,Z2779,Z4336⟩,⟨⟨(R Z351 u103 103),Z5806,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z2078 u103 103),Z7733,(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z3016,(R (R (R Z4791 u39 39) u84 84) u103 103)⟩,⟨⟨(R (R Z984 u84 84) u91 91),(R (R (R Z6492 u24 24) u64 64) u88 88),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,(R u109 Z2324 109),Z3412,(R (R Z5227 u39 39) u103 103)⟩,⟨⟨(R u29 Z1554 29),(R Z6840 u68 68),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2558 113),Z3733,(R Z5442 u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5664 u39 39) u91 91) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z7547 u108 108),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,Z2822,Z4568⟩,⟨⟨(R Z483 u12 12),Z5853,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z2152,Z7770,Z2152,Z2152⟩,(R u124 (R u92 Z3091 92) 124),(R (R Z4826 u90 90) u91 91)⟩,⟨⟨Z1105,(R Z6598 u64 64),Z1105,Z1105⟩,(R u109 Z2411 109),Z3498,(R Z5267 u96 96)⟩,⟨⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R Z6869 u68 68),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,(R u113 Z2614 113),Z3793,(R (R Z5483 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z5717 u39 39) u96 96) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1956,Z7618,Z1956,Z1956⟩,Z2867,(R (R Z4627 u39 39) u103 103)⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z6070,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z2198,(R Z7842 u64 64),Z2198,Z2198⟩,Z3261,(R Z4852 u96 96)⟩,⟨⟨(R Z1195 u88 88),(R Z6722 u68 68),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R Z2482 u108 108),Z3595,Z5306⟩,⟨⟨Z1751,(R Z7009 u108 108),Z1751,Z1751⟩,(R u124 Z2662 124),Z3866,(R Z5538 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5598 u90 90) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1817 u103 103),(R (R Z7273 u74 74) u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u62 Z2749 62),Z4032⟩,⟨⟨Z305,(R (R Z5764 u39 39) u103 103),Z305,Z305⟩,⟨Z2050,(R (R (R Z7670 u24 24) u88 88) u108 108),Z2050,Z2050⟩,(R u113 Z2939 113),Z4774⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R (R (R Z6466 u24 24) u88 88) u108 108),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,(R u45 Z2303 45),Z3340,(R (R Z5196 u84 84) u91 91)⟩,⟨⟨(R u93 Z1486 93),(R (R Z6811 u68 68) u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2529 49),Z3670,(R (R (R Z5393 u39 39) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5627 u39 39) u90 90) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1833,(R Z7500 u64 64),Z1833,Z1833⟩,(R Z2786 u126 126),(R (R (R Z4440 u39 39) u90 90) u103 103)⟩,⟨⟨Z360,(R (R Z5817 u39 39) u103 103),Z360,Z360⟩,⟨Z2083,Z7743,Z2083,Z2083⟩,(R u124 Z3026 124),Z4804⟩,⟨⟨Z993,Z6540,Z993,Z993⟩,(R u109 Z2356 109),Z3452,(R (R (R Z5239 u39 39) u90 90) u103 103)⟩,⟨⟨(R u29 Z1564 29),(R (R Z6847 u64 64) u68 68),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2579 49),Z3756,(R Z5454 u96 96)⟩⟩,⟨⟨⟨Z160,(R Z5679 u91 91),Z160,Z160⟩,⟨(R u109 Z1906 109),(R (R Z7570 u24 24) u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2835,Z4597⟩,⟨⟨Z530,(R Z5992 u68 68),Z530,Z530⟩,⟨Z2170,(R Z7786 u64 64),Z2170,Z2170⟩,(R u109 (R u93 Z3147 93) 109),(R (R (R Z4830 u39 39) u90 90) u103 103)⟩,⟨⟨Z1140,Z6606,Z1140,Z1140⟩,(R u109 Z2424 109),Z3506,(R (R Z5277 u39 39) u103 103)⟩,⟨⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6880 u64 64) u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2626,Z3810,(R (R Z5509 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u14 Z255 14),(R (R (R Z5725 u39 39) u96 96) u103 103),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1967,(R (R (R Z7645 u24 24) u88 88) u108 108),Z1967,Z1967⟩,Z2874,(R (R Z4632 u39 39) u103 103)⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z6118,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,Z2212,Z3298,(R (R Z4860 u39 39) u103 103)⟩,⟨⟨(R Z1199 u88 88),(R (R (R Z6736 u24 24) u68 68) u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u113 Z2507 113),Z3616,(R (R (R Z5341 u84 84) u90 90) u96 96)⟩,⟨⟨Z1756,(R (R Z7021 u64 64) u108 108),Z1756,Z1756⟩,(R u124 Z2671 124),Z3875,(R (R Z5551 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5561 u39 39) u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1763,(R (R (R Z7117 u24 24) u64 64) u88 88),Z1763,Z1763⟩,(R u49 Z2693 49),Z3880⟩,⟨⟨(R u14 Z267 14),(R Z5733 u96 96),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1974,(R (R Z7654 u24 24) u88 88),Z1974,Z1974⟩,Z2887,Z4656⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6272 u75 75),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R (R Z2238 u75 75) u108 108),Z3319,Z4872⟩,⟨⟨Z1317,(R (R Z6759 u68 68) u74 74),Z1317,Z1317⟩,(R u113 Z2513 113),Z3633,(R (R Z5359 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5604 u90 90) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1822,(R (R (R Z7334 u24 24) u75 75) u88 88),Z1822,Z1822⟩,Z2757,(R Z4275 u84 84)⟩,⟨⟨Z329,(R (R Z5789 u39 39) u103 103),Z329,Z329⟩,⟨Z2070,(R (R Z7675 u24 24) u88 88),Z2070,Z2070⟩,(R u62 Z2965 62),Z4783⟩,⟨⟨Z941,(R (R Z6478 u24 24) u88 88),Z941,Z941⟩,(R u109 Z2316 109),Z3355,(R Z5207 u84 84)⟩,⟨⟨(R u93 Z1492 93),(R (R (R Z6821 u24 24) u68 68) u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2551 113),Z3715,(R Z5420 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5637 u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1838,(R (R Z7506 u24 24) u88 88),Z1838,Z1838⟩,Z2802,(R (R (R Z4521 u39 39) u96 96) u103 103)⟩,⟨⟨(R u80 Z394 80),(R (R Z5824 u39 39) u103 103),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u109 Z2121 109),Z7754,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3051 u91 91),(R Z4814 u91 91)⟩,⟨⟨(R u29 Z1057 29),(R Z6566 u64 64),(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R u45 Z2383 45),Z3462,(R Z5253 u91 91)⟩,⟨⟨(R u29 Z1569 29),(R (R Z6856 u68 68) u108 108),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2591 49),Z3764,(R (R Z5465 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5698 u91 91),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1937,(R Z7590 u108 108),Z1937,Z1937⟩,Z2840,Z4605⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z6004 u68 68) u108 108),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z2186 u74 74) u108 108),(R (R Z7802 u64 64) u108 108),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R Z4839 u91 91)⟩,⟨⟨(R Z1147 u88 88),(R (R Z6650 u64 64) u108 108),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R (R (R Z2461 u16 16) u46 46) u64 64),Z3536,(R (R Z5286 u39 39) u103 103)⟩,⟨⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6974 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2650 u60 60),Z3827,(R (R (R Z5524 u39 39) u91 91) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5571,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1789,(R (R (R (R Z7176 u24 24) u74 74) u75 75) u88 88),Z1789,Z1789⟩,(R u113 Z2720 113),(R Z3911 u84 84)⟩,⟨⟨(R Z294 u78 78),(R Z5739 u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z2041,(R (R Z7661 u24 24) u88 88),Z2041,Z2041⟩,(R Z2891 u88 88),Z4696⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6404 u24 24) u88 88),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2244,Z3325,(R (R Z4878 u39 39) u103 103)⟩,⟨⟨Z1380,(R Z6796 u68 68),Z1380,Z1380⟩,(R u113 Z2521 113),Z3642,(R (R Z5366 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5616 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1826,(R (R (R (R Z7342 u24 24) u64 64) u75 75) u88 88),Z1826,Z1826⟩,Z2772,(R Z4296 u84 84)⟩,⟨⟨(R Z348 u103 103),(R (R Z5795 u39 39) u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z2074,(R (R Z7682 u24 24) u88 88),Z2074,Z2074⟩,(R (R Z2997 u90 90) u126 126),(R (R Z4787 u84 84) u91 91)⟩,⟨⟨Z955,(R (R Z6486 u24 24) u88 88),Z955,Z955⟩,(R u109 Z2321 109),Z3382,Z5218⟩,⟨⟨(R u93 Z1499 93),(R (R (R Z6826 u24 24) u68 68) u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2555 113),Z3729,(R (R (R Z5435 u39 39) u90 90) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z5655 u39 39) u91 91) u96 96) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1865 u108 108),(R (R Z7510 u24 24) u88 88),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2817,Z4555⟩,⟨⟨(R u14 Z465 14),(R (R Z5834 u39 39) u103 103),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z2146,(R Z7767 u64 64),Z2146,Z2146⟩,(R u124 (R u92 Z3085 92) 124),(R (R Z4818 u39 39) u103 103)⟩,⟨⟨(R u93 Z1083 93),(R Z6574 u108 108),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u45 Z2395 45),Z3493,(R Z5259 u96 96)⟩,⟨⟨(R (R (R (R Z1627 u16 16) u24 24) u28 28) u30 30),(R (R Z6863 u68 68) u108 108),(R (R (R (R Z1627 u16 16) u24 24) u28 28) u30 30),(R (R (R (R Z1627 u16 16) u24 24) u28 28) u30 30)⟩,(R u113 Z2605 113),Z3771,Z5480⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z5710 u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1946 u46 46),(R Z7612 u108 108),(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z2852,(R (R Z4623 u39 39) u103 103)⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R Z6026 u64 64) u68 68),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z2192,(R (R Z7826 u64 64) u108 108),Z2192,Z2192⟩,Z3258,(R Z4849 u96 96)⟩,⟨⟨(R Z1171 u24 24),(R Z6670 u64 64),(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R u80 Z2476 80),Z3575,Z5297⟩,⟨⟨Z1736,(R (R (R Z6981 u24 24) u64 64) u88 88),Z1736,Z1736⟩,(R Z2654 u60 60),Z3854,(R Z5533 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5590 u39 39) u90 90) u91 91) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1813 u103 103),(R (R Z7250 u74 74) u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u62 Z2742 62),(R (R Z4019 u39 39) u103 103)⟩,⟨⟨(R Z299 u78 78),(R (R Z5761 u39 39) u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z2047,(R (R Z7665 u24 24) u88 88),Z2047,Z2047⟩,(R u113 Z2921 113),Z4770⟩,⟨⟨Z907,(R (R Z6460 u24 24) u88 88),Z907,Z907⟩,(R (R Z2266 u12 12) u60 60),Z3335,Z4888⟩,⟨⟨(R u29 Z1474 29),(R (R Z6805 u64 64) u68 68),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2526 49),Z3661,(R (R (R Z5390 u39 39) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5624 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1830,(R (R Z7378 u75 75) u108 108),Z1830,Z1830⟩,(R Z2781 u126 126),(R (R Z4338 u39 39) u103 103)⟩,⟨⟨Z353,Z5807,Z353,Z353⟩,⟨(R Z2079 u103 103),(R Z7740 u64 64),(R Z2079 u103 103),(R Z2079 u103 103)⟩,Z3018,(R Z4798 u84 84)⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z6534,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,(R u109 Z2325 109),Z3417,Z5228⟩,⟨⟨(R u29 Z1555 29),(R (R Z6841 u68 68) u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2574,Z3735,(R (R Z5443 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5668 u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R Z7551 u64 64) u108 108),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,Z2828,(R (R Z4589 u39 39) u103 103)⟩,⟨⟨Z524,Z5865,Z524,Z524⟩,⟨Z2156,(R Z7775 u64 64),Z2156,Z2156⟩,(R u124 (R u92 Z3093 92) 124),(R (R Z4827 u90 90) u96 96)⟩,⟨⟨Z1114,(R Z6600 u64 64),Z1114,Z1114⟩,(R u109 Z2412 109),Z3500,Z5268⟩,⟨⟨(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R Z6873 u64 64) u68 68),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64)⟩,(R u113 Z2615 113),Z3794,(R (R Z5484 u39 39) u103 103)⟩⟩,⟨⟨⟨Z244,(R Z5718 u96 96),Z244,Z244⟩,⟨Z1962,(R Z7622 u64 64),Z1962,Z1962⟩,Z2868,(R (R Z4628 u39 39) u103 103)⟩,⟨⟨(R Z776 u75 75),Z6072,(R Z776 u75 75),(R Z776 u75 75)⟩,Z2199,Z3263,(R Z4855 u96 96)⟩,⟨⟨(R Z1196 u88 88),(R (R Z6724 u68 68) u108 108),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u49 Z2490 49),Z3613,(R Z5318 u84 84)⟩,⟨⟨Z1752,(R Z7015 u64 64),Z1752,Z1752⟩,(R u124 Z2665 124),Z3868,(R Z5541 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5599 u90 90) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1818,(R (R Z7282 u64 64) u74 74),Z1818,Z1818⟩,Z2750,(R (R Z4223 u39 39) u103 103)⟩,⟨⟨Z308,(R (R Z5767 u39 39) u103 103),Z308,Z308⟩,⟨(R Z2053 u39 39),(R (R (R Z7671 u24 24) u88 88) u108 108),(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z2942,Z4775⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R (R (R Z6468 u24 24) u88 88) u108 108),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),Z3341,(R (R Z5197 u84 84) u96 96)⟩,⟨⟨(R u93 Z1487 93),(R Z6813 u68 68),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2530 49),Z3675,(R (R (R Z5396 u39 39) u84 84) u103 103)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5628 u39 39) u90 90) u103 103),Z88,Z88⟩,⟨Z1834,(R (R Z7502 u24 24) u88 88),Z1834,Z1834⟩,Z2787,(R Z4444 u90 90)⟩,⟨⟨Z366,(R (R Z5818 u39 39) u103 103),Z366,Z366⟩,⟨(R u45 Z2084 45),(R Z7747 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3028 124),(R (R Z4805 u39 39) u103 103)⟩,⟨⟨Z999,(R Z6542 u108 108),Z999,Z999⟩,(R u109 Z2357 109),Z3455,(R Z5246 u90 90)⟩,⟨⟨(R u29 Z1565 29),(R Z6848 u68 68),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2586 49),Z3758,(R Z5455 u96 96)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z5681 u39 39) u91 91) u103 103),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1920 u103 103),(R (R (R Z7571 u24 24) u88 88) u108 108),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R Z2836 u103 103),Z4599⟩,⟨⟨Z531,(R Z5996 u68 68),Z531,Z531⟩,⟨Z2179,(R Z7790 u64 64),Z2179,Z2179⟩,(R u109 (R u93 Z3150 93) 109),(R Z4831 u90 90)⟩,⟨⟨(R Z1142 u88 88),Z6608,(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2435,Z3512,Z5279⟩,⟨⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6882 u64 64) u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2628,Z3813,(R (R (R Z5513 u39 39) u90 90) u103 103)⟩⟩,⟨⟨⟨(R u14 Z258 14),(R (R (R Z5726 u39 39) u96 96) u103 103),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1969,(R (R Z7646 u24 24) u88 88),Z1969,Z1969⟩,Z2877,(R (R Z4647 u39 39) u103 103)⟩,⟨⟨(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R Z6122 u24 24) u88 88),(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96)⟩,Z2229,(R u124 Z3307 124),Z4861⟩,⟨⟨(R u29 Z1255 29),(R (R (R (R Z6752 u24 24) u68 68) u74 74) u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2508 113),Z3617,(R (R (R (R Z5344 u39 39) u84 84) u90 90) u103 103)⟩,⟨⟨Z1759,(R Z7026 u64 64),Z1759,Z1759⟩,(R Z2677 u84 84),Z3876,Z5553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5562 u39 39) u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1765,(R Z7136 u64 64),Z1765,Z1765⟩,(R u113 Z2708 113),Z3881⟩,⟨⟨Z270,(R Z5734 u96 96),Z270,Z270⟩,⟨Z1975,(R (R Z7658 u24 24) u88 88),Z1975,Z1975⟩,(R Z2888 u88 88),Z4660⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6354 u24 24) u88 88),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R (R Z2239 u75 75) u108 108),Z3320,Z4875⟩,⟨⟨Z1327,(R (R (R Z6763 u64 64) u68 68) u74 74),Z1327,Z1327⟩,(R u113 Z2515 113),Z3637,(R (R Z5362 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5607 u90 90) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1823,(R (R (R Z7335 u24 24) u75 75) u88 88),Z1823,Z1823⟩,Z2763,(R (R (R Z4282 u39 39) u84 84) u103 103)⟩,⟨⟨Z332,(R (R Z5790 u39 39) u103 103),Z332,Z332⟩,⟨Z2071,(R (R (R Z7677 u24 24) u64 64) u88 88),Z2071,Z2071⟩,(R Z2970 u60 60),(R Z4784 u84 84)⟩,⟨⟨Z945,(R (R Z6480 u24 24) u88 88),Z945,Z945⟩,(R u109 Z2317 109),Z3357,Z5212⟩,⟨⟨(R u93 Z1495 93),(R (R (R (R Z6822 u24 24) u68 68) u88 88) u108 108),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2552 113),Z3722,Z5422⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5642 u90 90),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1845,(R (R Z7507 u24 24) u88 88),Z1845,Z1845⟩,Z2805,(R (R (R Z4523 u39 39) u96 96) u103 103)⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R (R Z5827 u39 39) u103 103),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u109 Z2122 109),(R Z7758 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3079 124),(R Z4815 u96 96)⟩,⟨⟨Z1065,(R Z6568 u64 64),Z1065,Z1065⟩,(R u45 Z2385 45),Z3465,(R Z5254 u91 91)⟩,⟨⟨(R u93 Z1593 93),(R Z6857 u68 68),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2602 113),Z3765,(R (R Z5473 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z5701 u91 91),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1940,Z7592,Z1940,Z1940⟩,Z2841,Z4607⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6006 u68 68),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z2187 u74 74),(R Z7817 u64 64),(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R (R Z3234 u61 61) u64 64),(R (R (R Z4841 u39 39) u91 91) u103 103)⟩,⟨⟨Z1148,(R (R Z6652 u64 64) u108 108),Z1148,Z1148⟩,Z2469,Z3559,(R (R Z5287 u39 39) u103 103)⟩,⟨⟨Z1712,(R (R Z6976 u24 24) u88 88),Z1712,Z1712⟩,Z2651,Z3829,(R Z5525 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5573,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1799,(R (R (R Z7203 u24 24) u74 74) u88 88),Z1799,Z1799⟩,Z2731,(R Z3986 u84 84)⟩,⟨⟨(R Z295 u78 78),(R Z5743 u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z2044,(R (R Z7662 u24 24) u88 88),Z2044,Z2044⟩,(R Z2892 u88 88),Z4705⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6454 u24 24) u88 88),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2247,Z3327,(R (R Z4879 u39 39) u103 103)⟩,⟨⟨(R Z1381 u28 28),(R Z6797 u68 68),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u49 Z2523 49),Z3644,(R (R (R Z5374 u39 39) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5617 u39 39) u90 90) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1827,(R Z7357 u75 75),Z1827,Z1827⟩,Z2773,(R Z4325 u96 96)⟩,⟨⟨(R Z349 u103 103),Z5797,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z2075,(R (R (R Z7684 u24 24) u64 64) u88 88),Z2075,Z2075⟩,Z2999,(R (R Z4788 u84 84) u96 96)⟩,⟨⟨Z959,(R (R Z6488 u24 24) u88 88),Z959,Z959⟩,(R u109 Z2322 109),Z3385,(R Z5223 u91 91)⟩,⟨⟨(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z6828 u24 24) u64 64) u68 68) u88 88),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126)⟩,(R u113 Z2556 113),Z3730,(R Z5438 u90 90)⟩⟩,⟨⟨⟨Z113,(R (R Z5656 u91 91) u96 96),Z113,Z113⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R (R Z7511 u24 24) u64 64) u88 88),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,Z2818,(R (R Z4557 u39 39) u103 103)⟩,⟨⟨(R u14 Z476 14),Z5842,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z2150,(R Z7768 u64 64),Z2150,Z2150⟩,(R u124 (R u92 Z3087 92) 124),Z4819⟩,⟨⟨Z1091,(R Z6576 u108 108),Z1091,Z1091⟩,(R u45 Z2398 45),Z3495,(R (R (R Z5260 u39 39) u96 96) u103 103)⟩,⟨⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z6864 u68 68) u108 108),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,(R u113 Z2612 113),Z3773,(R (R Z5481 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5713 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1948 u46 46),(R Z7613 u108 108),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R (R Z2864 u24 24) u64 64),(R (R Z4624 u39 39) u103 103)⟩,⟨⟨Z724,Z6046,Z724,Z724⟩,⟨Z2193,(R (R Z7832 u64 64) u108 108),Z2193,Z2193⟩,Z3259,(R Z4850 u96 96)⟩,⟨⟨(R Z1173 u24 24),(R (R (R Z6719 u24 24) u68 68) u88 88),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u80 Z2477 80),Z3589,Z5299⟩,⟨⟨Z1749,(R Z6994 u108 108),Z1749,Z1749⟩,(R u124 Z2659 124),Z3857,(R (R (R Z5534 u39 39) u96 96) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5594 u90 90) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1814 u103 103),(R Z7251 u74 74),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u62 Z2745 62),Z4024⟩,⟨⟨Z300,(R (R Z5762 u39 39) u103 103),Z300,Z300⟩,⟨Z2048,(R (R (R Z7666 u24 24) u64 64) u88 88),Z2048,Z2048⟩,(R u113 Z2927 113),(R Z4771 u90 90)⟩,⟨⟨Z908,(R (R Z6462 u24 24) u88 88),Z908,Z908⟩,(R (R Z2267 u12 12) u60 60),Z3337,Z4900⟩,⟨⟨(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R (R (R Z6806 u24 24) u68 68) u88 88),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61)⟩,(R u49 Z2527 49),Z3665,(R (R (R Z5391 u39 39) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5625 u39 39) u90 90) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1831,(R (R Z7489 u24 24) u88 88),Z1831,Z1831⟩,(R Z2782 u126 126),(R (R Z4391 u39 39) u103 103)⟩,⟨⟨Z354,Z5810,Z354,Z354⟩,⟨(R Z2080 u103 103),(R Z7741 u108 108),(R Z2080 u103 103),(R Z2080 u103 103)⟩,Z3019,(R Z4800 u90 90)⟩,⟨⟨(R Z988 u91 91),Z6536,(R Z988 u91 91),(R Z988 u91 91)⟩,(R u109 Z2326 109),Z3427,Z5229⟩,⟨⟨(R u29 Z1556 29),(R Z6842 u68 68),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2577 49),Z3739,(R Z5444 u91 91)⟩⟩,⟨⟨⟨Z147,(R (R (R Z5672 u39 39) u91 91) u103 103),Z147,Z147⟩,⟨(R Z1894 u39 39),Z7552,(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2831,(R (R Z4592 u39 39) u103 103)⟩,⟨⟨Z525,(R (R (R Z5982 u24 24) u68 68) u88 88),Z525,Z525⟩,⟨(R Z2159 u46 46),(R Z7776 u108 108),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u124 (R u92 Z3096 92) 124),(R Z4828 u90 90)⟩,⟨⟨(R (R Z1117 u24 24) u30 30),(R Z6602 u108 108),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,(R u109 Z2420 109),Z3503,(R (R Z5269 u39 39) u103 103)⟩,⟨⟨(R u49 (R u1 Z1669 1) 49),(R Z6875 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2616 113),Z3799,(R (R Z5487 u39 39) u103 103)⟩⟩,⟨⟨⟨Z247,(R Z5721 u96 96),Z247,Z247⟩,⟨Z1963,(R (R Z7643 u24 24) u88 88),Z1963,Z1963⟩,Z2869,(R (R Z4629 u39 39) u103 103)⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z6074 u108 108),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,Z2205,(R u124 Z3295 124),(R Z4858 u96 96)⟩,⟨⟨(R Z1197 u88 88),(R Z6725 u68 68),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u49 Z2505 49),Z3614,(R (R (R Z5332 u39 39) u84 84) u103 103)⟩,⟨⟨Z1753,(R Z7016 u108 108),Z1753,Z1753⟩,Z2666,Z3873,(R (R Z5543 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z5600 u39 39) u90 90) u96 96) u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1819,(R (R (R Z7308 u24 24) u75 75) u88 88),Z1819,Z1819⟩,(R u62 Z2751 62),(R (R Z4224 u39 39) u103 103)⟩,⟨⟨Z314,Z5770,Z314,Z314⟩,⟨Z2067,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),Z2067,Z2067⟩,Z2946,(R (R Z4776 u39 39) u103 103)⟩,⟨⟨(R Z932 u84 84),(R (R Z6470 u24 24) u88 88),(R Z932 u84 84),(R Z932 u84 84)⟩,(R u109 Z2313 109),Z3347,(R Z5199 u84 84)⟩,⟨⟨(R u93 Z1488 93),(R (R Z6817 u64 64) u68 68),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2531 49),Z3677,(R Z5399 u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5631 u39 39) u90 90) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1835,(R (R Z7503 u24 24) u88 88),Z1835,Z1835⟩,Z2789,(R (R (R Z4483 u39 39) u91 91) u103 103)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5819 u39 39) u103 103),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u109 Z2110 109),(R Z7748 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3030 124),Z4809⟩,⟨⟨Z1005,(R Z6544 u108 108),Z1005,Z1005⟩,(R u109 Z2360 109),Z3456,(R Z5248 u91 91)⟩,⟨⟨(R u29 Z1566 29),(R (R Z6849 u68 68) u108 108),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2588 49),Z3759,(R (R (R Z5456 u39 39) u96 96) u103 103)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z5682 u39 39) u91 91) u103 103),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1924,(R (R Z7572 u24 24) u88 88),Z1924,Z1924⟩,(R Z2837 u103 103),Z4600⟩,⟨⟨Z532,(R Z5998 u68 68),Z532,Z532⟩,⟨(R Z2183 u108 108),(R Z7796 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u109 (R u93 Z3151 93) 109),(R Z4834 u90 90)⟩,⟨⟨(R Z1143 u88 88),(R Z6630 u108 108),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R (R Z2457 u16 16) u46 46),Z3521,Z5281⟩,⟨⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6883 u64 64) u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2635,Z3821,(R (R Z5521 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u14 Z261 14),(R (R (R Z5727 u39 39) u96 96) u103 103),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1971,(R (R (R Z7651 u24 24) u64 64) u88 88),Z1971,Z1971⟩,Z2878,(R (R Z4648 u39 39) u103 103)⟩,⟨⟨Z830,(R (R (R Z6186 u24 24) u74 74) u88 88),Z830,Z830⟩,Z2232,(R (R Z3314 u96 96) u126 126),Z4864⟩,⟨⟨Z1278,(R (R Z6754 u68 68) u74 74),Z1278,Z1278⟩,(R u113 Z2509 113),Z3618,(R (R (R Z5352 u84 84) u91 91) u96 96)⟩,⟨⟨Z1760,(R (R Z7095 u24 24) u88 88),Z1760,Z1760⟩,(R u49 Z2682 49),Z3877,Z5558⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5565 u39 39) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1785,(R Z7153 u108 108),Z1785,Z1785⟩,(R u113 Z2714 113),Z3882⟩,⟨⟨Z289,(R Z5737 u96 96),Z289,Z289⟩,⟨Z1976,(R (R (R Z7659 u24 24) u64 64) u88 88),Z1976,Z1976⟩,(R Z2889 u88 88),Z4672⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6356 u24 24) u88 88),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R (R Z2240 u75 75) u108 108),Z3321,(R (R Z4876 u39 39) u103 103)⟩,⟨⟨(R (R Z1330 u28 28) u30 30),(R (R Z6774 u68 68) u75 75),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,(R u113 Z2516 113),Z3639,(R (R Z5364 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5609 u39 39) u90 90) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1824,(R (R (R (R Z7336 u24 24) u75 75) u88 88) u108 108),Z1824,Z1824⟩,Z2764,(R (R (R Z4283 u39 39) u84 84) u103 103)⟩,⟨⟨Z340,(R (R Z5791 u39 39) u103 103),Z340,Z340⟩,⟨Z2072,(R (R Z7678 u24 24) u88 88),Z2072,Z2072⟩,(R u124 Z2975 124),(R Z4785 u84 84)⟩,⟨⟨Z953,(R (R Z6482 u24 24) u88 88),Z953,Z953⟩,(R u109 Z2318 109),Z3359,Z5213⟩,⟨⟨(R u93 Z1496 93),(R (R (R Z6823 u24 24) u68 68) u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2553 113),Z3725,(R (R Z5431 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5649 u90 90),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1847,(R (R Z7508 u24 24) u88 88),Z1847,Z1847⟩,(R Z2810 u39 39),(R (R (R Z4524 u39 39) u96 96) u103 103)⟩,⟨⟨(R u1 Z408 1),(R (R Z5828 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u109 Z2128 109),Z7760,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u124 (R u92 Z3082 92) 124),Z4816⟩,⟨⟨(R u93 Z1070 93),Z6570,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u45 Z2386 45),Z3488,(R Z5257 u91 91)⟩,⟨⟨(R u93 Z1594 93),(R Z6858 u68 68),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2603 113),Z3767,Z5474⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5708 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1943,(R Z7596 u64 64),Z1943,Z1943⟩,Z2843,Z4617⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R Z6008 u68 68),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z7818 u108 108),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,(R (R Z3235 u61 61) u64 64),(R Z4845 u91 91)⟩,⟨⟨Z1164,Z6656,Z1164,Z1164⟩,(R u80 Z2470 80),Z3566,(R (R Z5288 u39 39) u103 103)⟩,⟨⟨Z1734,(R (R Z6978 u24 24) u88 88),Z1734,Z1734⟩,(R Z2652 u60 60),Z3830,(R Z5527 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5583,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1800,(R (R (R Z7230 u24 24) u74 74) u88 88),Z1800,Z1800⟩,Z2734,(R Z4000 u90 90)⟩,⟨⟨(R Z297 u78 78),(R (R Z5753 u39 39) u103 103),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z2045,(R (R Z7663 u24 24) u88 88),Z2045,Z2045⟩,(R u49 Z2895 49),(R Z4768 u84 84)⟩,⟨⟨Z894,(R (R Z6456 u24 24) u88 88),Z894,Z894⟩,Z2253,Z3328,(R (R Z4882 u39 39) u103 103)⟩,⟨⟨(R Z1382 u28 28),(R (R Z6799 u68 68) u108 108),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u49 Z2524 49),Z3647,(R Z5381 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5620 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1828,(R (R Z7369 u64 64) u75 75),Z1828,Z1828⟩,Z2776,Z4334⟩,⟨⟨(R Z350 u103 103),Z5801,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z2076,(R (R (R Z7687 u24 24) u64 64) u88 88),Z2076,Z2076⟩,Z3011,(R Z4790 u84 84)⟩,⟨⟨Z960,(R (R (R Z6490 u24 24) u64 64) u88 88),Z960,Z960⟩,(R u109 Z2323 109),Z3393,Z5226⟩,⟨⟨Z1553,(R Z6839 u68 68),Z1553,Z1553⟩,(R u113 Z2557 113),Z3732,(R Z5439 u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5658 u91 91) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1868 u68 68) u108 108),Z7526,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,Z2820,(R (R Z4560 u39 39) u103 103)⟩,⟨⟨(R u14 Z478 14),Z5843,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z2151,(R Z7769 u108 108),Z2151,Z2151⟩,(R u124 Z3089 124),Z4822⟩,⟨⟨Z1095,Z6580,Z1095,Z1095⟩,(R u109 Z2409 109),Z3496,(R Z5263 u96 96)⟩,⟨⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R Z6868 u64 64) u68 68) u108 108),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R u113 Z2613 113),Z3774,(R (R Z5482 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5716 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1951,(R (R Z7617 u64 64) u108 108),Z1951,Z1951⟩,(R (R Z2865 u24 24) u64 64),(R (R Z4625 u39 39) u103 103)⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z6054 u24 24) u88 88),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z2197,(R Z7841 u64 64),Z2197,Z2197⟩,Z3260,(R (R (R Z4851 u39 39) u96 96) u103 103)⟩,⟨⟨Z1190,(R Z6721 u68 68),Z1190,Z1190⟩,(R u80 Z2481 80),Z3591,Z5302⟩,⟨⟨Z1750,Z6995,Z1750,Z1750⟩,Z2660,Z3861,(R Z5535 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5597 u90 90) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1815,(R (R Z7272 u74 74) u108 108),Z1815,Z1815⟩,(R u62 Z2748 62),Z4027⟩,⟨⟨Z302,(R (R Z5763 u39 39) u103 103),Z302,Z302⟩,⟨Z2049,(R (R (R Z7667 u24 24) u88 88) u108 108),Z2049,Z2049⟩,(R u113 Z2934 113),(R Z4773 u96 96)⟩,⟨⟨Z928,(R (R Z6464 u24 24) u88 88),Z928,Z928⟩,(R (R Z2268 u12 12) u60 60),Z3339,(R (R Z5195 u84 84) u90 90)⟩,⟨⟨(R u93 Z1484 93),(R Z6810 u68 68),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2528 49),Z3668,(R (R (R Z5392 u39 39) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5626 u39 39) u90 90) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1832,Z7496,Z1832,Z1832⟩,(R Z2784 u126 126),(R (R (R Z4439 u39 39) u90 90) u103 103)⟩,⟨⟨Z357,Z5813,Z357,Z357⟩,⟨(R Z2081 u103 103),Z7742,(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R Z3023 u60 60),(R Z4802 u96 96)⟩,⟨⟨Z992,Z6538,Z992,Z992⟩,(R u109 Z2328 109),Z3451,Z5234⟩,⟨⟨(R u29 Z1557 29),(R Z6843 u68 68),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2578 49),Z3741,(R (R (R Z5446 u39 39) u91 91) u103 103)⟩⟩,⟨⟨⟨Z148,(R Z5676 u91 91),Z148,Z148⟩,⟨(R u109 Z1905 109),(R Z7556 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2834 u103 103),Z4596⟩,⟨⟨Z529,(R (R (R Z5984 u24 24) u68 68) u88 88),Z529,Z529⟩,⟨(R Z2161 u46 46),(R (R Z7781 u64 64) u108 108),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u124 (R Z3099 u108 108) 124),(R Z4829 u90 90)⟩,⟨⟨(R (R Z1119 u24 24) u30 30),(R Z6604 u108 108),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,(R u109 Z2421 109),Z3505,Z5273⟩,⟨⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6877 u64 64) u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2617 113),Z3800,Z5489⟩⟩,⟨⟨⟨(R u14 Z249 14),(R Z5724 u96 96),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1966,(R (R Z7644 u24 24) u88 88),Z1966,Z1966⟩,Z2872,(R (R Z4631 u39 39) u103 103)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z6076 u108 108),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,Z2209,(R u124 Z3296 124),Z4859⟩,⟨⟨(R Z1198 u88 88),(R (R Z6730 u64 64) u68 68),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u113 Z2506 113),Z3615,(R (R (R Z5340 u84 84) u90 90) u91 91)⟩,⟨⟨Z1755,(R Z7017 u108 108),Z1755,Z1755⟩,(R u124 Z2668 124),Z3874,Z5547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5601 u90 90) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1820,(R (R (R Z7320 u24 24) u75 75) u88 88),Z1820,Z1820⟩,(R u62 Z2752 62),Z4236⟩,⟨⟨Z317,Z5773,Z317,Z317⟩,⟨Z2068,(R (R Z7673 u24 24) u88 88),Z2068,Z2068⟩,(R u62 Z2953 62),Z4777⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R (R Z6472 u24 24) u88 88),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,(R u109 Z2314 109),Z3351,(R (R (R Z5200 u39 39) u84 84) u103 103)⟩,⟨⟨(R u93 Z1490 93),(R (R (R Z6819 u24 24) u68 68) u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2549 113),Z3689,(R Z5414 u84 84)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5632 u90 90),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1836,(R (R Z7504 u24 24) u88 88),Z1836,Z1836⟩,Z2792,(R Z4493 u91 91)⟩,⟨⟨(R u80 Z381 80),(R (R Z5822 u39 39) u103 103),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u109 Z2115 109),(R Z7749 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3031 124),Z4812⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z6548,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,(R (R Z2381 u78 78) u126 126),Z3458,(R (R (R Z5250 u39 39) u91 91) u103 103)⟩,⟨⟨(R u29 Z1567 29),(R Z6850 u68 68),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2589 49),Z3762,(R Z5457 u96 96)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5683 u39 39) u91 91) u103 103),Z164,Z164⟩,⟨Z1928,(R (R Z7573 u24 24) u88 88),Z1928,Z1928⟩,(R Z2838 u103 103),Z4602⟩,⟨⟨(R Z536 u12 12),(R Z6000 u68 68),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z7797 u108 108),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R Z4837 u90 90)⟩,⟨⟨(R Z1144 u88 88),(R Z6632 u108 108),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3524,Z5284⟩,⟨⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6889 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2647,Z3823,(R Z5522 u91 91)⟩⟩,⟨⟨⟨(R u14 Z262 14),(R (R (R Z5728 u39 39) u96 96) u103 103),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1972,(R (R Z7652 u24 24) u88 88),Z1972,Z1972⟩,Z2880,Z4649⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z6188 u24 24) u74 74) u88 88),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z2236 u108 108),Z3317,Z4867⟩,⟨⟨(R u93 Z1299 93),(R (R (R Z6757 u68 68) u74 74) u108 108),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u113 Z2511 113),Z3619,(R (R Z5354 u84 84) u91 91)⟩,⟨⟨Z1761,(R (R Z7110 u24 24) u88 88),Z1761,Z1761⟩,(R u49 Z2687 49),Z3878,(R (R Z5559 u39 39) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16991 ok16991)
