import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s38310 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342691) (lf 130849266335792) (lf 57349)) (node (lf 1384489) (lf 9372080988917983051816) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 138552827412566) (lf 14564270279) (lf 14564270279)) (node (lf 132507057873069) (lf 639585919246123016) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1138699) (lf 9371702679952213475356) (lf 9076897092324469669996) (lf 1138699)) (node (lf 61026184060971) (lf 138550008840236) (lf 61026184060971) (lf 61026184060971)) (node (lf 16443416725) (lf 1130485979371716622) (lf 16443416725) (lf 16443416725)) (node (lf 16577896691) (lf 76971183046668) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 92369580261406) (lf 1220629) (lf 1220629)) (node (lf 7986405415) (lf 7896107282434980642868) (lf 7986405415) (lf 7986405415)) (node (lf 16980386013) (lf 1130494776941264932) (lf 16980386013) (lf 16980386013)) (node (lf 115457101795695841518534718) (lf 8707538824106122330132) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12684861589) (lf 9298122870339612098590) (lf 12684861589) (lf 12684861589)) (node (lf 12684992669) (lf 7896161332227578953792) (lf 12684992669) (lf 12684992669)) (node (lf 7986815079) (lf 1130531063107223622) (lf 7986815079) (lf 7986815079)) (node (lf 3178789) (lf 8560036937906308562980) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3195253) (lf 1044943972181082182) (lf 1409392645)) (node (lf 57727112224777) (lf 7822230229749414133804) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 85221278351368) (lf 1679437) (lf 1679437)) (node (lf 8855504637150434525356) (lf 6125057697579801018376) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9887797121271134789642) (lf 8855220867485170778140) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 855780147877691534) (lf 9297978763947629002798) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804653068487) (lf 1130534357884059662) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664461493) (lf 1153002877996924942) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 810733704834072708) (lf 9297933719155262193694) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653868811560468630) (lf 117659824472116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321375) (lf 1098968479434702884) (lf 15101321375) (lf 15101321375)) (node (lf 141304358904001) (lf 1062930883168305172) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1581215) (lf 9297933724652820332584) (lf 1581215) (lf 1581215)) (node (lf 17114341567) (lf 116561655005256) (lf 17114341567) (lf 17114341567)) (node (lf 16577781959) (lf 138004547862608) (lf 16577781959) (lf 16577781959)) (node (lf 3211569) (lf 8707755005684329529380) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1543577607) (lf 3473789) (lf 1153055658313941062) (lf 1543577607)) (node (lf 3154485291) (lf 7896071249239915102252) (lf 3154485291) (lf 3154485291)) (node (lf 1513262256791060552) (lf 1107970729612066824) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1144046262788374758) (lf 140746615554056) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 112711552835717) (lf 7527136358968959959068) (lf 112711552835717) (lf 112711552835717)) (node (lf 11216124835161333678120) (lf 123156980039726) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 5973385289) (lf 972862741596012564) (lf 5973385289) (lf 5973385289)) (node (lf 140204310421719) (lf 9002749776382260445198) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100615985488007) (lf 98966650126366) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548459) (lf 112162400469046) (lf 1548459) (lf 1548459)) (node (lf 1153045214564942040) (lf 1062940781927301158) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293443) (lf 747680004737122326) (lf 3293443) (lf 3293443))) (node (node (lf 125905692598437) (lf 7527091329569755938856) (lf 125905692598437) (lf 125905692598437)) (node (lf 15369674957) (lf 138552156323916) (lf 15369674957) (lf 15369674957)) (node (lf 128108608430249) (lf 1130537661385048152) (lf 128108608430249) (lf 128108608430249)) (node (lf 3547567) (lf 9076843009546522525732) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 7526983236581629083676) (lf 8707908156658962727000) (lf 11208417415)) (node (lf 90673421238059478307651596) (lf 9371864818334892130348) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1531272257522515988) (lf 1130512367516958732) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 62129454063665) (lf 1153052355618258952) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 96217938911367) (lf 138548935098396) (lf 96217938911367) (lf 96217938911367)) (node (lf 7852171285) (lf 7084369478396991160372) (lf 7852171285) (lf 7852171285)) (node (lf 1810643) (lf 891797948437413910) (lf 1810643) (lf 1810643)) (node (lf 2089211) (lf 9076689875064563744782) (lf 2089211) (lf 2089211))) (node (node (lf 172041) (lf 112160789856286) (lf 172041) (lf 172041)) (node (lf 4362575917) (lf 9298239977124063477814) (lf 4362575917) (lf 4362575917)) (node (lf 7047258149) (lf 138004279394352) (lf 7047258149) (lf 7047258149)) (node (lf 3244301) (lf 1107967979624726550) (lf 3244301) (lf 3244301))) (node (node (lf 10847144912193109417990) (lf 116559507521576) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 126458200129735) (lf 138554572243056) (lf 126458200129735) (lf 126458200129735)) (node (lf 16040943819) (lf 1130537662727225452) (lf 16040943819) (lf 16040943819)) (node (lf 3277145) (lf 8560262118987189125158) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1161938600137375748) (lf 3309929) (lf 1071975465952673840) (lf 1161938600137375748)) (node (lf 57727112241189) (lf 95669054717996) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125705) (lf 139654083887216) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104396091621) (lf 7305577260705321746440) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624254603) (lf 7379472334386467536924) (lf 13624254603) (lf 13624254603)) (node (lf 61026184060943) (lf 7822230230848925761582) (lf 61026184060943) (lf 61026184060943)) (node (lf 48934106488855) (lf 1130494775464869902) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880243) (lf 8707754992490189996044) (lf 16577880243) (lf 16577880243))) (node (node (lf 3557007381) (lf 9297915704756752678942) (lf 3557007381) (lf 3557007381)) (node (lf 100617327796375) (lf 8855355988668131672116) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353229) (lf 1130512369127571492) (lf 16980353229) (lf 16980353229)) (node (lf 141304358887615) (lf 7305649324896429572116) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8117414155484147122316) (lf 9372026940224896368670) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 9298122889031309770816) (lf 1564735) (lf 1564735)) (node (lf 7449927751) (lf 1130534361642156102) (lf 7449927751) (lf 7449927751)) (node (lf 3309861) (lf 1153012775078117412) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9463472261) (lf 3162487) (lf 1107994367903793222) (lf 9463472261)) (node (lf 7046766601) (lf 98967589650476) (lf 7046766601) (lf 7046766601)) (node (lf 15906480331) (lf 85221278613512) (lf 15906480331) (lf 15906480331)) (node (lf 69826572574767) (lf 8560027915313891016712) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13758472331) (lf 7084360458003596869660) (lf 13758472331) (lf 13758472331)) (node (lf 1071961176664227982) (lf 8265006131814288850990) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8191327264458147414166) (lf 140754333843470) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513980596) (lf 675618014800035854) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7822230220957683957892) (lf 7895990176750040891422) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 532535) (lf 9372026952319524274228) (lf 532535) (lf 532535)) (node (lf 1144037465621446814) (lf 140748495478820) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141303419248833) (lf 8781623037976501747732) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1843357) (lf 7379481348182792060968) (lf 1843357) (lf 1843357)) (node (lf 12819226783) (lf 138551887888456) (lf 12819226783) (lf 12819226783)) (node (lf 1908841) (lf 138005084799056) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 972867685371740196) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 1071975465952673872) (lf 2617368583)) (node (lf 11745452171) (lf 7527172396562072010796) (lf 11745452171) (lf 11745452171)) (node (lf 12396716473473078755400) (lf 1130481581190922252) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1144046262788341934) (lf 1153030365385375752) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 25840603750411) (lf 105563585773596) (lf 25840603750411) (lf 25840603750411)) (node (lf 11289920813158069854226) (lf 139649654702126) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 119311441764553) (lf 1062934734143586324) (lf 119311441764553) (lf 119311441764553)) (node (lf 140204310323383) (lf 747675608838094862) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 819742003734659206) (lf 7822239229252087496734) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564843) (lf 1490998) (lf 1564843) (lf 1564843)) (node (lf 942187) (lf 1130537658029604902) (lf 942187) (lf 942187)) (node (lf 3449251) (lf 891795194289455126) (lf 3449251) (lf 3449251))) (node (node (lf 125906229502117) (lf 9297978760649094119464) (lf 125906229502117) (lf 125906229502117)) (node (lf 125358017413252) (lf 1736788) (lf 125358017413252) (lf 125358017413252)) (node (lf 132506789159081) (lf 1062977065811017832) (lf 132506789159081) (lf 132506789159081)) (node (lf 3260743) (lf 91264834207782) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122313) (lf 8855148809891132719132) (lf 8781713147352444665944) (lf 1122313)) (node (lf 130303739125901) (lf 1409068) (lf 130303739125901) (lf 130303739125901)) (node (lf 134704738771155) (lf 1130522263121756172) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507192107241) (lf 1152999579327774732) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1171593) (lf 117658213859356) (lf 1171593) (lf 1171593)) (node (lf 134702322573461) (lf 7896026217641687826484) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827027) (lf 1130522263792844822) (lf 1827027) (lf 1827027)) (node (lf 1711436586065756220) (lf 1071934784022380558) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1261056275651919880) (lf 123155906297886) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4094074909) (lf 109964048269376) (lf 4094074909) (lf 4094074909)) (node (lf 15906709733) (lf 138004682096688) (lf 15906709733) (lf 15906709733)) (node (lf 3424537) (lf 9076843001849941131286) (lf 3424537) (lf 3424537))) (node (node (lf 100616656707719) (lf 1376296) (lf 100616656707719) (lf 100616656707719)) (node (lf 126458200121478) (lf 139654889193596) (lf 126458200121478) (lf 126458200121478)) (node (lf 1941613) (lf 1130538762238869612) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 1153049059096592422) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3162479) (lf 1071984262045827120) (lf 1138823)) (node (lf 2751782921) (lf 8855220876281263800364) (lf 2751782921) (lf 2751782921)) (node (lf 15638012041) (lf 1130481580922486792) (lf 15638012041) (lf 15638012041)) (node (lf 139104396091565) (lf 8781316786604770230280) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1155085) (lf 94568469331996) (lf 1155085) (lf 1155085)) (node (lf 61026049777679) (lf 9297969756748374245422) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311441748167) (lf 1130512367651176462) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329415221) (lf 140746884251660) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 46732801187861) (lf 6715389548831227346974) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 117659824472116) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338135) (lf 137999715794980) (lf 6510338135) (lf 6510338135)) (node (lf 9445881521099734106302) (lf 81369229557780) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10551960982613777399830) (lf 6420241649148895789096) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 138551351017536) (lf 8523358271) (lf 8523358271)) (node (lf 6912794663) (lf 1130538759688732742) (lf 6912794663) (lf 6912794663)) (node (lf 3260711) (lf 1044925280483147812) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000375941) (lf 3342711) (lf 8781623065464292442182) (lf 10000375941)) (node (lf 128104447385737) (lf 7822239236948668891180) (lf 128104447385737) (lf 128104447385737)) (node (lf 14832738445) (lf 1044920334828765192) (lf 14832738445) (lf 14832738445)) (node (lf 13503521126143666995246) (lf 7969741112153366380552) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10537246853) (lf 7084369465202851627036) (lf 10537246853) (lf 10537246853)) (node (lf 62125695688749) (lf 109962840309806) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798001593970114710) (lf 747682760227078164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 6125057700878335901710) (lf 2023543) (lf 2023543))) (node (node (lf 2080563207) (lf 9371729702649489375262) (lf 2080563207) (lf 2080563207)) (node (lf 434217) (lf 7527136373262611120182) (lf 434217) (lf 434217)) (node (lf 1585320401457315920) (lf 891803996086911014) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9482770506746634698944) (lf 1153051256911921172) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 29140078370853) (lf 8855220874082240544808) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702576) (lf 139651667968076) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 13282160193960349040712) (lf 17181925456) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522875) (lf 1098968476817162276) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4765048839) (lf 3539327) (lf 1062977062656868432) (lf 4765048839)) (node (lf 1417261) (lf 8855337969871575646252) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 1130485979237498892) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946257) (lf 140746615816200) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1215997190170861578) (lf 8855355975473992138780) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 12282388627) (lf 117659421818926) (lf 12282388627) (lf 12282388627)) (node (lf 123159866687700) (lf 1130537656821645332) (lf 123159866687700) (lf 123159866687700)) (node (lf 1144050111280365750) (lf 78070694674446) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 963870386419851398) (lf 7822284265248361283614) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1466523) (lf 116560447045686) (lf 1466523) (lf 1466523)) (node (lf 1990885) (lf 140754334040102) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 140747555078166) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682362613892) (lf 105564391079976) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1468229559387750471) (lf 1753174) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1049465172316979368) (lf 1099005862830047336) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3178833) (lf 891803991053746214) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9740205152082650513412) (lf 6346436651858344083484) (lf 1153055659521900632) (lf 9740205152082650513412)) (node (lf 846771849111306380) (lf 9298113870836938735660) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134704470319253) (lf 1130533258238197772) (lf 134704470319253) (lf 134704470319253)) (node (lf 1153054011731837160) (lf 6125057699778824273932) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1543675923) (lf 9372026939125384740892) (lf 1543675923) (lf 1543675923)) (node (lf 846776247694688404) (lf 9371765743541136310324) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728715) (lf 1071941933532561430) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345131228) (lf 9076770939857856561166) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1302683) (lf 139648580960286) (lf 1302683) (lf 1302683)) (node (lf 8389107741) (lf 9371864829330008408128) (lf 8389107741) (lf 8389107741)) (node (lf 16443613413) (lf 138005219033136) (lf 16443613413) (lf 16443613413)) (node (lf 3473693) (lf 1153051257046138902) (lf 3473693) (lf 3473693))) (node (node (lf 127005875364007) (lf 9371900844932887904296) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 131955623329876) (lf 44535120453641) (lf 44535120453641)) (node (lf 68727060930605) (lf 140753461534830) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473761) (lf 972886377069330480) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1089541) (lf 3408241) (lf 140753326932016) (lf 1089541)) (node (lf 26940786647049) (lf 6715425585324827770924) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772262603) (lf 738675560167014408) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 675614716265152520) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 42334217805837) (lf 6715398554930970476572) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384971407) (lf 100067235512366) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441649815) (lf 1044920335231418382) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664576213) (lf 1153049057351761932) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 99516339626117) (lf 94568603549726) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107989974220161190) (lf 139650057355316) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6376054815) (lf 1062939682415673380) (lf 6376054815) (lf 6376054815)) (node (lf 141304359002353) (lf 7969885233938512265236) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 14966579351) (lf 94569274638376) (lf 14966579351) (lf 14966579351)) (node (lf 8523341871) (lf 123158724870216) (lf 8523341871) (lf 8523341871)) (node (lf 15638257831) (lf 138003205521488) (lf 15638257831) (lf 15638257831)) (node (lf 3391789) (lf 140748494602276) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1220741) (lf 3375485) (lf 1153049061244076102) (lf 1220741)) (node (lf 1044928033423917192) (lf 9297978762848117375020) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62127843418185) (lf 1071941932593037320) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192058031) (lf 74772159791112) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13758603405) (lf 7896026204447548293148) (lf 13758603405) (lf 13758603405)) (node (lf 62125695672361) (lf 112161863598126) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510288983) (lf 891797948303196180) (lf 6510288983) (lf 6510288983)) (node (lf 69826975162455) (lf 7969732108252646506510) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 47832447049751) (lf 98966650126366) (lf 47832447049751) (lf 47832447049751)) (node (lf 516139) (lf 105565330604086) (lf 516139) (lf 516139)) (node (lf 15101321433) (lf 972868789379727398) (lf 15101321433) (lf 15101321433)) (node (lf 3187075) (lf 738672807629848598) (lf 3187075) (lf 3187075))) (node (node (lf 10773348923201055662084) (lf 8855247895680004816936) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 15369609417) (lf 9371909871923351961676) (lf 15369609417) (lf 15369609417)) (node (lf 13282160193960348811304) (lf 1130533263338471512) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3440961) (lf 8707836070477622345764) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355786375) (lf 6641539521041959993372) (lf 1108015258624950352) (lf 13355786375)) (node (lf 59926672416781) (lf 7822338316140471222316) (lf 59926672416781) (lf 59926672416781)) (node (lf 1089988771796639890) (lf 1130494775330652172) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 62129856716849) (lf 1153040260990173192) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671480967) (lf 117658213859356) (lf 10671480967) (lf 10671480967)) (node (lf 1482805) (lf 9372026949020989390894) (lf 1482805) (lf 1482805)) (node (lf 778323) (lf 747682760361295894) (lf 778323) (lf 778323)) (node (lf 9372058511608756486326) (lf 140747018207246) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 5972877333) (lf 9298023791147809767454) (lf 5972877333) (lf 5972877333)) (node (lf 2056347) (lf 117659958689846) (lf 2056347) (lf 2056347)) (node (lf 133056612319460) (lf 16844980272) (lf 133056612319460) (lf 133056612319460)) (node (lf 3293449) (lf 1153030366324899862) (lf 3293449) (lf 3293449))) (node (node (lf 10846928735012546469894) (lf 109962437656616) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1468229559387742214) (lf 1835104) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7449976939) (lf 140754334580840) (lf 7449976939) (lf 7449976939)) (node (lf 3391829) (lf 972868784883367974) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11342520453) (lf 92369446043676) (lf 1153051262549065832) (lf 11342520453)) (node (lf 8707709974640019669132) (lf 123156845821996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564368533) (lf 1107970729880502284) (lf 14564368533) (lf 14564368533)) (node (lf 140753663525096) (lf 7969732107153134878732) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 14161191059) (lf 6346436652957855711262) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 8855301945472603127860) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1663131) (lf 1130538756467507222) (lf 1663131) (lf 1663131)) (node (lf 9335178535360133824700) (lf 1153052356020912142) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1279038238836817932) (lf 9298113863140357341214) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16980123837) (lf 131954281152576) (lf 16980123837) (lf 16980123837)) (node (lf 16443547813) (lf 138001997496390) (lf 16443547813) (lf 16443547813)) (node (lf 3408159) (lf 747687701318516772) (lf 3408159) (lf 3408159))) (node (node (lf 1035927981531660455) (lf 131952670539816) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 57730333810761) (lf 123159664394326) (lf 57730333810761) (lf 57730333810761)) (node (lf 68726792233005) (lf 140754334679156) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162467) (lf 140750776483888) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 90117) (lf 3178857) (lf 17180524592) (lf 90117)) (node (lf 26940786663461) (lf 6641611587432091074604) (lf 26940786663461) (lf 26940786663461)) (node (lf 15638012103) (lf 139652339056726) (lf 15638012103) (lf 15638012103)) (node (lf 139104127639757) (lf 5534689829625983565832) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1006739467) (lf 6420241642551826022428) (lf 1006739467) (lf 1006739467)) (node (lf 26941189316623) (lf 139649520484396) (lf 26941189316623) (lf 26941189316623)) (node (lf 9003002018649834406036) (lf 738675560569667598) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662547) (lf 972854491231944716) (lf 16443662547) (lf 16443662547))) (node (node (lf 1946329107) (lf 7822176178857304195102) (lf 1946329107) (lf 1946329107)) (node (lf 7986405399) (lf 109963242962996) (lf 7986405399) (lf 7986405399)) (node (lf 14832804045) (lf 90170355744804) (lf 14832804045) (lf 14832804045)) (node (lf 141304358953199) (lf 1153003977911222292) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14832345237) (lf 9371909846634584522782) (lf 14832345237) (lf 14832345237)) (node (lf 16980091053) (lf 116561118134336) (lf 16980091053) (lf 16980091053)) (node (lf 7047274567) (lf 1062958374113345606) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 8707610890496253411364) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3228021) (lf 1062958370958999622) (lf 2483134469)) (node (lf 3288670217) (lf 7896017206044386557996) (lf 3288670217) (lf 3288670217)) (node (lf 44535388921869) (lf 137997836484616) (lf 44535388921869) (lf 44535388921869)) (node (lf 9298240007368015970476) (lf 738665108900970504) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9887797121271134789636) (lf 95667980976156) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1071961176664260774) (lf 9371765740242601426990) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 122609976533143) (lf 1107970730014720014) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664330421) (lf 6051207674188580175886) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954848892909928580) (lf 9371720695450234617886) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362526773) (lf 9371909858729212428340) (lf 4362526773) (lf 4362526773)) (node (lf 17114587351) (lf 1130537657895387172) (lf 17114587351) (lf 17114587351)) (node (lf 141304224686305) (lf 1071938082557263892) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1843359) (lf 9371720700947792756776) (lf 1843359) (lf 1843359)) (node (lf 12819292335) (lf 8855401035659521736776) (lf 12819292335) (lf 12819292335)) (node (lf 16577781927) (lf 130852286480464) (lf 16577781927) (lf 16577781927)) (node (lf 3244337) (lf 9002902910864219226148) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 1153056757825585222) (lf 2617319431)) (node (lf 11745468587) (lf 8265006130714777223212) (lf 11745468587) (lf 11745468587)) (node (lf 1513271052884082760) (lf 1130538755527983112) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 9372026984762366017710) (lf 891787498379329544) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 112711552966797) (lf 105563585773596) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124835161333661736) (lf 131953073193006) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6510288969) (lf 1130522263658627092) (lf 6510288969) (lf 6510288969)) (node (lf 140204310421687) (lf 9076536752677232869390) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118208171532423) (lf 9297969747952281223198) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548443) (lf 116560447045686) (lf 1548443) (lf 1548443)) (node (lf 843877) (lf 1130533259983028262) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 7305658333195195957270) (lf 3326211) (lf 3326211))) (node (node (lf 99517145063557) (lf 100066832859176) (lf 99517145063557) (lf 99517145063557)) (node (lf 14295867525) (lf 139651667968076) (lf 14295867525) (lf 14295867525)) (node (lf 132506789388489) (lf 1130538760896692312) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162439) (lf 1153049058962374692) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355901063) (lf 86871887822876) (lf 8781695132953935151192) (lf 13355901063)) (node (lf 90673421238059478307602444) (lf 116559775957036) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12544308436063486623764) (lf 85221547048972) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13577312605488510992464) (lf 1153055654153191432) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 783713206178758790) (lf 139648446742556) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987297813) (lf 7379517383576880857140) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810635) (lf 1130512368188047382) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 1153030365788028942) (lf 2056435) (lf 2056435))) (node (node (lf 5972860937) (lf 9298077834343338311710) (lf 5972860937) (lf 5972860937)) (node (lf 4362575901) (lf 138550679928886) (lf 4362575901) (lf 4362575901)) (node (lf 7852630117) (lf 129752774836272) (lf 7852630117) (lf 7852630117)) (node (lf 3293453) (lf 140747555340310) (lf 3293453) (lf 3293453))) (node (node (lf 100617059377319) (lf 117659019165736) (lf 100617059377319) (lf 100617059377319)) (node (lf 117661167575174) (lf 139654083887216) (lf 117661167575174) (lf 117661167575174)) (node (lf 16040943787) (lf 1108015258624950299) (lf 16040943787) (lf 16040943787)) (node (lf 3359067) (lf 8781623047872106397734) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 1108004263508508720) (lf 1106053)) (node (lf 3288670247) (lf 7822203208151649861676) (lf 3288670247) (lf 3288670247)) (node (lf 128106595147913) (lf 139654889193596) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057823949) (lf 666607517010395144) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11476787339) (lf 7527046286976412385308) (lf 11476787339) (lf 11476787339)) (node (lf 25841409253391) (lf 7896017207143898185774) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426915254295) (lf 85221681004558) (lf 65426915254295) (lf 65426915254295)) (node (lf 16309182643) (lf 1153030365653811212) (lf 16309182643) (lf 16309182643))) (node (node (lf 5704491029) (lf 9371702681051725103134) (lf 5704491029) (lf 5704491029)) (node (lf 135801968418983) (lf 112162266251316) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832738461) (lf 90165322481691) (lf 14832738461) (lf 14832738461)) (node (lf 140204310388959) (lf 738671708118220820) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1302559) (lf 138549069316126) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 9371909865326282195008) (lf 4362592311) (lf 4362592311)) (node (lf 7449927719) (lf 1098987171132375110) (lf 7449927719) (lf 7449927719)) (node (lf 3162407) (lf 891802890870849572) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3211639) (lf 140750776565830) (lf 10000343173)) (node (lf 92919941079177) (lf 9297969755648862617644) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980237) (lf 137997836746760) (lf 13758980237) (lf 13758980237)) (node (lf 69826438324271) (lf 1153011673687425032) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 95118293049483) (lf 7527082315773431414812) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959233624260750) (lf 8855301942174068244526) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061571222) (lf 1130485979774369812) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513849524) (lf 7969669057857863204878) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 954862087519248516) (lf 8855220868584682405918) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 450601) (lf 138550545711156) (lf 450601) (lf 450601)) (node (lf 1843297) (lf 140754334023716) (lf 1843297) (lf 1843297)) (node (lf 1157564759124345056) (lf 1153040261795479572) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1843393) (lf 95668786282536) (lf 1843393) (lf 1843393)) (node (lf 17114325167) (lf 139651399532616) (lf 17114325167) (lf 17114325167)) (node (lf 62129454227529) (lf 135250333057104) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359035) (lf 1044925280483409956) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764852231) (lf 3408255) (lf 1098997064119550032) (lf 4764852231)) (node (lf 15772016811) (lf 109962706092076) (lf 15772016811) (lf 15772016811)) (node (lf 5839167571) (lf 698139315498287116) (lf 5839167571) (lf 5839167571)) (node (lf 1144045712696983726) (lf 972852292208951304) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9961448981879698046982) (lf 9298023790048298139676) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12282405043) (lf 116559910174766) (lf 12282405043) (lf 12282405043)) (node (lf 123709622509769) (lf 1130533258775068692) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310192311) (lf 7969741115451901263886) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963857191810515078) (lf 8855256897381701435422) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564827) (lf 138550679928886) (lf 1564827) (lf 1564827)) (node (lf 1594336947366314084) (lf 1107976778201088038) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3457285) (lf 82468741185558) (lf 3457285) (lf 3457285))) (node (node (lf 125906229436549) (lf 9371765736944066543656) (lf 125906229436549) (lf 125906229436549)) (node (lf 125358554284164) (lf 138552693194836) (lf 125358554284164) (lf 125358554284164)) (node (lf 1080992019110461640) (lf 1130533264412213352) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3293511) (lf 972868784883105830) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4899020807) (lf 86871887822876) (lf 9076861052532334362712) (lf 4899020807)) (node (lf 103915460010125) (lf 138550008840236) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311307530389) (lf 1044920335097200652) (lf 119311307530389) (lf 119311307530389)) (node (lf 141303419363565) (lf 666609716033650700) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1155209) (lf 9298122869240100470812) (lf 1155209) (lf 1155209)) (node (lf 103915996881045) (lf 8855256909476329340980) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827019) (lf 1044920335768289302) (lf 1827019) (lf 1827019)) (node (lf 1711436586065690684) (lf 140747018469390) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 237595) (lf 131951999451166) (lf 237595) (lf 237595)) (node (lf 8389107765) (lf 112163071557696) (lf 8389107765) (lf 8389107765)) (node (lf 16443580645) (lf 134150821412912) (lf 16443580645) (lf 16443580645)) (node (lf 3375389) (lf 1153049058022850582) (lf 3375389) (lf 3375389))) (node (node (lf 127005875314855) (lf 138549740404776) (lf 127005875314855) (lf 127005875314855)) (node (lf 1646665) (lf 8855401042256591503444) (lf 1646665) (lf 1646665)) (node (lf 68726792478797) (lf 140753327317100) (lf 68726792478797) (lf 68726792478797)) (node (lf 3375457) (lf 9076861025044543668262) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 140753058463792) (lf 1204359)) (node (lf 7046766631) (lf 95669054717996) (lf 7046766631) (lf 7046766631)) (node (lf 128107668906121) (lf 698139315229851656) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057627309) (lf 1153002877594271752) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 42333143932939) (lf 9297933718055750565916) (lf 42333143932939) (lf 42333143932939)) (node (lf 91276186993368266130636814) (lf 9371756733043346669614) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 122610110881991) (lf 85221681266702) (lf 122610110881991) (lf 122610110881991)) (node (lf 68727329300533) (lf 8560262104693537964044) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 99516339626131) (lf 7084324430306089467934) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505322647) (lf 131953475846196) (lf 135802505322647) (lf 135802505322647)) (node (lf 8523620447) (lf 1130522264732368932) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099733975230) (lf 972858889278455828) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10551960982613777399822) (lf 6641602578033813061672) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309023) (lf 139650862661696) (lf 4228309023) (lf 4228309023)) (node (lf 16040927463) (lf 140750777180230) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 1071946878650023972) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 1153040265150922822) (lf 11074117765)) (node (lf 92919873962120) (lf 7896026213243641315372) (lf 92919873962120) (lf 92919873962120)) (node (lf 15906480269) (lf 1130531058946473992) (lf 15906480269) (lf 15906480269)) (node (lf 140203907735787) (lf 8560036922513145774088) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11610988677) (lf 7379517370382741323804) (lf 11610988677) (lf 11610988677)) (node (lf 35737416622121) (lf 7896107279136445759534) (lf 35737416622121) (lf 35737416622121)) (node (lf 1777753) (lf 1130494775867523092) (lf 1777753) (lf 1777753)) (node (lf 69826975260759) (lf 738668407435853838) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3691241495) (lf 6715425577628246376478) (lf 3691241495) (lf 3691241495)) (node (lf 532521) (lf 105565330604086) (lf 532521) (lf 532521)) (node (lf 193520556818520) (lf 1130512369261789222) (lf 193520556818520) (lf 193520556818520)) (node (lf 1157564758318907584) (lf 6125057705276382412822) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 55528894341157) (lf 95668786282536) (lf 55528894341157) (lf 55528894341157)) (node (lf 17248559293) (lf 116561923440716) (lf 17248559293) (lf 17248559293)) (node (lf 13282160193960349040680) (lf 1044953871208480856) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3350935) (lf 1107975676206120996) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 6198817663272125448220) (lf 1071984262045827152) (lf 9597689991)) (node (lf 59926672416811) (lf 109962706092076) (lf 59926672416811) (lf 59926672416811)) (node (lf 16309215443) (lf 738675560435449868) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946225) (lf 8560262102494514708488) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1215997190170861574) (lf 112160655638556) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 16308953267) (lf 9298122879135705120814) (lf 16308953267) (lf 16308953267)) (node (lf 119311374647496) (lf 1130538756333289492) (lf 119311374647496) (lf 119311374647496)) (node (lf 1144050111280234678) (lf 972855590743572494) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 7896026205551422750854) (lf 7896071241543333707806) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056371) (lf 9298113876334496874550) (lf 2056371) (lf 2056371)) (node (lf 1925351) (lf 108862053597232) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 891795194960723990) (lf 3178761) (lf 3178761))) (node (node (lf 1026919682631049348) (lf 109962437656616) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1468220762355195910) (lf 138552827412566) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1080992019110232232) (lf 1130537662458789992) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3211601) (lf 7969885243834116915238) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11342520455) (lf 6420223628153316507676) (lf 1153056759033544792) (lf 11342520455)) (node (lf 1062952877763674276) (lf 9371900847131911159852) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 134705007239381) (lf 1071941932861472780) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507124990184) (lf 738667307924226060) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3422740499) (lf 138548935098396) (lf 3422740499) (lf 3422740499)) (node (lf 1098981675319574692) (lf 7527136372163099492404) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056403) (lf 1130534358420930582) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345131196) (lf 1153040261392826382) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269907) (lf 7896161313535881281566) (lf 1269907) (lf 1269907)) (node (lf 12953559221) (lf 116561118134336) (lf 12953559221) (lf 12953559221)) (node (lf 1941733) (lf 17181138992) (lf 1941733) (lf 1941733)) (node (lf 3490077) (lf 1153052356557783062) (lf 3490077) (lf 3490077))) (node (node (lf 127005338427527) (lf 8855401018067335692328) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333745223) (lf 138552693194836) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129722466349) (lf 140754334629998) (lf 62129722466349) (lf 62129722466349)) (node (lf 3490145) (lf 1044943972181000240) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 872488965) (lf 3457393) (lf 140753461166128) (lf 872488965)) (node (lf 57727649128485) (lf 7084360466799689891884) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758980235) (lf 1130493675550572552) (lf 13758980235) (lf 13758980235)) (node (lf 139104127393965) (lf 7969669054559328321544) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9887652997285959254020) (lf 7527055294175667142684) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 105015105872015) (lf 7896026214343152943150) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804250415255) (lf 1130531059349127182) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664576181) (lf 9076861010750892507148) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117108525670533) (lf 7895981169550786134046) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989974220161174) (lf 116560312827956) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8523603999) (lf 1130533259848810532) (lf 8523603999) (lf 8523603999)) (node (lf 141304359002337) (lf 1153030366190682132) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8191210140077751713934) (lf 7895981175048344272936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 131954818023496) (lf 8523341855) (lf 8523341855)) (node (lf 16577847527) (lf 127553751547984) (lf 16577847527) (lf 16577847527)) (node (lf 3457325) (lf 891802891542118436) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1351813) (lf 3391869) (lf 9076861042636729712710) (lf 1351813)) (node (lf 127554691580040) (lf 9371765739143089799212) (lf 127554691580040) (lf 127554691580040)) (node (lf 62128917192781) (lf 1130534357481406472) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735727) (lf 972852292208689160) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 13758734477) (lf 100066027552796) (lf 13758734477) (lf 13758734477)) (node (lf 62126769446957) (lf 9298077843139431333934) (lf 62126769446957) (lf 62126769446957)) (node (lf 5973401673) (lf 1130512368053829652) (lf 5973401673) (lf 5973401673)) (node (lf 69826975031351) (lf 8560027918612425900046) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615985488019) (lf 7822230222052832739358) (lf 100615985488019) (lf 100615985488019)) (node (lf 94905178124558540946620442) (lf 9298023804341949300790) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17248821471) (lf 1130522264866586662) (lf 17248821471) (lf 17248821471)) (node (lf 3195139) (lf 7969732112650693017622) (lf 3195139) (lf 3195139))) (node (node (lf 10773348927599102173188) (lf 98967321215016) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 13758963845) (lf 123158993305676) (lf 13758963845) (lf 13758963845)) (node (lf 13282160193960214593576) (lf 1071975468972752984) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3473729) (lf 1153040262869221412) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10134610055) (lf 6715326497336932417564) (lf 140753326932048) (lf 10134610055)) (node (lf 59926403915789) (lf 8265060173910305767468) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 85221546786828) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 1153049057083326472) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745222791) (lf 123155772080156) (lf 11745222791) (lf 11745222791)) (node (lf 64324987412517) (lf 138550143057966) (lf 64324987412517) (lf 64324987412517)) (node (lf 680011) (lf 1130494776001740822) (lf 680011) (lf 680011)) (node (lf 1024123) (lf 891790796914212878) (lf 1024123) (lf 1024123))) (node (node (lf 188425) (lf 109961766567966) (lf 188425) (lf 188425)) (node (lf 9224227824150015983770) (lf 9298122883533751631926) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876069) (lf 118757658394672) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 972859988790345750) (lf 3326217) (lf 3326217))) (node (node (lf 10847144912193109426215) (lf 9371846801737359360040) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 127008023060679) (lf 138553498501216) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040960235) (lf 1071986464089030764) (lf 16040960235) (lf 16040960235)) (node (lf 3424597) (lf 1044926379995037734) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13490004101) (lf 7895963154052764991516) (lf 1153052362060709992) (lf 13490004101)) (node (lf 1062952877763625100) (lf 9371954890327439704108) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134704738771093) (lf 1130538755796418572) (lf 134704738771093) (lf 134704738771093)) (node (lf 1990771) (lf 8560027917512914272268) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 6420223629252828135454) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675319459988) (lf 105565196386356) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9224371956932425629850) (lf 140747891458070) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089087) (lf 675621311187435540) (lf 2089087) (lf 2089087))) (node (node (lf 1279055281468424212) (lf 9371900839435329765406) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12685058221) (lf 1572928) (lf 12685058221) (lf 12685058221)) (node (lf 1876133) (lf 972886381565771846) (lf 1876133) (lf 1876133)) (node (lf 3440927) (lf 7305658340891777351716) (lf 3440927) (lf 3440927))) (node (node (lf 1035923583082487942) (lf 9298239969427482083368) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 48933703852041) (lf 131955757547606) (lf 48933703852041) (lf 48933703852041)) (node (lf 110016382146554406048989228) (lf 140754334695542) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3195235) (lf 118753162035248) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 155653) (lf 3211625) (lf 1044953867785797680) (lf 155653)) (node (lf 2751782949) (lf 6715398563727063498796) (lf 2751782949) (lf 2751782949)) (node (lf 13490512009) (lf 131956428636256) (lf 13490512009) (lf 13490512009)) (node (lf 139104127639725) (lf 6051198663690790535176) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9597722763) (lf 6641602571436743295004) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060967) (lf 9372080991117006307372) (lf 61026184060967) (lf 61026184060967)) (node (lf 1761367) (lf 1130493675953225742) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 140746883989516) (lf 16443662515) (lf 16443662515))) (node (node (lf 29139004465171) (lf 8855193846986918133790) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633159703) (lf 9371846808334429126708) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980353237) (lf 137999715532836) (lf 16980353237) (lf 16980353237)) (node (lf 141304358953183) (lf 6125057704176870785044) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12684861581) (lf 131951999451166) (lf 12684861581) (lf 12684861581)) (node (lf 16980091037) (lf 8855401031261475225664) (lf 16980091037) (lf 16980091037)) (node (lf 7047274535) (lf 1130533262130511942) (lf 7047274535) (lf 7047274535)) (node (lf 3227941) (lf 8781397866791225835556) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3277173) (lf 1071965570347958342) (lf 2483200005)) (node (lf 7046832169) (lf 8264952087519248678956) (lf 7046832169) (lf 7046832169)) (node (lf 59928820162573) (lf 891797947497889800) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007367613317292) (lf 738665111048454152) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10537246859) (lf 9297942725255005323292) (lf 10537246859) (lf 10537246859)) (node (lf 1071952929991475342) (lf 105564793733166) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804116066455) (lf 1130538755930636302) (lf 135804116066455) (lf 135804116066455)) (node (lf 134705544077493) (lf 675618012652552206) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 954862087519248530) (lf 95668115193886) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 450613) (lf 131953475846196) (lf 450613) (lf 450613)) (node (lf 14967038111) (lf 1107975678689460260) (lf 14967038111) (lf 14967038111)) (node (lf 141304224686273) (lf 1107966880113098772) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 15101075615) (lf 6641611585233067819048) (lf 15101075615) (lf 15101075615)) (node (lf 12819292319) (lf 117661166649416) (lf 12819292319) (lf 12819292319)) (node (lf 15503777959) (lf 138004682096720) (lf 15503777959) (lf 15503777959)) (node (lf 3195187) (lf 9076689887159191650340) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 1044953867785797712) (lf 4764803079)) (node (lf 11611234443) (lf 8855301941074556616748) (lf 11611234443) (lf 11611234443)) (node (lf 1513271053890756684) (lf 140747891343368) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 1080995317913796782) (lf 7969885227341442498568) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7527046286980775231620) (lf 7896071240443822080028) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466419) (lf 1425454) (lf 1466419) (lf 1466419)) (node (lf 12691792317210438565960) (lf 1044920335634071572) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 135805995245751) (lf 1153011674090078222) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118209782210711) (lf 9371756724247253647390) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056381) (lf 117659958689846) (lf 2056381) (lf 2056381)) (node (lf 876645) (lf 1071947981182058534) (lf 876645) (lf 876645)) (node (lf 3416479) (lf 747680006884605974) (lf 3416479) (lf 3416479))) (node (node (lf 125906229469349) (lf 7896026211044618059816) (lf 125906229469349) (lf 125906229469349)) (node (lf 125358554317000) (lf 117661971955796) (lf 125358554317000) (lf 125358554317000)) (node (lf 132506789388457) (lf 140751985139800) (lf 132506789388457) (lf 132506789388457)) (node (lf 3211591) (lf 9076861023945032040484) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13356032135) (lf 7822131141761518780444) (lf 9076843038133824847960) (lf 13356032135)) (node (lf 95119232770189) (lf 117659287601196) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531287650886656020) (lf 137998105182220) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 13577312605488510795824) (lf 1153056753664835592) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9597722761) (lf 116558702215196) (lf 9597722761) (lf 9597722761)) (node (lf 99517816152213) (lf 100067638165556) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056413) (lf 85222218137622) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 972855590743834638) (lf 2056427) (lf 2056427))) (node (node (lf 729109) (lf 9371864810638310735902) (lf 729109) (lf 729109)) (node (lf 8389140541) (lf 139650191573046) (lf 8389140541) (lf 8389140541)) (node (lf 7315693605) (lf 138004547862576) (lf 7315693605) (lf 7315693605)) (node (lf 3162383) (lf 8560262110191096102934) (lf 3162383) (lf 3162383))) (node (node (lf 96218610196615) (lf 123156577386536) (lf 96218610196615) (lf 96218610196615)) (node (lf 126457260597382) (lf 2064508) (lf 126457260597382) (lf 126457260597382)) (node (lf 15772246187) (lf 1108015261108060268) (lf 15772246187) (lf 15772246187)) (node (lf 3391835) (lf 1153040263003439142) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3195245) (lf 140751984590896) (lf 1138821)) (node (lf 26940786663433) (lf 7895990184446622285868) (lf 26940786663433) (lf 26940786663433)) (node (lf 15638143177) (lf 698134917183275016) (lf 15638143177) (lf 15638143177)) (node (lf 132507057823917) (lf 7969660047360073564168) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13624270987) (lf 94568469331996) (lf 13624270987) (lf 13624270987)) (node (lf 61026049810447) (lf 8855247898978539700270) (lf 61026049810447) (lf 61026049810447)) (node (lf 65426780905495) (lf 137998239137806) (lf 65426780905495) (lf 65426780905495)) (node (lf 9224480056519836713138) (lf 972854491232206860) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5704687637) (lf 6420241643651337650206) (lf 5704687637) (lf 5704687637)) (node (lf 135801968418967) (lf 9298077846437966217268) (lf 135801968418967) (lf 135801968418967)) (node (lf 16980353181) (lf 90170356006948) (lf 16980353181) (lf 16980353181)) (node (lf 140204310388927) (lf 8560027921910960783380) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10551816850382935736334) (lf 139648580960286) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592303) (lf 131954281152576) (lf 4362592303) (lf 4362592303)) (node (lf 7986798663) (lf 1130537660177088582) (lf 7986798663) (lf 7986798663)) (node (lf 3211559) (lf 90165322580004) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 8560262136579375169606) (lf 11074084997)) (node (lf 128104447402149) (lf 9371756731943835041836) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886871693) (lf 972862740790706184) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438291503) (lf 747672308155727880) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 112710479093899) (lf 98966515908636) (lf 112710479093899) (lf 112710479093899)) (node (lf 26941189365801) (lf 105564793733166) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076770979996205891734) (lf 738675560972320788) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1103514964915290292) (lf 9076473702282449567758) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1237015) (lf 95668115193886) (lf 1237015) (lf 1237015)) (node (lf 4362510377) (lf 139650057355316) (lf 4362510377) (lf 4362510377)) (node (lf 53332690018385) (lf 91269867372582) (lf 53332690018385) (lf 53332690018385)) (node (lf 1157564759124345024) (lf 1153049057888632852) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 123158188507292) (lf 7822203205952626606120) (lf 123158188507292) (lf 123158188507292)) (node (lf 17114325151) (lf 131955086458956) (lf 17114325151) (lf 17114325151)) (node (lf 57731139051561) (lf 138005219033168) (lf 57731139051561) (lf 57731139051561)) (node (lf 3391803) (lf 1062939679261327396) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617434119) (lf 3441023) (lf 1108004263508508752) (lf 2617434119)) (node (lf 15771984011) (lf 7822320301741961707564) (lf 15771984011) (lf 15771984011)) (node (lf 14430150867) (lf 1130484879725854732) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 1044909887320621064) (lf 1974385) (lf 1974385))) (node (node (lf 1215988393071165446) (lf 109961632350236) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12148170899) (lf 9371900848231422787630) (lf 12148170899) (lf 12148170899)) (node (lf 123709622493385) (lf 1071941933398343700) (lf 123709622493385) (lf 123709622493385)) (node (lf 135805189939383) (lf 8560036925811680657422) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 963870386419851410) (lf 100066161770526) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056383) (lf 139650191573046) (lf 2056383) (lf 2056383)) (node (lf 1892581) (lf 1130538757541249062) (lf 1892581) (lf 1892581)) (node (lf 3482023) (lf 972859988790083606) (lf 3482023) (lf 3482023))) (node (node (lf 1026919682631073957) (lf 7527136365566029725736) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125358554316932) (lf 139652204838996) (lf 125358554316932) (lf 125358554316932)) (node (lf 1080992019110461608) (lf 1071984265065775208) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3342663) (lf 1044926379994775590) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4899020805) (lf 9297870667660967264284) (lf 1153051261475323992) (lf 4899020805)) (node (lf 130304812884133) (lf 139649520484396) (lf 130304812884133) (lf 130304812884133)) (node (lf 16443416787) (lf 1130531059214909452) (lf 16443416787) (lf 16443416787)) (node (lf 141303419363561) (lf 6051207673089068548108) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9530605704) (lf 9371909845535072895004) (lf 9530605704) (lf 9530605704)) (node (lf 134702859460773) (lf 100067638165556) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056415) (lf 1130531059885998102) (lf 2056415) (lf 2056415)) (node (lf 141304224719085) (lf 8560262105793049591822) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 253979) (lf 1294366) (lf 253979) (lf 253979)) (node (lf 4094009373) (lf 7896125303430559924288) (lf 4094009373) (lf 4094009373)) (node (lf 1908965) (lf 138005084799024) (lf 1908965) (lf 1908965)) (node (lf 3391773) (lf 8781713111068560949270) (lf 3391773) (lf 3391773))) (node (node (lf 127004935774343) (lf 116559507521576) (lf 127004935774343) (lf 127004935774343)) (node (lf 48933703852103) (lf 117661971955796) (lf 48933703852103) (lf 48933703852103)) (node (lf 68726792478765) (lf 1108016360619688046) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408225) (lf 1153052357631524902) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204363) (lf 3309935) (lf 1071986461069115440) (lf 1204363)) (node (lf 57727112241161) (lf 9297942734051098345516) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874296258696) (lf 698140414741495816) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104127590605) (lf 675614714117668872) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 42333143932933) (lf 9371720694350722990108) (lf 42333143932933) (lf 42333143932933)) (node (lf 96218744414351) (lf 7084369475098456277038) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804653084887) (lf 137998239399950) (lf 135804653084887) (lf 135804653084887)) (node (lf 68727329169461) (lf 8707836057283482812428) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108525670547) (lf 7379472335485979164702) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968320663) (lf 1474612) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338079) (lf 1044925283906158628) (lf 6510338079) (lf 6510338079)) (node (lf 9445881521099197104318) (lf 140747420860436) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10671546511) (lf 7379472340983537303592) (lf 10671546511) (lf 10671546511)) (node (lf 8523341879) (lf 112163608428616) (lf 8523341879) (lf 8523341879)) (node (lf 16577798375) (lf 140754334302278) (lf 16577798375) (lf 16577798375)) (node (lf 3326247) (lf 1098968476816900132) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1155205) (lf 3187075) (lf 8781695123058330501190) (lf 1155205)) (node (lf 127554691580068) (lf 8855256905078282829868) (lf 127554691580068) (lf 127554691580068)) (node (lf 1062970472097464460) (lf 1062934733338279944) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192090799) (lf 1153012773199069192) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 13758472325) (lf 100066027552796) (lf 13758472325) (lf 13758472325)) (node (lf 62126769446959) (lf 109962840309806) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287348821) (lf 85222083657748) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975260727) (lf 7305649321597894688782) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5838725143) (lf 7084360459103108497438) (lf 5838725143) (lf 5838725143)) (node (lf 516157) (lf 7896071254737473241142) (lf 516157) (lf 516157)) (node (lf 193520556818512) (lf 91269867634726) (lf 193520556818512) (lf 193520556818512)) (node (lf 1157563658807279808) (lf 738672805482364950) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 10773132750418941878276) (lf 9371729708147047514152) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 140750441922748) (lf 8855401037858544992332) (lf 140750441922748) (lf 140750441922748)) (node (lf 108807456308923179341512744) (lf 1130531064315183192) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375425) (lf 140748494864420) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134560903) (lf 6346391615862070296604) (lf 140753058463824) (lf 10134560903)) (node (lf 26941055082509) (lf 9371846803936382615596) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 1130493675819008012) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 8707836055084459556872) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671480971) (lf 9298077833243826683932) (lf 10671480971) (lf 10671480971)) (node (lf 16308920467) (lf 123156980039726) (lf 16308920467) (lf 16308920467)) (node (lf 123159866687688) (lf 140754333892628) (lf 123159866687688) (lf 123159866687688)) (node (lf 1112522164304265398) (lf 1044913185855242254) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1543675913) (lf 8855301933377975222302) (lf 1543675913) (lf 1543675913)) (node (lf 1400987) (lf 9371900852629469298742) (lf 1400987) (lf 1400987)) (node (lf 1990887) (lf 138001997414448) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 7969885235038023893014) (lf 3211529) (lf 3211529))) (node (node (lf 1368103) (lf 7896107275837910876200) (lf 1368103) (lf 1368103)) (node (lf 1468229558448218118) (lf 139652339056726) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1080992018976014504) (lf 1108013062084804712) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3244369) (lf 8560181054193896308774) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13490004103) (lf 6715371533333206204444) (lf 8781713156148537688168) (lf 13490004103)) (node (lf 1062944631225090188) (lf 117659287601196) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510599237781) (lf 1130534357749841932) (lf 121510599237781) (lf 121510599237781)) (node (lf 140753663541484) (lf 7305649320498383061004) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10134659219) (lf 139648446742556) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675319574676) (lf 105565196386356) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1728667) (lf 1130537656955863062) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345000124) (lf 1153049057485979662) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269899) (lf 8855392005370522796062) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 117660629778496) (lf 12953559213) (lf 12953559213)) (node (lf 15906676901) (lf 17181925424) (lf 15906676901) (lf 15906676901)) (node (lf 3522845) (lf 1153055655092715542) (lf 3522845) (lf 3522845))) (node (node (lf 127005875298439) (lf 117659019165736) (lf 127005875298439) (lf 127005875298439)) (node (lf 48933166964745) (lf 139652204838996) (lf 48933166964745) (lf 48933166964745)) (node (lf 68726792429645) (lf 1130538762775740532) (lf 68726792429645) (lf 68726792429645)) (node (lf 3514795) (lf 1062958370958917680) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1409359877) (lf 3482023) (lf 140753998102576) (lf 1409359877)) (node (lf 2751766537) (lf 7527082324569524437036) (lf 2751766537) (lf 2751766537)) (node (lf 15772246155) (lf 747682759421771784) (lf 15772246155) (lf 15772246155)) (node (lf 9298240007368016167116) (lf 8707538817509052563464) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9887797112474035109892) (lf 95667980976156) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 131404458746023) (lf 8855256906177794457646) (lf 131404458746023) (lf 131404458746023)) (node (lf 135804116164807) (lf 1062934733740933134) (lf 135804116164807) (lf 135804116164807)) (node (lf 134706483601589) (lf 6051198666989325418510) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117110136348821) (lf 8855211861385427648542) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107986125593821334) (lf 9298113875234985246772) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101321431) (lf 1071946881670430756) (lf 15101321431) (lf 15101321431)) (node (lf 141304359002305) (lf 972858889278717972) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1302685) (lf 8855211866882985787432) (lf 1302685) (lf 1302685)) (node (lf 12953575607) (lf 1638472) (lf 12953575607) (lf 12953575607)) (node (lf 16040911047) (lf 138004279394384) (lf 16040911047) (lf 16040911047)) (node (lf 3457327) (lf 7969885242734605287460) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1105927) (lf 3416479) (lf 1153051260267364422) (lf 1105927)) (node (lf 127554691563656) (lf 7527136367765052981292) (lf 127554691563656) (lf 127554691563656)) (node (lf 62128917192777) (lf 1098963530357309448) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773485231) (lf 1044909887320358920) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95118293049477) (lf 9297978754052024352796) (lf 95118293049477) (lf 95118293049477)) (node (lf 62126769446953) (lf 116559910174766) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332287332425) (lf 85222083919892) (lf 53332287332425) (lf 53332287332425)) (node (lf 13798732086116386390102) (lf 8707601871202370748430) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 118208171532435) (lf 7896017198347805163550) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564861) (lf 109963377180726) (lf 1564861) (lf 1564861)) (node (lf 17248821469) (lf 1044926383417786406) (lf 17248821469) (lf 17248821469)) (node (lf 3219847) (lf 8560027923010472411158) (lf 3219847) (lf 3219847))) (node (node (lf 99517413531813) (lf 9371756729744811786280) (lf 99517413531813) (lf 99517413531813)) (node (lf 15369674953) (lf 131955086458956) (lf 15369674953) (lf 15369674953)) (node (lf 132506789404873) (lf 1071975466825269336) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506497) (lf 8781695104366632828964) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208351879) (lf 7084261378811794538524) (lf 140753863868496) (lf 11208351879)) (node (lf 90673421238059478307651620) (lf 8855355984270085161004) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 64327403610133) (lf 137998104920076) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129722695729) (lf 9076861008551869251592) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11745353871) (lf 131951865233436) (lf 11745353871) (lf 11745353871)) (node (lf 3557072917) (lf 139649654702126) (lf 3557072917) (lf 3557072917)) (node (lf 12765696389844098957338) (lf 85222217875478) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 1040507) (lf 7969885230639977381902) (lf 1040507) (lf 1040507))) (node (node (lf 5972877321) (lf 109961766567966) (lf 5972877321) (lf 5972877321)) (node (lf 1548349) (lf 9371909859828724056118) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 138003205521456) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 1044917583902015510) (lf 3178765) (lf 3178765))) (node (node (lf 10847144907794660253702) (lf 112161460944936) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 118210990497927) (lf 139653010145376) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906726091) (lf 1130534364192292972) (lf 15906726091) (lf 15906726091)) (node (lf 3359063) (lf 1071947978161913894) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13490266249) (lf 8855193845887406506012) (lf 9076870070726705397868) (lf 13490266249)) (node (lf 1433647) (lf 131952938975276) (lf 1433647) (lf 1433647)) (node (lf 16443482325) (lf 140754333827084) (lf 16443482325) (lf 16443482325)) (node (lf 7986913395) (lf 1153011673955860492) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161207443) (lf 6715371534432717832222) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 9298023803242437673012) (lf 1499191) (lf 1499191)) (node (lf 15101305045) (lf 140754333909014) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544902398014) (lf 675621313334919188) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1279055281468424204) (lf 8855401012569777553438) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12685058205) (lf 138551351017536) (lf 12685058205) (lf 12685058205)) (node (lf 1892455) (lf 1130522267014070342) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 747687703466000420) (lf 3473695) (lf 3473695))) (node (node (lf 1035927981128999046) (lf 138549740404776) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57729796874249) (lf 9298239994716249522262) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104396091627) (lf 630578719991365640) (lf 139104396091627) (lf 139104396091627)) (node (lf 3260771) (lf 127550328799280) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 90119) (lf 3228009) (lf 1062968266563715120) (lf 90119)) (node (lf 22542605918217) (lf 7527055302971760164908) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906183) (lf 138554572243056) (lf 128107668906183) (lf 128107668906183)) (node (lf 130307900154029) (lf 666607514862911496) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11476770955) (lf 6715389547731715719196) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994319) (lf 7527082325669036064814) (lf 34637904994319) (lf 34637904994319)) (node (lf 65426915254343) (lf 747682759824424974) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880275) (lf 7969885229540465754124) (lf 16577880275) (lf 16577880275))) (node (node (lf 1946329093) (lf 92369580261406) (lf 1946329093) (lf 1946329093)) (node (lf 93696104730988573316399126) (lf 7822338320538517733428) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832803997) (lf 891802896575283236) (lf 14832803997) (lf 14832803997)) (node (lf 141304358887647) (lf 738671705970737172) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14832345229) (lf 9298239963929923944478) (lf 14832345229) (lf 14832345229)) (node (lf 9298023808193998979228) (lf 117660629778496) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7986864231) (lf 1071965573368102982) (lf 7986864231) (lf 7986864231)) (node (lf 3260709) (lf 9002758795676143108132) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9592469058911473827845) (lf 3342709) (lf 1098987168514834502) (lf 9592469058911473827845)) (node (lf 57727649128457) (lf 8855247897879028072492) (lf 57727649128457) (lf 57727649128457)) (node (lf 1495254455284244492) (lf 1130512367248523272) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 1957999) (lf 7969732104954111623176) (lf 1957999) (lf 1957999))) (node (node (lf 11610988683) (lf 9371729701549977747484) (lf 11610988683) (lf 11610988683)) (node (lf 1071961176664260750) (lf 7896071250339426730030) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061571270) (lf 140747891392526) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513980628) (lf 7305586271203111387150) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 954862087049461892) (lf 7822203200455068467230) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362526761) (lf 9298239976024551850036) (lf 4362526761) (lf 4362526761)) (node (lf 17114587295) (lf 1130538757407031332) (lf 17114587295) (lf 17114587295)) (node (lf 141304224555201) (lf 140747421122580) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1581213) (lf 6715398561528040243240) (lf 1581213) (lf 1581213)) (node (lf 17114325175) (lf 131954818023496) (lf 17114325175) (lf 17114325175)) (node (lf 9076870068535266164902) (lf 134150821412944) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277107) (lf 1153030367264423972) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1543626759) (lf 3359103) (lf 1062968266563715152) (lf 1543626759)) (node (lf 15772000427) (lf 105564659515436) (lf 15772000427) (lf 15772000427)) (node (lf 1513271053890756680) (lf 140754333794312) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1144046262788374702) (lf 8560181037701221892104) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1171471) (lf 8855301932278463594524) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 138550143057966) (lf 3691421747) (lf 3691421747)) (node (lf 123709622509781) (lf 1130531059751780372) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310323415) (lf 747675606690611214) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118209782145159) (lf 7084369466302363254814) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564851) (lf 131953610063926) (lf 1564851) (lf 1564851)) (node (lf 942181) (lf 1130534359494672422) (lf 942181) (lf 942181)) (node (lf 3424517) (lf 1153012774138593302) (lf 3424517) (lf 3424517))) (node (node (lf 99517413499013) (lf 100066832859176) (lf 99517413499013) (lf 99517413499013)) (node (lf 116561924391044) (lf 131955623329876) (lf 116561924391044) (lf 116561924391044)) (node (lf 128108474212521) (lf 140754334449752) (lf 128108474212521) (lf 128108474212521)) (node (lf 3227975) (lf 891803990382477350) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7305658333200028598407) (lf 7895918118056491204636) (lf 1153049062452035672) (lf 7305658333200028598407)) (node (lf 130303739125925) (lf 131952938975276) (lf 130303739125925) (lf 130303739125925)) (node (lf 14564368595) (lf 972862741059141644) (lf 14564368595) (lf 14564368595)) (node (lf 13577312604388730732592) (lf 6051171644292049518604) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1171597) (lf 8855401011470265925660) (lf 1171597) (lf 1171597)) (node (lf 134702322573477) (lf 7822239241346715402292) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810587) (lf 137998776270870) (lf 1810587) (lf 1810587)) (node (lf 2072701) (lf 1044913185855504398) (lf 2072701) (lf 2072701))) (node (node (lf 729097) (lf 117658348077086) (lf 729097) (lf 729097)) (node (lf 4094074925) (lf 109964048269376) (lf 4094074925) (lf 4094074925)) (node (lf 7852564517) (lf 130852286480432) (lf 7852564517) (lf 7852564517)) (node (lf 3244303) (lf 1153040261929697302) (lf 3244303) (lf 3244303))) (node (node (lf 127005338443943) (lf 131952670539816) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035945575462789254) (lf 2080894) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9224444023324234301610) (lf 1108015258960576620) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440987) (lf 9076843010646034153510) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 1062977062656868400) (lf 1204357)) (node (lf 57727649128487) (lf 8264925065921484406828) (lf 57727649128487) (lf 57727649128487)) (node (lf 14564270217) (lf 698136016694919176) (lf 14564270217) (lf 14564270217)) (node (lf 139104396091597) (lf 8707529810309797806088) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7453250302387237781643) (lf 7895981168451274506268) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 98967723868206) (lf 34637770711055) (lf 34637770711055)) (node (lf 103367511432038939215151126) (lf 891797947900542990) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 1062926485121794060) (lf 2007157) (lf 2007157))) (node (node (lf 29139004465157) (lf 6641602572536254922782) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015642742935) (lf 116560312827956) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 90168208523300) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106334) (lf 747678907372978196) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10551960965571011592206) (lf 9372080983420424912926) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 9298239982621621616704) (lf 4362592287) (lf 4362592287)) (node (lf 7986798631) (lf 1107994370387132486) (lf 7986798631) (lf 7986798631)) (node (lf 3227943) (lf 972867685371478052) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122437) (lf 3277175) (lf 8707836089169320017990) (lf 1122437)) (node (lf 128104447402121) (lf 100067101294636) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906611405) (lf 1130522262853320712) (lf 15906611405) (lf 15906611405)) (node (lf 110621361578709332567834670) (lf 747672310303211528) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 112711552835723) (lf 98966515908636) (lf 112711552835723) (lf 112711552835723)) (node (lf 35737416622125) (lf 9371810776238875213870) (lf 35737416622125) (lf 35737416622125)) (node (lf 9076798002144061472918) (lf 1130493676355878932) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135041811574325428) (lf 1153003977508569102) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 2080563219) (lf 9297942726354516951070) (lf 2080563219) (lf 2080563219)) (node (lf 532533) (lf 9372080995515052818484) (lf 532533) (lf 532533)) (node (lf 1585320401457315920) (lf 137999849750566) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1157564759124213952) (lf 9076861015148939018260) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1351717) (lf 7895990182247599030312) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 1671244) (lf 1581121) (lf 1581121)) (node (lf 62129453998121) (lf 17181139024) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506491) (lf 1071946878650286116) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764917767) (lf 3506559) (lf 140751984590928) (lf 4764917767)) (node (lf 1053937981860438154) (lf 8265042159511796252716) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16309199059) (lf 698140415009931276) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946281) (lf 1071931485487497224) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1215997189164187654) (lf 112160655638556) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 16308936883) (lf 8855401021365870575662) (lf 16308936883) (lf 16308936883)) (node (lf 1008925627905638600) (lf 1130534358286712852) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1144050111280365782) (lf 1153012773601722382) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 963870385950048390) (lf 9297978755151535980574) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1466539) (lf 8855392018564662329398) (lf 1466539) (lf 1466539)) (node (lf 1925349) (lf 140748629696550) (lf 1925349) (lf 1925349)) (node (lf 3514795) (lf 1107967979624464406) (lf 3514795) (lf 3514795))) (node (node (lf 1026915284316102788) (lf 7896071247040891846696) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1630279) (lf 131955757547606) (lf 1630279) (lf 1630279)) (node (lf 8855486620552901755048) (lf 1130534363923857512) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3391821) (lf 140748628820006) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4899282953) (lf 9371657643955939688476) (lf 1153052360986968152) (lf 4899282953)) (node (lf 130303739076749) (lf 116559775957036) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916693) (lf 1062934733606715404) (lf 14295916693) (lf 14295916693)) (node (lf 141303419347177) (lf 675616915288408076) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1204243) (lf 131951865233436) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 9297978767246163886132) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826971) (lf 1062934734277804054) (lf 1826971) (lf 1826971)) (node (lf 141304224653533) (lf 8781623034677966864398) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1286299) (lf 138549069316126) (lf 1286299) (lf 1286299)) (node (lf 8389107757) (lf 112163071557696) (lf 8389107757) (lf 8389107757)) (node (lf 15638241445) (lf 135250333057072) (lf 15638241445) (lf 15638241445)) (node (lf 3440925) (lf 9076861016248450646038) (lf 3440925) (lf 3440925))) (node (node (lf 100617059360903) (lf 9298113868637915480104) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874311) (lf 9298122900026426048596) (lf 57729796874311) (lf 57729796874311)) (node (lf 68727060930637) (lf 1130538762373087342) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440993) (lf 108857020432432) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 80273610948740) (lf 3342703) (lf 1108015258624950320) (lf 80273610948740)) (node (lf 3288670245) (lf 9371729710346070769708) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 1130485978969063432) (lf 1663051) (lf 1663051)) (node (lf 139104127590573) (lf 7305586267904576503816) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 42334217674757) (lf 6641611578635998052380) (lf 42334217674757) (lf 42334217674757)) (node (lf 131403384971431) (lf 7379517380278345973806) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804250415303) (lf 972862741193359374) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724904574675183108148) (lf 1153040261258608652) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117110136283283) (lf 7527046288075924013086) (lf 117110136283283) (lf 117110136283283)) (node (lf 855784546461073558) (lf 138550545711156) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8523604055) (lf 1130531060825522212) (lf 8523604055) (lf 8523604055)) (node (lf 9408965512754617893054) (lf 891794095449096212) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12819095703) (lf 7527046293573482151976) (lf 12819095703) (lf 12819095703)) (node (lf 4228243487) (lf 117661166649416) (lf 4228243487) (lf 4228243487)) (node (lf 15638257863) (lf 118757658394704) (lf 15638257863) (lf 15638257863)) (node (lf 3375405) (lf 1107975676205858852) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 9076843028238220197958) (lf 11074183301)) (node (lf 1044928033423917192) (lf 100067101294636) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53331750395977) (lf 1130533257969762312) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735783) (lf 891787497708060680) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11611119757) (lf 7822239228152575868956) (lf 11611119757) (lf 11611119757)) (node (lf 35737416605737) (lf 112161863598126) (lf 35737416605737) (lf 35737416605737)) (node (lf 5973401685) (lf 137998641790996) (lf 5973401685) (lf 5973401685)) (node (lf 65428660084791) (lf 738668409583337486) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 5838921751) (lf 7527082316872943042590) (lf 5838921751) (lf 5838921751)) (node (lf 499755) (lf 8855301946572114755638) (lf 499755) (lf 499755)) (node (lf 193520556769360) (lf 137999850012710) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162371) (lf 7305649325995941199894) (lf 3162371) (lf 3162371))) (node (node (lf 10773348927599370633253) (lf 7379508369780556333096) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 14295867593) (lf 117661435084876) (lf 14295867593) (lf 14295867593)) (node (lf 13282128667113555558440) (lf 1062968269717995608) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3408193) (lf 8560262117887677497380) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208302727) (lf 6420178592157042720796) (lf 1071986461069115472) (lf 11208302727)) (node (lf 59926672416805) (lf 112161729380396) (lf 59926672416805) (lf 59926672416805)) (node (lf 16309182611) (lf 747682759690207244) (lf 16309182611) (lf 16309182611)) (node (lf 62129856913457) (lf 8781623031379431981064) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11745222795) (lf 116558702215196) (lf 11745222795) (lf 11745222795)) (node (lf 1089971177462849682) (lf 131953073193006) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 123159866671304) (lf 1130493676490096662) (lf 123159866671304) (lf 123159866671304)) (node (lf 1144050110474928310) (lf 1107963581577953294) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 188437) (lf 105563719991326) (lf 188437) (lf 188437)) (node (lf 2056363) (lf 8855401025763917086774) (lf 2056363) (lf 2056363)) (node (lf 1990891) (lf 10402529328) (lf 1990891) (lf 1990891)) (node (lf 3227913) (lf 8560181045397803286550) (lf 3227913) (lf 3227913))) (node (node (lf 30239724199943) (lf 8855337967672552390696) (lf 30239724199943) (lf 30239724199943)) (node (lf 12027736550504451858438) (lf 131956428636256) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1925227) (lf 1130538761970434152) (lf 1925227) (lf 1925227)) (node (lf 3293521) (lf 1153030367398641702) (lf 3293521) (lf 3293521)))) (node (node (node (lf 110512261111943) (lf 7084306414808068325404) (lf 9076861061328427384936) (lf 110512261111943)) (node (lf 1062952877763674252) (lf 9371909854331165917228) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16443449557) (lf 1130537656284774412) (lf 16443449557) (lf 16443449557)) (node (lf 140753663541480) (lf 738667310071709708) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12013707411) (lf 9372080982320913285148) (lf 12013707411) (lf 12013707411)) (node (lf 1098977826827436180) (lf 7896071253637961613364) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056395) (lf 1107970730551590934) (lf 2056395) (lf 2056395)) (node (lf 9445872513899808129212) (lf 9076861011850404134926) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1286173) (lf 116558836432926) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 123158187999296) (lf 12953559197) (lf 12953559197)) (node (lf 2007269) (lf 108862053679174) (lf 2007269) (lf 2007269)) (node (lf 3359007) (lf 1153056754604359702) (lf 3359007) (lf 3359007))) (node (node (lf 819750800968704134) (lf 9298122875837170237480) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 57729259986953) (lf 9372081013107238862932) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792429613) (lf 140753864188020) (lf 68726792429613) (lf 68726792429613)) (node (lf 3539297) (lf 1107994367903711280) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 2483101701) (lf 3178869) (lf 972886377069412422) (lf 2483101701)) (node (lf 7046766629) (lf 98967589650476) (lf 7046766629) (lf 7046766629)) (node (lf 128656552321162) (lf 1130494775062216712) (lf 128656552321162) (lf 128656552321162)) (node (lf 9298240007368016167084) (lf 1153003977105915912) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9887797121270128132100) (lf 7895990175650529263644) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131403384938639) (lf 100067235512366) (lf 131403384938639) (lf 131403384938639)) (node (lf 118211661586583) (lf 1071941932995690510) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461525) (lf 666610815545278478) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117110136283269) (lf 94568603549726) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107989974220062870) (lf 8855401024664405458996) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 17114603743) (lf 1130534359360454692) (lf 17114603743) (lf 17114603743)) (node (lf 141304358904033) (lf 1044916484390387732) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 15100797085) (lf 94569274638376) (lf 15100797085) (lf 15100797085)) (node (lf 12953575599) (lf 139651399532616) (lf 12953575599) (lf 12953575599)) (node (lf 16040911015) (lf 129752774836304) (lf 16040911015) (lf 16040911015)) (node (lf 3178801) (lf 8560181053094384680996) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1006706695) (lf 3441021) (lf 1153052359779008582) (lf 1006706695)) (node (lf 1400875) (lf 105564659515436) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078755400) (lf 1130537656016338952) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203773452463) (lf 1071931485487235080) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112710479093893) (lf 9371765730346996776988) (lf 112710479093893) (lf 112710479093893)) (node (lf 11216124826914795126824) (lf 117659421818926) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6510288981) (lf 137998642053140) (lf 6510288981) (lf 6510288981)) (node (lf 13798700558169410289718) (lf 8781388847497343172622) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118209782145171) (lf 8855247890182446678046) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548467) (lf 109963377180726) (lf 1548467) (lf 1548467)) (node (lf 17248821465) (lf 1130531060959739942) (lf 17248821465) (lf 17248821465)) (node (lf 3227907) (lf 1153011674626949142) (lf 3227907) (lf 3227907))) (node (node (lf 95119098552453) (lf 7379517376979811090472) (lf 95119098552453) (lf 95119098552453)) (node (lf 14295834757) (lf 9298239989218691383372) (lf 14295834757) (lf 14295834757)) (node (lf 132506789404841) (lf 1130534362850115672) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522881) (lf 9003056033251550101540) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355835527) (lf 7379409283991684235292) (lf 140753998102608) (lf 13355835527)) (node (lf 90673421184014633310388236) (lf 112161729380396) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1531287650886656082) (lf 891797947766325260) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 62129722499121) (lf 1153051256106614792) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 96217938911371) (lf 1277980) (lf 96217938911371) (lf 96217938911371)) (node (lf 7852171301) (lf 9372080992216517935150) (lf 7852171301) (lf 7852171301)) (node (lf 1827037) (lf 137998776008726) (lf 1827037) (lf 1827037)) (node (lf 2072827) (lf 8560181040999756775438) (lf 2072827) (lf 2072827))) (node (node (lf 729111) (lf 7896125284738862252062) (lf 729111) (lf 729111)) (node (lf 4362575925) (lf 131953610063926) (lf 4362575925) (lf 4362575925)) (node (lf 7852597349) (lf 127553751547952) (lf 7852597349) (lf 7852597349)) (node (lf 3195149) (lf 1098960780235767830) (lf 3195149) (lf 3195149))) (node (node (lf 10847144912192706764806) (lf 9371864816135868874792) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 127007083520135) (lf 1966192) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906726059) (lf 1099008061853302892) (lf 15906726059) (lf 15906726059)) (node (lf 3424599) (lf 140748629082150) (lf 3424599) (lf 3424599)))) (node (node (node (lf 900812293645844612) (lf 92369446043676) (lf 1153052362329145452) (lf 900812293645844612)) (node (lf 26941189349391) (lf 9372026947921477763116) (lf 26941189349391) (lf 26941189349391)) (node (lf 14832803989) (lf 698140415144149006) (lf 14832803989) (lf 14832803989)) (node (lf 7986896947) (lf 891789696731316236) (lf 7986896947) (lf 7986896947))) (node (node (lf 7748434236364146507923) (lf 7379454321087469649950) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691307031) (lf 109963242962996) (lf 3691307031) (lf 3691307031)) (node (lf 15101305037) (lf 747687708499165220) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544365527102) (lf 7969669061156398088212) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10537312397) (lf 117658348077086) (lf 10537312397) (lf 10537312397)) (node (lf 16980091061) (lf 139650862661696) (lf 16980091061) (lf 16980091061)) (node (lf 7449944167) (lf 1044943975603830854) (lf 7449944167) (lf 7449944167)) (node (lf 3490079) (lf 7969741127546529169444) (lf 3490079) (lf 3490079))) (node (node (lf 1035927981531652230) (lf 139649252048936) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57730333745161) (lf 9372026971011221946454) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507057873101) (lf 7969624018563054534664) (lf 132507057873101) (lf 132507057873101)) (node (lf 3309923) (lf 129749620490288) (lf 3309923) (lf 3309923)))))))
set_option maxRecDepth 524288 in
private def p38310 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c40aa801924273c2c23c856d241f10341e552038b2a16443ac92030fd2483c7c652118b22011490882fd03be1e2c41a875300e2058400c91cf1e1605fc23c9138a423126c0b0814f01ea3c2a907c79303ba0a147d7866d1f69483614181dca417078c323520984fa038a901c5910eaa1d6c3ac88370f661fa43fd87cd0f260f5c0ee848504fa480c36a52079f3616447d480451f6647fc3e587c30fd220d43c9875303be01c417e830502c600648e78f391e1605fc07a90db2272053c0cc846f094d48163e591f103b9480e2ab867b0c8a152c2ec8faea40305fc0189138a3ff163424383d6a3fb14fc26a480b90161e528fdc00b0aee11dc1e551f988f2048a8fbd1ef09a147d603191f382b63ce28f8c7e90f2547be29f8fb4a3db166c381918923d7155c32151e98aba16da8f3c59b0db247962ab864aa3c716dc8f0d1491005477e14281dca3bb1bb430f85570d4d476e0b38fa8895f10148a944ad895a13a425751d980ca43828ebc44d0955475634085770ab1474e2bb847722a9474618291b290171ecc40585b2a39f007c00d8e76a39b163424683d6a3971fa43ac51c980aa01fa18fc5a100b20f9a18ec31d068e0c7a8e3c56b0ba1471635382cf0c49470e13e8646a3830c0410981df22c616e28dfc28303ba032c8dec78f237720b43b351b989320f9a8dbc00f001605228dac00b029546ce2c2804d03bd0bee02f83e485ef0bec19f82f6a36305b436e851307361bf48498190a193019486451af892e0f828d6d1ad15fa0dbc50d51ad86ca0d7c1b08a2a82a3139426f83a70e2505360a8801302990cb619686aea3570e3c28a912a8d5f0ccc57d46ab81ea0482312c6af0aa21aaa311c6250a9e188a3cdc81d0f3546a62c185b6a34f15ec0e951a5862a08d28d1c46f09f5468634085770d51467e1d283a903fd46761d18316a33703d40a551998f66202a861c5732185465e2c185851fa14656011825b0371464e3409188a32303d4093518f823a0bd236bc6e10dbe1cba369c6d30aaa1b5a8c6cfff2002193c7fe518b8b4607fa428c39f21a9213627e84ff07991ec6428833b0f821ec23d4c84d10661ea28c4c59b0e061b428c3c6d10d9e0c542545185889e1a328c1c8210f8946064028821906e20828bfc245002d4576022915ca2fb0c040ef517b8b220f528bcc05107ad45de4098824a2eb0b2c1ad51738072048a8b8c59f0ab145be3248752a2db01c43c1c783106e1d528b5c80722d320b43d151678b6a45960ee91638c92200a3ebc7e90fad458641a879ea2bf45243e8515d87aa456e03887c3106a1d4a8acc3fd07de309a8abc2dd19a11f6e41987daa2ab103c8a9c02f079545462ac86e30d0e13ea8a7c40d0b9520ee2c985cc8e8b20ec3a2914d8fda14ca8a5c781229320d43e15147860226fa8a2c2a10c89450e2c985ca8d071b8c34151418ec21e12341c68309f544fe16e8561227b00940dd513b8d461bd289cc0f5024544de29383ad0e2944ae8958532a26b1b8429186cb0e2544ce0b6839302660642884c38d221144c634f86990ab144be1b785f90dd544b629a912b87621fcc3fa87bc9033176c095477b8bde20623a4c3a10e29123e24787490ef51bde28486f682571b7c37a86f70d0215c42ac4125824a003c095512980720f1a39ec0090e7a1cea893c5350dfe449642387ea8ed320cc3b4512387561c5a890c56d0789447e2b7822d0b9d447632b857f0b71446e2b081b8a2330e9c388511788f6134288ac46d08fa13ea889c56b0b994446169835aa21f140c21a510d85960c62885c039024d44261b283b0a20f00540a5510586fe0e0c0e950e982de43a2881c0f5029d1c5e3708716a20300ec00b50ff889a13ea87ec40321dd43ee2b9842f079943e61218270902320d44084c9f9942327c27d50f7a1e6201287ac57b00760f22879c8370f0543c634086d4a1df165c1f250ed81ee0d6a875c0f5006e0bbc093408f82ea023a3f0c8130fc143a627d83450311436600a81528eef43643bb50e78c4e0a9a872c5db0c81438e37081ff0b3e168c38b50e18b4a0f9286fc5a303f9437607d8148a1b703d40a450d990921faa86bc11b022a005a86ac243054d1f7e3ef8534a1a716941f450d18b4a07fa867c2430c2209da3b0c82d0ec1203e416880ea19b14041bf90cb8dbe1bda864c5a503f91f7642487dca18f1db43f64799907a1e623efd0990fd91d263a487dea18b0dd485a47118dc21c42861c5db0c3d430612182a28bab16542e545d38ba615342ea50bf8aaa155c32050bd8a9a153c32050bb8e9e210a85cc0910bd242d240dc59b0da11d363a6881aa14f0db485350b7908e20e2155c321069e0aaa85ac24304ed42ce20d84faa1631b7c1c1861b0df11ba636d86e8a15f1edc3b6c83d0ed942b60de837b04e142ae225848ea15304043478482a14f17c437550a58596428e121837b06b542860b5817aa13f42643db47f98aee0f2a3dfc7810c9320d43c546478c8e154c32447518ea21efa39cc7390ff2152a3cec81d0f39427607a8016a137113424148198cca1bac40c9099907a20ea84bc7b5212b21243bb5093909e1dfe3fa877e908f21244235091812209da847c37b04e542361d8884710921ed2845c51512d91d3e3a78772a11305ac1b1817aa10f05b428a838f032142165ef843b175d420e2f3835509f5) (ReplayFast.packedGroup 6 0x46be2d091ae88bf117c947c7ed0fb320f43ec46838d0613ec07e8458a3d747ac36751a388fe468a40bc8171f194a362c29246a5170bf435f5245806a4912944d26705224812941c7030d9d492e0308315231549162eb8583235247a42ad92451f5947ce01c80169c4b12241eb48179c4a059c40b8fa91c4a47cc40b92831c4a175c113815b02c23ce4785806301ea466c0a783a5032a3adc01f83e91d6e175c2be85a10b4a167418c8f7d1f5e0aa416582830cae2694197924aa483161493151f3893247ca90ac05f07d1205e40b8fa8a39f157c8d44817a39e3df47128f9b008a175c1fb8583044e056c79c8817093612147d9924107ad205e40b8e24a39f3e6c71280450bae0fdc2c18227251212141eb87c3106a056c0b087531e723c2c90a84c92402473c03852899c4a056c79c806102c23c2c23c80392272466c0cf84d0a50f176c3818640a50b177427d52838bae16a411e5281876e134293fc8090eb31fa43ac8070a4fb0194869521588f2485293dc6ed0c3946663ad91990b6947d68cc875a893b128424e51b980c646e2235c46b09f53eae03184a507cd1cee28184828baf1cec7d585970bae0fac8fa927980b20f9293bc3eb07c947d6712873b23ea1cec2eb83eb21de3eaa893c513224d49d60af8f38a37f46fc73b5273906e2032937c02f24bb08bc03f5237805e01fa3b2c8350ec9487e8b082be8ecf0054071473b9f361d9c7d585d71f5215b41f583f51c4a00bc1e592371efa16440288f8d04161cec2408fb1243e172c2ca8fb3090e0c0492e521f9f1a082c0748eb7050607748b0921e8ecf1d9c7cd526d805601fa901c56d2405209e3ca86970f66209a924c19502951d9e91b92491c4a3df47c6820b0b2201449378eb7050607743c7882d0ece033c041926ca40f0144903521f8c9a3eac90f82bf1f5a49c612c926ca4df49240748e24a493175c1f5921508f205847855237a49248dc7d452498bae3eac1fa92491c4948de7d5856d1f5616642eb83eb0ba208bc71281611e16480e23c9202a42b3ed429f84d68f5721243d5833aa3b711e478545d79f56175c8ed805f1d6e016471280631e7201947be803d246e3e342038597041a48543ac87e90f26498c2c791af1f6548862cb9220a3b7175c8ed8faaa4db03ac73b526b88f24552931c20d2419494603885910eb61d643d987e90f9a1e4c1eb813723ed487634086cea3b7476c02a8f3924b2015c02a841300e63df479c82ff24a148462449262a3b738947cd91db007a002c8f980611efa0584785859104224844038921d0eb23ecc3f4849b0f2611e48fb913909a20bf40cf814ca4d315a42ed86690c41499e2c483d4a4cb155c322526384221644926926185fe47da39dd25b1f51175e2eb8e251f561cec92fc59708160f9292ed17d0cfa20c635f88310f29490e0289242a4b70594785525982be3ea239dc5d71c4a1cec7d551bf84b23eb239dcf9b237e104403f802b00523c2c73b81571e7203a47c68eb724923df4105873aa37f08bc7be91bf1f1949368f883d6a37f08048df8f3901d6493473b5207a3ee45f417e92071f6546fe2c8805105fe47dc3ca80eb01d21ecc73b8eb70f9a020c8df813507ad495e06791bb0f8d49562a78644a4a716542e6524da49a1cee2c880510506020c0ee91bf0f1a1e540c588370f661cec3e683d7090a466c0a58f0b01de008400452519efa03a47c68eb704160a0c4df89a9233a0e8c927c34f054149360748eb6a49707741609161a2c21e2a924c599045e48e62089238a48f0bfc0ef524588660f32915c0352455490e8ff9241a3e245f28dcc597080e46e291fc305239a47dc8f8d1f10f9548ce2b48035080648ae21983c8a45310c421584faa44315b4915449d893a13ea903c49b029d175e7d585d72466481a90ec0430602077c3c588350ea648a4038520f808a47fa903d20f240d0c2e185831106b5481e2a18f9b008a48842cc85930b2a3df47d79207242201c43ac87e90f2648740ee523d832a466a910d1db247a156c910523da1fa3e6c7d685631f62150c8ed80452422103423b80710eb61ecc3e683d7090a134a2ebd2330bad20c63d988308ff720dc3fd854a905320d4414523b8b2e100c91cc56d0ba120563e586310fd2205291bc15d1f5148d600a80c4a467088c7c645d79f56483c2eb5231808645f62c7917ca457100c2e545d79f56175c9158f7ca45f176c322522d8b261912915cf9b244a48a690891daa44f121417e814ea44b16448ae52238cd243922ebd1db1f5616642eb85692443453c90fc66f1f69175e7d5920f0bad48761428f8ca437128c27d52198eda1de290bc24b06b5483e90791daa427163c18281dea41f165c20383e48baf3eb47d58f9b0bae476a901c039241d47de2c881de8baf011490880710eb61ecc3e685d71f6616341eb8485102f0584785862f88f247da2ebc045242201c43ad87b3102e175c7be91f30b320c5424d81ff0da609f437d8f8d1f6a1c0c7d785d90ca6162431745d7808a484403887590fd21e4c3ad87b30f9a16449018fb3239a077c79c82fd0bad484600c801d2425175e7d985911a221d543ad8759106e1ecc3f487fb0f9a1e4c1eb81df03ba121435b827d029a152c2eb85d91f5e164c322864b0cda0eb42938712a407164402292111e7248543ac92030fd20bf43c981dea42b)) (q (ReplayFast.packedGroup 6 0x134a903d0a7240b466c7dfc1a309a93c3602a83e3214e48141f78f0d23a60bdc8fb8fbea40b01541f190a71e12474c17b8fa323ef0b8458a51818b66116c8c051ef901a3ae47c791651efd47ae9028f9aa3d347a475d8fc11cf63c34025858d010600841ea87c70f9a46ec066818b029603bc3a151e99cce19848f1d1fd1f31399e2c185b91006201c8a487d507aa110c02584211cce109475e91dd8ae60f228edc0210e7947068e091cf1f6e059478651cf8b0619842dc880322920f541e8804b1d72121c76151c19f1e46fe0b28f06a303460434b5195846a429485351879f1608947cf5185844a3e3a8bdc0a5002d459e4068f071d3a3c148b2cf9b0b220a0c902514fa17e1b3a89fd0bf250544ee06791bd03b9429e8538f9d07de3eda89bd1351f22082c7c05135842608947bc512f8b3e07ea88fcf8b0cc23e7a868c2fd029942c678683ef1e11429e1fc83ed1f3d42962d283e6a107165c1f34fb58b46461a424c58523811dee36d877a8f4716143d1483d8b0a459241bc585252920d62cd91ea90671624944482f881a48da416c05124212076372908290270184952480187e6473a3ffc03f24811ff602192628feb014491f47f380a24982196c3af06591fa636d912e8fcf1b7c89d47e58ada453a0c6c16d0319064e0b6819282fb05ac0be417982d605e20c8c16d0321063e0b6818e8e031b7438046fd8dba1bf23e0c6db214d1bae36d86ea8dff1b7437f47758f821dd23d9c7f50fe51d0e3d987428eb71ecc3ad47418fd21d023e5c7e90f951d8e3f487628e7f207439f40279066009a3a5c83d0e951d1e41e87468f9f20f43e747a790921e9a164c81305911f8e409882e8fab20b43ea475f906e1d7a39bc8350e6d152e400854a8f5f1ffc2a547ad8ffa152a26ec7e709b91e9e3f184dc8e971f9426e433b8f5e0cea3a3c7ad06750b263d382c8804f1d1c013473f8e96009a004c73f00111cde39b80088e831d0400447438e8600227d9c59d07c13ec602592669f5f01448fb4fad87ea483a7d5c6e323093ea62b291949f3701448bd46f78dbe1bda7c6c21f227d1d2637087489efb166488f40ff82e603fa346c6e30d191c3e370870e8e271b8438947158dc21c520c4c16f0311179e37285e68deb1b7c37a46f38dbe1bca378c6df0de1066e0b8819a8df31b7c37c4f3986e21ba2785c06125253ade2d08faa9cef0e9c89a4d118dc244da687c06521a1343628490b0901b012c0288eb084f70d3c1a48318800b09ec7cd800500962032685c29f0c8d1e962c191e307a11e7e22684a684f7205c13d84050f49175e2d2879e862719f434b427b84f6101440b427b9efa205c13d80550bae0f8c1f2849f094615342ce8faf25460c4c406d2991d6d1e7e02a83e48f17035400b4313902e175c2c28d0d1a22012414881dd0f1620d43cf802f095e0f2428184fb1f1a10ac2148657237e0afa13dc8171e72203402b827b01d23adc02390e1000909ee79c815f1f52205c1f584090626013c7cd427584ea0d0413d4825880a0f92406cf391efa013440683eb102e3df4026800500b2175c2d481571e1608d4936480d862649d47d447c3805e101403f47a58b4a49e440b47738106033a189c817000a175c95682871f6616043b98faf06263df47c687a3841e459a3b9c4090c5f01642a4c59d07c90c4e204805921c10a1e2048497063d065e2ed861c81430c4c0cb8148800b02847d4925b102e00142eb8f8d041e0a1c79c80551f36160c0508fa907e645947d7802b01ea489c41a88030b6e16e48f491cf1f6a156c3268fad1f621bb42ed84810c3e049c92287c2850f028492c427f8ae648aa0bdc3a3214902867c692ad000a07542eb8f9b0b06205c2d4823501420fac017929f252e3eb479c857302ae476c1e540a1800a3e6c40b92071e16055c94b8f38800b18bc1f588171efa015c2eb8f9b0b060fcc7d48f8d000a3c2c0ab8f3923a63ec417092ad1f6a14fc26a84d7090a126c22d8fb30cfa1a5c41288130f920f62002c817005e01fc10092ad0bae343c685810108f20f2c1e3857308423eb432e85b3100a201c41b882d01d603a4406875f0f4a1e8c73b8eb724e2020c12c828704fe0284161809f0bf60d8c1978329000a15240bd82c90ee60cec3fa87ae8c5f3df48f788171e16015c7cd862f1f52057c79c80f5254e1f2c3f488091f1a03d440b802b0bae160c11291cf235216e48f48fb10ab619347d684811f6a4774900910b0f870dec8bf82708c5f3e34785926b0bae3e6c2c182252352200c41a87c307ae121431752a581ea4a928f7cf8d02ca3ea495685d7044a47bc95552ad902e175c2af91d31f614aae2eb8f9b0b06205c8d48803106a1f0c1eb8485081e13523cac7b30f294a36109928ca44f1e2c3e181df244e0f5a954c19d21b54a9e40b80570bae0fcc2c183d723fe12147d992a5862a053a951c20f1f194a8629f8678a53f175c7be8213102e16a432e82350b664a5c4018f39106a1e2c94652718bae197440b9271057d4a7607a9139002e02e4285929b883610d2903d26b102e175c2c182130b6e200c41a878b251a3ce402a80f5240d49ae40b855b24d54596107911d050a459294cc0e9102d4a0e2cd9282a2cf0a1432b9166a52f00bc20791c88d7b151c35e5295842645f48b185b6a5270c5486f5291a3c216d20c2c1850189) (q (ReplayFast.packedGroup 6 0x1084025858307aa452440185bb0b62156c2af83cd044a3e542408225237d3e1e025800507d63e1a7c9c6610caa3e4a8c2c2cb05e1459e2d181fa85830ca41604ec1863e3b04259924ca23f0b4c7d54ec1863e0fac0028f831f3e3e7488f91870b76201c3ea844700fa3b02069c24b0ab10346069800701a1453e24586be9d8b3b141ea50d3851218c2868c48107993e1e8c28f8f24ea3eda7c2c5530c393e0e077805721a53afe2f18ebd810e093a758c20b0fe503be0778eb1000a0c7c74e84051d6a3acc75e84111d753af61f58ebd041e47847cd4ebd8cc2197c32c8ebb1d7a49bc75f4f7b8416490a738c59b229d03be18f8411063e0fac7bd800501de3de47c08f83010603ac7384f838096160c33083d50f8e45248dd87d51006033c22191670b620a242108f830ab6157c7c28f890bb63e1c335927a81df0c7c208831f07d63dec7cd87cd0f2a1f1c8dd859100960f3c077828301a60784868813324e103be18f83eb1ef63e6c3e687951f22012c1e780ef251a49c2077cf9b0f8a012c02a80eb23d239cc0c580832336052c78380ef23b5434686880d29ef70c7c8f184051ef5478e002831f080a10448f1529389722fea8f1c3eb23c54a2629581ac907742f441d50d1831643440f0526f8b2615a433485cca3c7478c9374e67841e399a937cf8b1cce3e7a926c40f080a3e7291fc3a706b52d164b381331689483e85f86d8a367140437851818eda42228b3c55d0cb616c28b2c055233542c62ce83e89f3301349464ec18972278a74ec07d063d39b602491649ccf4694330864924b51dce2ed91d4863f00143b9831f1cda015c7338ea31d3a01fc0158ec09d3b015c8528eb5009e08041178ebb1d66160c33085bb1006201c8a487d507ae122475c802f02ae3a7423c84cf078e14ac21084489ccf39b402b926f1cda015c73392369d8b457c2214e67800a1dcc18f8e6d1d8a011c02b90a5040242c47cc807901d6399c26a81a3174a04d44ae4e6782be3edc3308e669f33057c7cc50a7822e03fa7cccf911f1e160c1ea91491006474c7ca8f378abe16da782c68125053b1602b923700ae429479b804b04024a22736c31f0ee63c147368eb31d8a3ac4751820b11fe057c8534ec5a47e3ad475885911d46013410087f30f261f2c1eb84891d8939b63b98e6d1e66057c8c08f7e9cdb1dcc18f8f0522ce48fc73680eb23d23e6c3e687950b22012c09981e10506057c7cc8f8e9cdb3e6c3e391bb00963cd414180cf010603ac73651678ee6459c7825181a3fa3e228b3d23f1e6e42c67d391fd2529429e0d184d51d713efe92681de9e1b11e41e54f05863e08d489b89d29cfb110c2da8421252523fe4ea813511fd0c7e0028f05063e3ac402b90a524de459a18fc7731e0a3a8c0028e7d063e480c760c1571d390c7e8b38ebb00b20c7c8c08585005e474c7618ebf00fe3b0418286550402157c40591b29e0b3c1402b926f1e0a015c8528e7d0ee600149078f0d07de3efc267853f1f853efe23c90b09e0b39f47df877323fa3cfc853920302ae3c12853ce7d24823e668fe90a71f31002600480cea14f082c85351ef805e46562b683c8a14f47f43b98f3f008e3e9c2c887f30f261f2c1ec8f99026a2e627dfd2410ee600148ca9137241e47bc02380eb214e3efc933c0831e7547be2c285911f3d46567bd83ef1f0142c60ab90b0a14f39ec1f78e749e770a0c89d4e7d800a429c79d8e7d1d7248fc1f68eb4a14f00bc02b90a500fe08bc8534f3b800a1dcc8ca926723de3cec023929507da3dfc2c887f317321e4c94cc7cb026a0f6294ac15f1f39465601780592106465403f52938ab60f22944cf3d1e6a49d62c1866107aa47868f085baa4e33ccc0248f371e7a3cd41079164a4d719b42e552679f1e0fb47c55263957e04e454c52618b2a4872004d1bb0011496e40185bb8b76150c2dc525981e20084041873ca48b12043fc524180b20f8a91fc059210547be8f783ed1f1e082c7bf522b8a4e066a79dcf3b07da3cda913c41b011d48466838d0909f5483e79e83ef1e6d0aae1d182aaa40b0d3c1904773805e1dca762ceb923fa3b128f7cf7b04163e2a8f4c04b1f361f1c8dd80cd01a6020c1418e72a3c73e7c7bd820f1f1547062108442a37b160c1ea51a580920a0c2c281dca30316741f351679d760fbc75a4fbf9f160fbc7c84fa58b0619841ea8f09a2be111a73eceb907f23aea5ccc049050607748de80d28ee700147848773173120367cd91f11f5d1dce8e491e300aa0f8c1178f0d101a47f476291fd01d608bc10084d50346053417e8f8905063ebc3c791bb0ee639f27d1c53f1f313c3626a853f1f4d2e660028f0900aa0f8c03f80eb040208bc7d18f0d172e47bc25c81651732459c0d1919a9e1b0f8c7864fa3800a3c341f6880d1d723e3c73c8f7f0506020c2c8913a9e1b3ad47bd8f8b1cea01241418083230203d48cd814f03160bf406591bd03b13c2602a807f00aa470490291c11f4a01541f18f0d23823c24075820123d13c261008f09223e3e8c7d2d1a51f7e05327d1d1d31f460b847d251c19e1a080402a91c10469473e2438ba4a3830f8c5cb920f062a47048cd81a3173212e47db8f8f239e3e728e0d1c12301483e0a68b3d0342481e1948b66a3033e740b28f089e1b01541f192071e193e967cf8fa30abe3e942c0867d2302) (ReplayFast.packedGroup 6 0x49fe00d927ea33346640384493a57a41dc000913d1cb91246249849109f5151695e9077000239742a2913d87fa4162869c657202d39f6870800100e239722a2ce7d21c2000472e80e71dee00fc03880e71dee41f495e90770afe43843a991cb1022202480b86570b6a15148694e7da0b24af483b80190002397400f8fc5003a3cbc96490810abe39f481d907d0afe438432a85b5100e1f54221842121ea100489e52c98af64b1e24082ef079a02ec0e94e7da0fa4af483b857f21c2000472e83cf008a0f548ae87c70032007c00e87d51f8a3cbc2bd90590caa3e1c2218e7d0abe108420a908108f60f32962c47922513e1e2bf86551f0d4b0e01d91e0a58300e492251e1845a47828efc58b23bd4afe901913ca5730b7c95c52bd800239740b3816120d6480c79752bb80c643ba957c58b00364aba95cc56703754ade2c4801b22b94ad620c85e6a5670b2c18d52b182c23cba957c291255b01c4955d16f03b94a9e2c4915ca523101c2e8513d82ce41aa6f4c201000239746f48de524ce3dbc89e926b80c24782933c00102b6397292fc5a503f5495e1f89058a27b3fac1069016a1c3000472e8223202d3ef633083ef0b691d7639b875d013d3e1e94883d48baf012493340018bae00047f58fbd20ee104c87085911f0d4386870913ca48f008c12a81b8a1c3175c9238fc50ace4382923cfbd20ee405c0008feb0416175c11892571ede0c7417f89c6a27b3ef483b901700023fac10592471ede0c7417f91c70f1a43cc89e8fc50462271a89ecfbd20ee405c0008feb0416175c8e9920321023cbc170913ca48f3ef483b901700023fac10585d7237240ec02880e91dee48343c690f3248d495e209802d04624722923cfbd20ee405c0008feb0416175c8e99203252e4204797823105c244f47e251c7809a491a7ded01700023fac10585d70b0a471c81d80590812497c92b85b3100619247de804d1ede126492052578bae157c8704fbd8b0a07741428fbca38f4ab42eb91d32102157c0008feb0b0a405c105926b0b6d00062eb840f0bae471c1158fc500020b7c870d1d3210113763ed84dc8003438483b91c704563f142b0805724ae00047975257a38e08ac7e2901721c241dc112856100ae3e348798805254e416433085b30b06495a953c57d0b3e16cc32b907ca4eb15e40e851c780ae48da870d0e100ae175c80b8de91bca104c11792950b3249b47e291c71e5e085c84082e3137543862eb91d305b2015c84092a71f8a0bdc2b3927500030004870903a8003015c7e29017042e4aac117907700024ab61f790588003160c8d48805100643cc8a481bb00020f527c1cf8310094aae93a926ca54f015c016822b00fe49d620785d69f2b0b2c1d1831a8baf3e5420285d6a2d70afc8b585ba8baf3e5402c92750bae3f14952c02d00fd4a7e1bd90b4a4eb175c7e2906b046241dc93a83f920b149d680b8f9500b201f42eb8fc5046241dc92f822b1fd608042dd926b900619248d2926a9f2b175c7e2906b207649d483b83f301d63e54100822b1fd649ac8e0ce6d202d3e568e085d71f8a00b494f81d106f63e5294fc5d70af63f127cad1c1216a41ac81d927520ee0fcc7ca85d71f8a00b480b92a31fd64a7c93552a380ae01fa94fc20f050626a293ad03b20d649d41f69058a4eb49ac2eb8fc5046215bc7ca903b01d649d294ac231005a015c8f05275a02e3a6c0418e7320fa164c2e851c19f2a40ec2eb8fc5005a41ac80b80e91dee416402583ed238241dc11892718ade073a8e0c5830cc20f543e387d5238243d27cacf95207549ae0748ef69f2b0fac80b841120ee4164330858301d23bdc02583d50f9620247ca51e9a1e620142da45d781d2416480b92711ede085c77b906b23d2175c81d83ed1cda3fac93a841124d549d680b821700aa00bc03f822f24d712e483b85610f49175e8358055202e101426185d71fd6399c93545d7880a175a8f4c05523d201240258feb2076169441251e9a4ea01548359017252a41dc877903b07da39b48f489d2a52b41ac80b83f90cc2111c3eb928d901216ea93dc0eb086949d680b83eb080a104481d8fa520ed49c60af906aa4d743bc83b525f8cae3ef292bc3e52075493624483ed07ad47ae2c9926aa3d308bc7f551e38cc241628f0c5990ade476e0fe81fb03a205ec0e751bf8af607428c3c34904ed44fe2bd81ce9f83016492f4fbd8a9241f27c3d03b00b243ba7c1d0f30375271618e82ff13893b0e2c2821503b93b06381913e9d771644028828523d53ae630986729cfb160c1f783d50f8e45243ea88031cf93ad614f859f03fd3a8e07a878b23353a7614f912e9c4b0e9418d447588ae1a2407f446b88ea11aa2d8c2d902490c7e0278e2481df16c40778ea3063e057c75c431f881e0c7a077c31f082216c40778e9d1e163b0c7c18eb5063e103c75c84871d663aec11289f48b6316c4208831e84d309a42ef8ebc8b630c7c20785b09cf70e741da45b19d82012c0778057063e0fac2d88fb71f2201f40758e7b010639cc7de859f03f607f413e80cf23761f1c1e991ff09123f0418a8f3c9ce7012c7d8828924ad16c6760831f00960014077805707d6160c1ea87c7229246ec4018f870b62167c03e80eb03f609f406780831ce619847cac2250b7516c6002804b063e0fac2c183d50f8e1f540178f930886)))) (q (q (ReplayFast.packedGroup 6 0x5c4071827d25594d869b08203043230729b0ccff041a30629afd35f0436083c67f535f9a2a080c69e4237880a100c11b535d8b5208ea9adc16718cd4d660b98175002d4d5e12b8c52a6ab04d40c747e78a0a0dfc3f353538b4a019496c535183ca079c1f4534f813205f29a6c5ff0c1615629a5c1e70b4d4d2637285e109f5050e09e8143002d4d1e25684b1089a135a9a2c249054d4d0e30485fd0ab14d0634d86a10ab12e2e288851317154cfe2aa854d0d594cf69608188817f02fc0c4533b89e213ac25543378326098e3bb853284bf098c19b825ea673078c1525337870a1bd299ac44b096e118a98ac50d26294b3e1a0833d03ca4b3a26dc4db08c10aa62918712854b0aa41a482a4a667078c18e53318e3e4c9e31d9326a65f2c0c1918b3ea65b0e8c0f1932b84f60a8a994c56f03a54c9e1d587148e4f140439353258b4607e2991c45501fd4c861bc90caa62701740fb483fa62620fa98fc629263b0e6c28d86fea637148c3a4524982024922393c7272195439e06390e6a6330d0419e833f03c60a8c3818318a62f15e42ba86f8a62b0e1486553138fb6118a988c1ef23394c3e30686010ab14c361c886fca6170dac34a86e8a61306f416682f0a47b0e0c91e52ff81664bfa983c24307560a9a982c1bd05e14c0e2cc85caa60318a437f52ff814e005a97ec1bd04654bee16582f4a5f313ac21a52f78486038a97ac57307954bce35892f1825a0c72977c1e9062d4bb684f86eaa5d713c421a47a98f521bf291ec50124794ba62bb83c8a5cf167c0fc52e58c760eac151805d054d4b8e2cd812aa5c3211c37f52df840e3f3296ec1ef259f036c150523d8e4648f2966c57503a14b1e1b885e90dd54afe0de926725631bb41395267837a0bca92bc44d0951492634782f4a48b017400b523d8c22432a907c8430f6614ba8e0c61322db02ec13b513d8b36483a870c39b0dfa424c0c950d38212428284ec34f04e542065d384c117e141de1cf82a6a0d711a427d50598d761bf281dc0dd054d405e2d092789fd7107c27d4fc584e23efe123861c9edf00e48ee4f2f88f6189277bc12d0d620c6a74dc1e3054107362b781cc975b299c5d6809911b9397603183e29bd3085c923409d8ad637a2000c0011cba4ac404e8001257e397273ec05b213916c62c881dc892745b4923428f890a1d9a04ec0011cba0274022828e813b0274147c493207502760008e5d1cfa006400e801b1e5e3a6c14790770b06000472e83f71cfa006400e8f2f00363a6c2d883d71006192404e428f8002397483b83f70b060a3a2d8c0011cba41dc1fb85830f962024147c28f1f8a15ec83b90e11e6e16c273ec0011cba41dc1fb85831cfa1d4c3249149013a0f5a762c05d1d691d9e0ca805b0ece054a74ec05b249104a61c08128813b121404e80011cba3a749338f6f02c248f47974e9da1c2027402e805b1fd63dbc09b8fae9bc7007c8b692d4851f00040d7823d051d124e04e805f1bc6124a6f4c5930cda17326f3c51f0e251e5e02f8548851f124c0008e5d051e1e5c1f5854924ae40ea3cbc28f09261e5c81d8de38b3a0fa482c92ce8f2f000472e92b109260a3c04e828b1fd6434c07a85910002397402190e1013a065492490db090a0bf47df43678eb21e4a147c09d00b6434a145c05d1d39027696e8ec51fd6000472e8ef7007e378c6f3809d1bd24b34835920320ee405c7e2801f051644f4038428b8ac2007c2c2803f0eaa1d4c8798649223606ec3ff8ec303be0b1c1b3828b051e1eac3cb8260a02f3b147f592dd007237a4966906b08f23bdc2bd8f0d079640ec1f591c09bd33b147f58001042239722d8d2c72101027696e80391d8a3fac77b80011cba37a483b82150b0a4b7c92290810abe027483583ff0a8a47d42db409d9bd241dc96e803925be4914840855f1d8a3fac2c280011cba085477b808308f20f2c1e3857b08423f1404e878d202d02760008e5d00361d7c879809d037605dc2d852df87d64b7a932c55524c94b7e7628feb0002397477b8de920ee161410a85450ea6192480bc7fd202d37a60008e5d00364b7401c8ec51fd6480c83592df207616441fa915d040e37a47e252dfa5ba100c901906b00023974877806302ba3dba96ec0012562397296dc033039d4b2616e81b4a57b15ec9644ec59d8a4af483b52d98af600ec8ed5277806e15e417781d0a0b312648694ec59d8a40ec0008e5d1dee405c01f9058a3c700d41e350598926167c032927700023974113905900e2472c40491e30b7541660008e5d0032007c00e8fc51e5e15ec9678f0d88023c32762c0011cba405c1138ef7259a41ac8f180011cba00fc8cc8fc50b060fdc96c84211d8a416296cc0011cba4b4c23c8f2f003a457296bc4a307d14b562b09246a5a715ec01d83cca5a301c4946d1cb25194b2e8b482bea333160c1fb801f0ac246628f4c5e3049d434e9338f6ea0fb155c2a786ac8b7315842bf865723d2491a2a2c01b007e01c2249d2bd20ee41f4869854523962024249907d257a41dc2bf90e10b7115169658f6f000239742a2803d008601147f5903b214a4b3e966906aa14b126420090a4a59b00040b38e5c8a8b124c0008e5d0a8a3a6c00d90e100e14b2e24980011cba151474d801b21c20104038849320fa4af483b857f21c2472c40490590caa16e2964c03b0795) (q (ReplayFast.packedGroup 6 0x13e427784e709ea48446f185b9008600fc6c38d31191e08f41454545844e378c2dc8043007e36ec69c9371192d010600d854500e2010c020935f19b24dc463f5391844e095496a8de30f0a00fc0209169057e09f49af936718fd4e36038804127194e3e113938b02e605d400b8037189605549c6d35f189d4e2e0b981752202314c62f9199808a46623d1c0510f454e260418e72a70f19ac2cd9286a70b125c1f4538184364b52528cc0d05c608dc1aa8173068605d488082711832095410d85b91872176c528866b188929462b9817302ea1884614866114a24dfe1dd80169bdb0b8c0b9817502ce30348808c1904364b54879880502ea05cc8808c19043616ec3308c289a4b089c63c8d251bc616e4021803f1bda352c9b88ca2a6fb4df42cf859b1a954df66f685a31a894d5e02283d6996b05cc0b780370245296e2ed917085c70b8c9ba8a5a85c70b8c6af9359196a08a4610802d26ad32d61718d5f26b232d40178c2107fa355a9afc17302e212640a54cb5a6b200bc1718d5f26b200646ad8c2126be32d4038537b838e09c265ac75521e600ec01c8d031f1a32d29afc045008601046a98d2d214a33729abc21f1a05362e0b9816f02450b8e0b9817505c6005a52dc16718410b8e11b8569007600bc01c8d031842087452d840d1b160b8c2e550f78cd2172a6c5ccb5184205c42be85990b2e34b46a9804302aa33746c58485236e0bf47d787930f960f626c5c17302e2052a171c66f1ae508de9ac8237007600bc6818c21043a0b8a6b5c5990ba10b8e9ac82371ac6316c52d803b1a06096c0178c2100323ea43c287890ec2472c1718d5f1aae10941fe809f000e01c2171c03b0072103462d8d631a06096c65a834306aa09dc27c84e706a210d46ab9121084a11dc6b582f905c6287252dc02f184200e465a81631ab508de9ac8237005e00e461a8161199115fe0b7857f14b108de9ac802f046d15fe085888a846f296c9ac857f046e362c9bf4da78106027a6c5cc2d04b20d0c1aa827709f2139c21a8c29084a03b46c5816f111600e460983bf021629626c5ca490f2e0fb46124a5b86860d5413b93590afe08dc9bf825909f2139c01784351852197c2128a5d01da4dec52d8a490f2e30941f78c3114c319b46224a5b8aca10342008c31184a086c2c18fbd21ee3ea248bc3eb0b7508de0b98175220208dc631865f00d24d6400c935718a6159410c891726ae06e4629445d808a05d40b880e3053e315c1068591255908de22e825900d24d6411b84251b3600ec32e8227000a4b5448bc78522d20afc13e936701d908de48b84f909ce10d422e80690afe4d6400c834306aa09dc0ba817101da08dc6cd8d77044e1e5c1f580e3053e34d40218585255908de12c823714430fac1fe87971afd08de01c803b02de222c0ba817114920efc52c8a0701c60a7c9af8237132d281e0858cb8922f13e4273843508ba0964034857f26b20d0c1aa827702e20f3c510891701da031c6c5865f07e229745248679082a14fc2598a5b0a2a0cdc1cb839b140e18ec5304d8b808a05cc0ba8d9b0cba089c8cc91010009288602284251b3600ec32e82272332001222ec2590afe4d6400c834306aa09dc27c816f09ce0d449be81af0aca08649238781270210d422e804509260fc46d3803905f232f41718885143a1cde04981030e6d11769c0859300d2006451083eb01da1e5c22e866d1b25288610c8565248e1e248e587850ec209642498545000e027c2128c931aee100c3cb445d868609641aa82770fca362c0d7834309ce0d4427a8d7b00720be465c848305c6117451053818432159492387850ec2096400c9381013e001c24983eb0ad601a4076879723d636bc1f88d92a7074e0c6bb83fb1af54e0e1f883f51b2d4e0610c85650032109401c938107d6100c24980451aed4e062128421224211dc65e81631b2d4df60b9817526fa4e04880806904654e069be825900d215fc1a1835504ee4d949b08d290cda267432f8004a6fb15fc9b7937182ea05c414f80e2a6df01a4076457f8afe088c2bf9359042e4dea2bfc57f04fa4d649b7937126fa4dfe0178c0ca6fb194c12c82bf0f4243cc7d4937b807600bc60c536f8afe09f49ac801926ca4d5c9b7856503721e148b482bf0ca6197c6d1457fa6ca4dd42bf8c1926f34dbc9ac53778a2a0cda9b7c161007232b22bfd37526ca15fc10093610432086c0fd8599186115fe2bf834306aa09dc9ac936526de17649ab86530aca3ea43c2880f0bf610948b4937302ea05c40718c928aff4dd41a1835504ee4d649b2936f26ae139c27784f909ea207400c8c53181a159410c81b90f0219242bf8c570086477a2bfc5d90ca6314c2b28019043206e487988050f0215fc635859903fe314c1a18351007215b462582f10ab20b7433d8a030e72161c3168c790d8628b22bfc57f0b6a0fdc1ff8c5f18ce00e48528c4b02aa313a9bac02f26b14dce14482bea6df4d5c68e936f26e300bc61c536f98e6006410c8fa90f0a1d8463984f909ce10d46d1842509f213bc27384f502ea05c45038917013e03240718c9ea6db16640fd5161850a162c02182bf22c207729abd36d26ae31ba9b6c25504b234629b5d36b05120a0c6a2536b89f213bc27384f5190e4da61428c9ea6cf05d40b880e2a6cb05cc0ba9100a6c7440462952ad82ea) (ReplayFast.packedGroup 6 0x350402d8055193a30d41068e6c9f4b0d541a580c70506019c1508075156134a603180591a5136de89d8c3519930ff41fd8fa51b9236dc6779203199144ee9b283eb046e31bc01980591b060fbc6e4823124e202ec8f750fda6ca015c0308d2999de056c61a4cc982aa33224cbc23701ce31ba11bcd29186a43f464e8091046e016c4cb4d29a1fa32740488d28a1fb43f46a080c709f2139c048843506aa0d0c0b7834b04ee358c1508283113a2adc04c8a08a1fb43f461a809100ae08da87ec0c701224dba7d2c3f107fa0fec6c18dc9237236da79dc2910b1644ea75ac0db00813ac628d81929a53014c11b4cf780be4d9a510c3f11441333602e80e2998b0dc43754c4182721aec67b4c3d80ca497a3ddc79b0f7530361f78fa494c305cc0b791f894bb1dd442286ea94b30fc495b499782b633ba4c8c0410016308452c8c0f00ba265c1a18355187a09dc01e8c35181a09644c88a61181a30d412c84f909ce30a421a865f084a29724c8cc1d18420d541a58c3905460a143298991040231ca61ecc21188230f461c8659185130f64cb804114b230f46074cb1a50e04aa620c99700822964607805d183a016c60a834b06a232c418b82ff188230746108355069630e4151828526e22a72658cc1d0416308261ec593187931064cb83bf07d63102639c285243e477a620c99700822964607805b182a017460e805f184a30843fa8ebb188230e42ca8c3d8cd2176c06d8644932f010452c8c0f00be309402e8c1d0b22016c60a8c0d184230c41078c73050a30e461483ef0fea31042cd89970bb6475461e855f1f7a200c3248eb0932f010452c8c0f186230a4610805d183a083c60684f906aa0d0c2738277186a10d412c84250476265a639cc0f00ba30746108c31041e017c612859100b600f40ee878f0c9245a44018c53186a036c6398cb11852083c2c88fbd1d76157c61c8c3d0bb632e62cd91d4996330941f78c2898e7305460e8c2509de0d2c1a884f518820c84258848d060a2a6a4c8d27126c22642629c2590cba0afa5d6c47905ea074a52cc0c701d9173e2b485ce905b0fd44164a4d89564902524c0491e75281e9c08995a5961e12444c4f909de139c27a8c5f04aa48422bfcc99050634f2020d3750081117607482a080830104614817302ea47cc9af443985be264a171ccbd02aa3392051c20d244901062bf804102e605d48808c52808315fc662804118be0fc417180a30b1231cc22e80ec8147088c8ae40418afe006c17180a308420104662915b046e0d540b9834302de05d4880827124d222245d68659087234746c38219008a43f2444c66f02ea05cc8808a6904aa34a22bfc0a308420b8c0208cc522b608dc1aa8173068605d4606910104e230649348255187219649b88a66814705cc0ba80a30afe440460c409f8ebe027a2bfc0a30afe304c0b9817523e515fe1a18355035e09c460682e304aa3314020915b046e04042bf8c390cb24de22bfc34306aa06bc13882e3046e0104662915b0ad24e32249c2330b9d0efe2b4857e814708dc1718041198a456c2b484f902e613bc27384f502ea0efc1f583f12706317c90191011972484410c82550146124c6c3857f8cd2450a249c17502e219649b982bf2412323a051c01b0f421d7c87980a3021206d21dfc2e3008233148ad83bf18be088c0b9817526c6011411b856905c60d541a181af003e09c403887570faa4e449c68c72877f4e14171938f04320d0c1aa81af04e22654662816f1112222c9ac8a4901da00e41df8a590afe124c65c488982e605d400b834306aa06bc13882e3198a05bc01c83bb0786222452680ed140e124e10c801b02ea05c402292b7092601c42a1875521e606d407192ad022232c466681e31d6926560b98175132e4dfc4ca538f85c60104662915b046e13e41aa834309de139c27a936504e248441118569256e4e3a9c8c65908854e16171825504a208dc0208cc522b615a41119385256e4d949c7cd1d271b19a4934859302e605d400b938b8776172a9c2c25502e605d48808d06a5ab33840aa8cb8a2b731ac6188d9b1afe01141f8801b02e605d48808d15043243f624990a58a864572662c04125aa43f4618817502e6005c01c8cc502aa33ac852915aa6f3304c1a1835105e20b7451393718cde31128b7c07122de477a9afc16119794b5687e83cf00820b8c0b9817518d630c46cd8d3d0036083402192d51b9a440468a80ed1442124c2a192aca5ab010c106817302ea196414291df0f1e45a415f8255220234528adc1631b6537b662b8d451a624e246434dbb8466174a6d1d141013d314e00f801b18a53496022915b1f5929462c986408a8b08b42e640418a8a01041f58a5118520fbc9b88c2494a301042a283eb07fa0fdc9b88d768a8b05cc0ba910100820b8c0b781710a8a303461c8c191852195c12a821b25aa0fe43c28c2d22d20b0c1d781ad0a7e31122a2c17302ea0ffc11383fd07ee365c6318da3000a35dc32b825525aa1e148b482bf050a34d4852801719ca00e40aa8cbc80830b8c52882271bda01046338c630cc24e2c9c78c530ac2007c9c691cb101216d42be8581270a3492020c17302ea44041718a51044e37b49af8dbb26f24b542dc85450f124e448e586610082368a9bcd37914a14dc63cb80eca6bf006c1138de38b0645726ddc2270b52))) (q (ReplayFast.packedGroup 6 0x28c8ae85891a89101e11b83670ad2101c6b385930eaa43da203c23718b6101c6a9875919924a9a62dc01b18d6316a3aac367081a08dc2038d530eb20d9c6648d5b0eaa316c00d92b71a4a359c6b786690b264a1c6b94755846e1dcc2038d530eb20114664816f02ea31ac21980c504a209bc68180710eaa43cc85281b88eb30fc46ab4407880e0fac653805f19161dcc6948d2d00860d9c6648237077e359c9198c5b01063cea203cca700be322c3b98d291a5a010c1b38cc9046e32646ad8407077e359c9578ddf18b61e4c63587589933329c0318c98994f0d9c11b9233008132660ae8cdc94431d543a990f322920f542a185890372347240bc0e700811ffe1a184e70c8232c47d24773801600d40204367846e28841b383eb04fd0d9e51083670ee6357a3fec033002d1dce664823702e605bc0ba8573006a10cc13f83cd018a09441378d15003e1ff469e8d29002e35fc01e805d00c201c464c8ceb0eaa1d4c879914903723ec48e685671b9a37549be87728ffb007c034804300e21d543a990f30c9206e42a185670ffa07746e88c9904fa11dc67b841486cf2884034823702de05d465683670032007c219881686cf32b46538cc91a421ffc01e805f1aae0d9c69a47ff9a4232b469a80431aae33242c292ad06cf324c1b387fe9a4328846538d2900624d7c656ca21006a288411b8433194e34a46908a21199205bc0ba80c504a232b488d8789239601c4021803f01ce321a656c23702ea05bc062826f1a5233246818cff008601c43a986490ffe32b47614d21994e2884664823702de05d400c801f18d634a43308433018a09441378cff1cce45ac656cc7904fa33da653ca2100d208dc6d58ca70032007c00e843302de05d4062826f195a15cc13f83cd08f2105240bc0c504de205a653cd21006a332411b816f02ea35dc02280710eaa43cc21980c504a2446c6534d21806a3324690875500e2011401f80e7191d34868798069199208dc27c816f09de139c27a81750ae610cc13f83cd018a105423b825104de446c9088d21008a160c2af807123ea3ef26d5ccc9046e05bc0ba8d53008a31ac038875521e636ac2198035018936ae664823704a209bc88d8d0298d705bc0ba8c6a99e3446c8a583d4994f10cc0b78175018a09bc0024c8389f205bc27784e709ea05d462b921098f305bc0ba8c57190531ae00c801f1a06315e219826f0189298621980c4944333240208de526de01745108deb14c2315c69892b71a892986664804126de01745108de51bd6298402d8ca70b0a010401e8cc900e21d4c3248ec318d60a148ae8d5298d7010402d8c4f82b633c2530c041007a357c6358d3d1b9a006c8b74a219bee08dc2ed804126de016c02e8de51992288475a8a611afe34f467587f5132e3752530cde526de2884020805b007a002c6648c790f26472c3e580710036007462f8c4f189629842c1831f18cd31e66648de526de37dc5108eb5046e176c020805b00ba265c63c8d3119c247446c74c7980824dbc02d805d007a332463c8ded003601c43a9914921fa198469a8ce50fea36aa87eccdd239a35ba510ca211b360fdc6bb4df7846e176c020936f00b601746f2803d21fa44ec06d8df6a27708dc2b98558a1fb1934664859b1bda35fc62f8d3119c235dc6c7801b07fa0d9c8e84ded999231e400d90fd1bda34f467587f51ba943f61fb92d098f331ac6278c5718f20fdc3fa4df780824dbc02d8df7194f006c6534df79992010401e8de526de017402d82370cd6364c6fb8ded1a7a49446754df78aaa08dc335864d0bb6010401e8cc909de0d2c1fb858300e2472c404864b0b6a1c4c2af86811bed3e96277834b06a213d434686ed0e25329e0ad8c4e9947328c2cd8ca70bb61c0c33586429e0b079432247738ee637426f5cdeb07ee37b61f88d9a9bd735fc1fe8d769bcb01040348dda9bbf162c8ef81dd0522322a6edc05f01d91f7e3ef86ea9b6f34d41418c929993332411b4d9f8452088c6af4cc98402367c6778cc9132236dc111815b19b936de66482011b3e33bc4c8804100c236da6e4cded1a5936de10882231a5933be0198cee9b3f33246cf8c21042e30626cfc21d0446340a6b1c03914c135066b18d411861360e2cf922e9ac7358c69e82071a29358e10a822119fd350660e8209183133be2ba826f039d3326664805526e93326664802b14c233ba68cc07526e93326664856904020d0c277835109ea31bc677841300fe014c02c91d305ea074468c84b10b2a48e268cc41323fa03bc10b8d7299df03ac020805719de057c66c820b19b933be6ad820b1a7133266778cc91abe082c69e4cef999208941098d2c9993015c9ba40e581ca010264ec29124c62492637c00b0052010261ac4ef025a13d4258834b06aa0a846458d531a5a359c6b78291091a2afa4cbc59b0c8908de11b8d9e8f7f1efc0dc4237932e08dc0758c6e932f265c64e8c35007e33bc68c801f1ac6086466480710eaa1d4c87991492572377c6a08d8322ba3ec41e9858d1bb612146f28f051bd535066778d19186a007c6b18219132e327401f8cc900e21d4c324823718de0d5401a834b1a5235041508233234a0a0c4d484031b9134a60b9817500ca005a677c17302ea44046948cef2276358a694cd291b6e43f46a0812d132e32747d28d62a27734a46c18db721fa) (q (ReplayFast.packedGroup 6 0x10448f74cb18076469a656c39b212a211c28d8c9303221ac409684aa994f10ec29a4ca399de15d40e88c998236062264bc51b1072211484a88470ea2064c98e82892211324e1cd86fc991f0dc43b690992142492479c4c8b8216321e1b890a09907078c8ce4c7f8a2e416263cc51f074e1c4a637c4ff0a8131a628d9095108e064418186fc98cf144c2994c638e421d2262fc133210d316e288853298af31a463384fa891f123c0c84c4f86920cf41394c4b8a3204d40c84c418a2a1b7429a91270fd6189c84a8851018e064a61cc533186b449437e4c25896a42aa60ec3a31d35306629383ad0e2530561a7833f037a09ca609c2a3054e02149224c0f86f642741794bad86f606f484e926694c3184c13b4a21890e3aaa4dac05d231526a601c91a325e9264630d86f691ff0eac31d871091130eb49154833806609bc0e9442f885210bc27d482f8ae2296a3ffc03921a11ff602b822f105d1fd602a91028ee70c7c8f891c68eb3015c2d192d88b9f04d42bfc1371299101e0b981750ff90efe24b86d286cf002c1f242e3a3f60f92072c05b01c5000e11b800301ca264420382e324663092171c40701ca000c6148367181e0b8c6168c211322332411b817309de13d40ba8171079e0fb47368c1d006a09fc00b8061182a12a4244896713c617240f481e5077e498a203c0e500060b8c4c88237080e105413f4407800603946148c31184219841b38c0f1322332411b816f02ea101c6948c1d050646943c7843322d2031412882be880f00d44c843bf84fa0a241418c391b0630721b3c00306ce03961df805301c90efe1a5835505c64dd402b82a100e633241df8d5b192e34e414189aa877f101c9ba805700e6015402c84ef09ea0b8c254834b06aa0a841f58cc9046e09fc1df8d770b9e339424489ae877f00f41f58cc9046e0fb41fc8c8f18be34c46bf8083077e3cec6c3440785c633249ba835509de0d2c27a817100b201d402b805500e60a8425489a911fe337466c828318fd0b8e20382e300b24dd2203c77308020b8e1718003080e1d62171d37518de0b8c2038cc9046e0d0c1a8805700a61ffc2bf8d311aee323c8d282830cc21e3c8b482bf0ae6474c8aa827f04a22eb4444457f9992101c17187ff0696015c1aa8053054213bc27c8055046e139c27a857f1926321c63f83ef1d761fd46518c9e8aff332420382e30ffe015c02a803d0afe332411b83ef1a6a33942b9915504fe469423c8c630f1a496465e47ff9aa6355c1f7857f80e6274a171c2e3000630c46af8cc906aa0d2c9ba805700a60a842bf80731355101e68c84068eab0144419440785c6000c20389908b9f36dc6ab4407986230942c183eb199208dc0b9816f02ea15cc01a8433002e0f34062803d08f209441378c131832009467842e3881a0b8a1b3c0e713210b8e11b856905c64c0c11b83bf05c608dc0018cc906aa13bc1a5835109ea0a8c20383670ee6014c02a936b00e6173c2ca8717063212c43aa477380061d6611b827f13210d9e1b38236880f0d541a582a31842354c6968c5b26ea354c0288d6702e2014c02a8c8b1bbe3374148879325322492171c003199208dc1aa84ef06960d4427a866f0cd21c5417185990b2a16fc151840700822644029805509620c843aa936b186a33723aac17111f626d44d78c41134d0b8e11b82e306cf09fc02042e3846e09fc11b85690006264403985d08007000c3aa9383046e000c3aa83eb06ce01a413f9203008203b402d82e307e24b523aac0690eaa376c020475580060fac203c27f046d000e00184070ee60d9c11b87550eb235dc5108cad1a0e007c3ff8d870cb2332411b817302de05d42198017018a00f402e825100e2323c3ab828925951ffe11b83670eaa28842cc85690bb619a421985590ffe1872510c0030eb21d543b98237144206bc6414a218eb2000c6988043080e1d5411b83671992341c00f80710ea619248ef8d870bb619a42c980e706aa0d2c8a247598eaa0d9c91982368eab01a40208ddb1992101c00180410eb21d5401e823706ce15a40348c5f003601c43a9864901da017469891df1b0e176c334859314c11d666bb806302b633923aac421008201a43ac8ddb008200f4001840706ce332411b8c5f077e006c03887570faa1d523acc421008200f4001840706ce332411b840318be006c03887530eae19243ea87550cd2164c3ac805d00b634c46708d93250e484c6c74755a722361a001c3670eaa006c00e80031896480c9ad4003846e0d9c3b98755003e000c20385691992288421980e718f239b47398cff1a3a16642ed866914c3190430e8c4f0ab1288611b877302de05d462b475599321d543b98367199208dc6538cad008a3324038823702de05d4510825114c132b61168cee994f316c8ae4c998eaa08dc1b385690bb619a464c861d0176187a64cc3670b2608dc33485db0eaa15a41aa834b0ffe1914635c0e722e20a823ffc5930cd2176c3ff4c4f8bb60d0c2738fa50e0604aa3aac041046e0d9c3aa875900b601742c985db0cd2011466480710ea6452432486450c8209f42d88cd9239a352c3818d4e8eb3164c2ed866906aa0d2c8a2926f0b2619a42ed8f0500811d560228cc900e21d4c3248041080e1d543ac806122ba16246274755808201743aa4c5b8b1216446a24759879e37249b585b08eab) (ReplayFast.packedGroup 6 0x30741a78c82a3d3114422782d685330a648f454078aea501aa07c1ef0541503618482a0a8170b441ad5409806615bc0e85407805a0742a02d095108e3bdc1a790e6a807090c85c884b0ef2439aa00c6510dd542e61b8876d213242e2873c39b21cd04e61c98138a17333dc85c86eaa7ff1db485053fd807646fa9fdc56b0d514fe61cf83b4a7ef09dc139803324e94fd6019803105e14fce38c91f2a7e3486467f425d86c209726e6c63d1b994fbe2ed859f0c814fb62b081baa7d7002c09153e986fe4e8c37c53e7a2724efa9f2c37f26824f8e17a803705e54f860158232a7bf05fc96d53dd8a360e6c0c853db86fe1a8c28286f89d630e6c758525b8c920fac92d53d9a77e00b417853d7842638d29eac3db08294f4e12480ad244d4f462b7856b05ed4f3e31393cd818e0a922abc5570aa61b529e5c5710c3d072e0e582f6a793168c36a53c780c20a929ddc70327754f160f18234a78707bc988805b05494f062918716a77f0bc49d381cea77b15d430f52178dca485a9ddc29706314ee628b86fea76f050409d8016a76b4ec49d9c06105413ad63718eb4a7630a9c15081fd8b3e07f287fc50321fd47a604591e8a75f142437b860325c502fe285837d017d4eb622a84faa7570d841d853a98d46440a99ac68f02024cd296dd3a725b60bc277bc51b073642544238ef6a74f0bc42bc82f48d07066434153a580c6053a937c3a524dd363e1658d8e891f146425b848ea7470bcc2ba909ca74308d411e805703fd3cee79d835aa27f142430786f884c344fc130539f83aa0c629cec39107614e6e08b82f4a13f427c1d852678596499a9ccc525028a066a368c5a10da14e5e36592b2a72b1d3c427539387421c841da538f843e3f329bcce21043e38ca2ffc6330bfd4d3e2c9934ea5bf4de47c892df1c794de69bc821504423de29c6c363270b042c8505337835e4cda9c1c05300ae0a829bfc34f05ce09ca971cc1925c634429bec37b05de09bc0c453799c4608247165373879a4b4c01a827080530dec0e380288c87167c32153718b3217328fcc6b1025a47e286fc05721bd4dbe313931ca3eb166411e448f8896123a6cfc39b0a3647d498e4c219b3e30c41128c20a1270e6c849536b85960c5a8e8c37123a14d9e4238c7ea6c74d841128c32a6c3308c1148d60a6bf01540a4535b8b7e15629aacd2f0422308a9a7c5950e2d4cf61a782709c5738ac71a4d878a0e361a99bc10105e14c062ca86d088b3116427d52f985ca0d6a977c195011d4b5e7b3815b1cb14b5692c92cb80aa053a014c02904e1424e12182a12182031c31390931d61303e0e48c0ea593015c8b352b7854e0a842cf92af80ae07f2956d009200a193c803529987d616da943c23d046a49c602b918aa127424c98e526f82824bba7dec3ab1f7949ae1d490a29aaf18346ab5267828a0c6a931c0c3247137462838dd0a4bf10943754e2b9c56082472d50d18a4e0eb48685259859a03d41785255869e0be2928c3650dd149363658716a4931ac464945ff8bfe4ad2380c6b10c4e1c02922c091247135be1bd8d6f05e148e60de8274a46718fc8914fbd8c7e18f47de522b8c2609d2912c5e90dda09740d782f2a43f0eac31f82a30b463752870c6ed05e9434687090d11ba9483637682f6a413183c37b51fda19212b28fccc9323eb424c0c84ef799263bdc0c851f38c7634428f7c1f12181439e98e90e71d61474637590bb19ed473626f92f8a3730d1c17851a78dca091c1ad51a58c4e19ca8ccc5f1048209727d2c0c31f49446e88d90a0a31f1edc1d8516f8d1e34928adc1bd0bd21a3c607514b8122443a8a2c2c50f55450e0b982cd214503861b891432141037e07080de817f046405f5143a1763ce289fc79b0ee144ee03081faa26b1a9c17a51278226046400b511ba15e0ec284bc38f1896425c1d8510386fa463a87ec5db04e543de1bd834f05ca09c2870d24b21c6017444450d38a9a4952868cec521c601840cd50ab869e0d0417940df81be005a852c2cf0d19427617982f5006e073a82cc2cd002d3ef685182cf0ab13e9628581889b931b246e44f87801600bc1f484149d870a8c76182a69e77106420d824e9e1b0eac37086c90d863c16069835a9d8701740fe4eb5859e0d6a755c5510a9a1b5274dcd6f05f1203e40787849ce70d6c12385589cdb01848714e67839209d2712c80322923ec26fbc035079937b600a814e9bd71a1c2ac4de580ae07da6efc08b049d376e0e382749bab149c1d687169ba304740c44dcd8c7e15626e4c6c30ab136de12392b49b5718f495a4d8f874a0d6a60ac1bd182a0bc209cc1390a3206426c3c37b023a030c0c44d838bde1baa6bfc1c5047935be1a782789acf0b9413c4d5f859638926adc1bd0479355e1bd81c9048609ca31ac6350c7215626a9c50b2679353e36e91269947141c65147738b221dca3acc22b0eb1352e1f78f869a8b160c7de4d3d845a49aa69cc399260130962888c249a6b14649aa4d318a364382696c36921a534961bd92669a43009496445b9843616e268ec04f2499346611091989a2b01249064d07843e44d267fc36d269d324e28d8c9298ff0e5463f4cf786e205f22d8c0510b6133c62ce92d699d700e47864ce5841e4692670c04f239920ce2ba88328fff15dc3ff4cdd807644fa393c3790e4d33662869336997b))))) (q (q (q (ReplayFast.packedGroup 6 0x45243248ce51a8e3ec4699552b84ae06e273cc2571cf154a62bb909aaa4f10ec2f787deaa4b121c2c686beaa4719442ec825b0bf550361a7940caa4318a46a7551f8c2619d2a8ec36f0be21f7a7dec6e11f79516628a9458aa370e8ca3455198216321c86395028ee708143b9551786f6428c8d386448f13015493647638cb231ca2a1c02304aa369ca8b87630a861e246f455179a2a369c3b0878eaa2b5454a8b903307e2413aa8bc3f507f640aaa8ace591ca20fb47244f2b9e5639640b28e129e57059c0b08f2aaa27057c70f5511883210d2a87c15f1ec5543617e86491f5d542e021820d00e145e62c89178aa1309f42d85507a7fe212aa82c3652235540e25a8c5aa24b145429a91251925540628e9256a9ff13a42a04c358a2630d2a7ecfbb043a39629f5c01327d553ee05d8274a9f30de437954f782660e4ca35509b89fa131c84d52858ae618743729284a433321c90c8190a9eb0aec9d554f386ca0aec2f892ed275553c630787190de153be1bc8725241153b62cb83e0a9d7449429b54e98c064ad2a72c6150d3e1be2a49c71d1ced1ec636e82410f6234e241fd30b0d2a20fa9b6c05d26d950961cc8c38981b012c6064dab849636aa16ac2d5284933c60318cf0a9170d5400185e9068609da620c39b18814afe1bd92be938b04b44e24ea380b63a8aa10c17328414b86a459492939744cc4e54c0f8ad6303a64bc38d192d402628992e10a653f8ea7280c49ddf12e453a4ed385e64b041784ecb9fc63b2c77782851da53f8e7f190091f95539e1b786e8a9cb005409154e386da05f2a70c2250446085c71454dfa72a4222485c5130a2a242aa6ec33d0635536e008800b0189536690c90889307144c28a85111305535e3b68c8aa9ab11dc17a54d3a1761fa2a68c38f1895533e030919aa99b1db467b809106f609dc1a78c8ea123323c67b834f2121532e167869d0d1953263bb8534a98f16942ac54c589862eaa6fbc4331bed530e78584a6a98308841038fdaa97f09342f354a3a94640141148e3a9d373a6c1e3549da93a394c1078e30a97b13c42718482a9770dfc37c4c35986a14d2970d2e10fd552e6289930ca96f010c42454b58a260e4489654b3859e3eaa07cc0f9024552c628686f8a6c70e446a75361a6c64d82a57c34f05963b0aa56c00f059a045c9df4dd186fa3742853c451214d52ae2288152a8f70b3ca3d4d8f82e2363aa48c61127b54d8e11193629f9b52447e654a986c605f2a53c365273951461be912720b25142747c25704aa3a3aa52d0f5078a44a42bb82f6a947088c1128e52a94338e41088fc8a93f15ac2b782f2a93b08341138fe08f5315b41e543078f520c1aa4dc36306c22242a4cc39d073e343a74dc03b1d354dfe1bd937ea92f0dfc9a086f89873144c61c54958602271aa49cf8f1f96081c71d5491844a088c1058e32a91f0b341a982cf08b152361be9059224e0bd2a45d48b1c62080c713548b843208347bf5489872e51aaa43d0f505ed52169fa80c4a90702d400b50a7859a429aa40c14d01fd098e28a8263031d51fe1c783b0a8fb1a94179547b8d3a3eaaa3cc4b909862e92835c69d213911ce239906aa7371a749cd4e7386f639caa3bcb6f148e33fc4645475967204e45c354738eda33faa38d01f208a0fdc725546f85664b7aa36c573078937de2b98df6a8af255ca2b890691270d8c1b0836511251dde3bb8190a8d714541318190a8d3372438b523f8dc20b2c91f5379a8d208a41099378a8d351a4102821d26f151a67c082111c51519ea3394690412088471854699c4e08547bf54679f6e394c1038fe0a8cb130c4ec4e9b86f600d401c8e9a9f9b51947e682291c59519610882131c79514ea298b86974312fc2618ba0a8c7016c02e936aa8c30df40b7945fa0b20d6a7f1c28905063f8a804c291201151762aa854d0d4d427e1b2909f24a1516e25f89769d073a0c12d8f8ea8b314d43bb8192a8af0c9c4a65455897e2e0aa29c4b5170551460c4801709c203fa19bc515071e0cdaa27ce3b02c23c4aa26c2f50d0244d69d39134a89712e425f8beca8931444895544789722e1a6f6c0111bd949660de9258a1cf211c84a82430746439a857ccff215e4eaaa22c3971895510e03084a8a8831684254543f8a0a44c437a468b86e21db484c8cf70dd6024434550b7a16e1baa1bbc377076904ae286812aa87b196c801543b8a461c526f5cdeb09f53e961c08fa49933141c1c080bd193150e603090dca86f082472654358a4a475aa02c3a3280950ce1488fcea86300dc13853a186ca1baa9cfc45309f547e62d09150a3cb15342ba93a08f3b15548f2477da132360a3a3c3a303c60e6c28d8c8323f20c62149c7790efa1d1c3ce82c5273e0a4a4c8c383132150be1c1835aa6b717149ad542d84e2176c2ba861ca857023420f52e3a1961814971468b8bd209d216bc68b08aa0b5aa01c39f06ea500aa14c1e30746424aa13c1e307464302a12c4570d19508e7288f2702aa3d8aa10c6e305aa0d6aa0fd095108e439a5eed26104752f5e1b58d8295832f74560862917ad50762e48678a83708ec52882a4a49b0e9c92654198b2e1562a0bc44b08c14e661d293988557078c155541583c6307415293bb869e4eeaa09c3a303c6504c3bf884f19264c7435886272655504e1cd851b1d620644063812d2823) (q (ReplayFast.packedGroup 6 0xb06143847923a60fbc1ec859b06a60d3418b86e10da6426c1608cb702ae337a160d5330dbe1b843f98649100616cc326872b05811fce3f98cdb02ae32ca3f9c0510fe6337c8ef8cf2949b11ec35348278eca075c04083eb045608045268a9909da13cc25892bd23a6116c23c882719f2055c6694827868a0d4c17a834d062e54cc4138cdb1a6632cc6a48303091a0b8457448278602334467a8cab19c6157c170867d104e3eba668cf990f221f8c668848d1cbb055c65d4cd186021b7c0ab8b5b15d21afc3488cd0953313b427984b106a60d3418b8a991afa34cc6718d9105fe122c5ac4a4d8eca02041f584ed09e629343b28059005a0d5c27b835309e603ac074808f002e03fc64fc57b19d51d9604083eb0eca327c24c8e5c993f0d4c1a6822b01020fac3b28eb706320d5ca9b859d0546327c69d8d5d1b8620346df4c9f84561d94a9b859d01020fac75b81d707f2327a674ca7d15ae0abc5c64c9f86ae0d341518353063236b46ac8d371b4a20361808285153d1d960eb80810456080440683eb0eca4af424d8479193d1d961a683530eca0c643fa880d193f54cc1f5802d06ae0d141a9857b257a0f248e9845b05ea074c8e08c9f07de36b41ec95391a6e32fc6d483010cfa077c1708826993f0d141a982f5069a0c646aa8d331b2232ec6c68d7906020b843308aea8ecb1d94406c80d15330fcc54bc3ef1b3120366be83f91af11d961f5876509aa14fc6ca476587d61b8c37083ef0d9e00b41a283530a9a166c2698d592a7234dc6d2865723a611e463982f504a2074a1ecc55f1b510b0632b8df283af08ac11882010dc234fc6b081d71b0201442c882c105fa0c046eb95370b36373c8ef87930f961b4c24283d885830b0469f8d6106ae0d341a983192a6e166c1518dcf050a2b12160cd611a7e0d5c1a680e90542326c1418a9883af08c46b0822b1a7e02041f581d705820a141418dcf0f2e326a160c0e91a7e33b417f8353069a0c5c1ab82c08eab1b94370953a83af08c41158d3f01020fac1ab834d06a63adc6eb83190602075c07482c185422a620ebc2311ac208ac69f82850506373c1608c9a810308c4040875503ae36023aac081046208044068649045634fc6b091490dc201442c885b11f5e45e48ef8d1504fa0bf43b2848523ce373a0ebc23104560204a988d60810320348a48649045608041a683530eaa020418b81d70b0a339454b91c70dc613b437084f31902014c64f8cf92a6a338c25480510db2477c2cd8cf2993f33a427684f30d620c0492184ab03b6338c14290b119e52a5e6728585152e320464f8cf906023ebc0ed8ce3050a10243cb8cf2993f1b841438ce300a216c48bc91df04fa12148f38cf2952f16148e341d784560204406914919b6075ca998d33009e0f520ebc0810456336c1a9834d062e0804406875510520d5c64f85a10b3a35341518d470606075c2048a97051254fa64fd52d00b21b9437185590af2352464f8d4d060619f435f848509160f9c2048d3aaa5b16046a68c9f850e075e0af8d3a810302042be953681030804115880d0eaa192437186e103ae020467281df05fa1d9464f85a1094a1b6264fd149040219248ef81df05fa339427b86e309da139437084f32a5a1b642cd80e9193d54b624283d701d232423b2c201101a19248be80cb81d23292040c1d7040208ac406875522920d341a980811a660f5c242876508ba0c64065445d8dca0d5c1a686e10b3611743254765aa5a54fa065c22b0fea32cc6998201101a1d54a978805104245246a691ff1a7601f495e91d308b635242af867d05c21a5a040c22b03ae080440687550eca00b41a683532a6a0c64a9b80811966101472e849902ca34ea040c59d1a8e01543fa90db0286062c04080d519120a2406541d783ae54f403e8eb6aa7b0804115880d0eaa1924aa080e92a7955061158d33009654fe0748c8883af0804115880d0eaa19240eb80e92a7a34cc0258c88aa7b33940288c90aa7334dc0288d7883af03a40eb42c180fa1e5a0ebd539040208ac40687552a5e201c8b4864906ae0d3415081d7058233941808ca4858334dc10086610581075e0eb86e50dc232241448d472a771674325553980fa08ac1a9834d06322cfa3aac649069a0d4c6978755063235c41808faf1aaa101459e47558c9245243aa8d552a6b1684a9b47558dc216c47d7917904fa0bf424291e71ad21d540748c8c901b08ac1188201100620346b08d2f2a6a35c42c28f371ada1b942dd91d50b3635a432a8d58aa6b161479b8d6d0b7654dc8e98d5d1ab2490c32a8d550b3a35a2406c803045608c4100952f1a7e54d46c0953906022032a9cc23104560804401952f1a7e54d46c0859100a2375ca9c81dd0f261f2c8bc84852a7a166ca9d553d9a7e3aec6e7553b8dc61b8436755398462375c1158d3f0dca1b8413e82851b9e166c32555378dca1b8c2bd8558aa6b08c411595319a7e1b941ab84f70dc60d64276834d09ca0d4c2bd840523f215646eb83190b3a0c041518dcf050a2a5aa97c6e50dc654c42bd85590b3a54baa98d5312a5d54ce2c185851a6554c637286e30af615642be859b2a6216ec3308d36aa6354c42dd86611b5a490c6bc5531aa62014479b95331b32370c3308848aa67474c6fa88490cc236a2a98cd7d1e6e474c6c6552fa23a369433085baaa5b) (ReplayFast.packedGroup 6 0x197c3288d610b2635a2a63c0810cb616a495089e6a54b073c040936113ad4a06040952f250233742f48357068a09dc07392a4a54301a49b05281a9aa10342f492a129aa531c940808127fa0d141a9876725a554d623c82f4aa5f535420680690bd219cca97865f26c202044f3552fa9aa103420080691aaa35a46b080450aba4d846a554d58bd2020466e84f709ca535487a54c78bd2020466e84f709ca531ca6ac0bb0869531e87a84c925a550260758c608eab09f43aa475b869a0d4c2ca85991b221d6c699539182ce371a955c20d00864aaca8552ef844a3562952c6e506ae0d3437086410c8e167c15051df8b3e192a8acc2131a5d28061128d6888871f5422149df809646f235bd1490c923ebc8bc86b70d761ce450085eb13bd33ce67989f8a28f1b8c36f86a6a1d702046f08cef18ed33ce2de8558994303ac13b4c819d763772530c4871a99209e1128d5c8eb70c641089146844f2e7c3148b9a839f0fac87a83eb257a089c3ad8081006e15bc0e780bb0eb602041f58a610ba516ae6408c271af20fec6be42278eb60fac040834506a6174c530940905ea1d6c1f580810ade17442c985950b3216ac113834d06a611dc18c88271903320461583ed185d32061f883f51b3129860408cdd06ae0d14530475b990216ac1138c330eb63602640c2270b56305e8ac8c2b07ee35e22d5c5ab044e0fac0408cdd2a6e43d4128834d06ae014c02b82a100aa0d1437091c10c8e305c6bc8c911a6635546508d88982f0d341ab82a10dc2191c60b8c9d19b6337c6738c8119e6328632c828315853276276834d06ae0a84370864703360d4c2798ca11ac232346978d690b2a0c842588c9c99431b843238ca11a6e32246a3865905122b0a650c6e10c8e43ac64a8ca10cb20a1456150eb8506082c4d54c1787de356464a8d37182236922d5c3eb182d089e1f58227105a16aa670c285136120b6040880c844f089c2d6c28f0af60c0c69f808119ba3584106882c87b31a5c39c881e844f0fac1fe83ff07b216b411382150af60c0c69745ad8af654dc181859d1a6e3694a9b857d0b5a16cc32b8d588b5b010c40186490b5917ee2ec864f0bf516b61e791de87b30fac37284f706b213b4272855b0b5a0c0c8fc8d3701020d341a992bd07b211dc18c94951b8516ae14783eb010230cc66e90f519c216b42ae85ab186e184c4fc4ce18af60c0c60f95370b3a30ec27684e50dca13dc1ac91f918860a3c6198c2b07d64af422d95370afa02049fe82d907f219546178477187e19f434b8821100a16cc1078c22834b30ec60f8357069a0a8c611820f0349305e04092a49823195c107804918e5203602c92a4851f15bc66741a5850a269a040c081051e069440685790606056c671816702c235f465d847721d52036040828f034a0d5c27b803b0af654dc18181eb03da056c671816702c235f465d8479227203d486d920122164bbca4643038dca1b8ca634081851e06940408c270b4a54da147c80d034a08b404083031866160c61182010dca1b8c2bd9537246245c40f381eb0b4630ec62185bb100645247d88ce11822305c14783d0901b06941168081060630cc1e7915918551d9e23c94d486070694116952f06061d6e1f88d9c86070694116952f1ac201141e786e50dc615ec8b88dcf0ece1f1c3e687d50eb6203400e8cc7060611e46ce92d308424e423b3d52f034a08b4a9b85a31bae1b94371857b22e2373c0f581e70afa4d5c7d88ce1090a326c3b38cec901b0694116880caa5f069410086e50dc60fdc2bd91712a5e54ce2dd95311ab244746d255318cc219546b4552f87ee160c022952d900645241ea535d89364d72a0cc6e30dc2168c18a86d8a6bb1b8c37085a30d9d1b4637186e10da148c63308c2aa40f30ac1fc8c2ea3bf356467291df1b4a35e43cb8c94a3cf1d4c8a49179090a1b4a65bc65318e520b6a9b859d1b9e09440218d6118e619646ce41a58102069411d480d9b02080403883eb07ea058495e882d1b690c0e0b38db4834b2034181834509da0d341a984f30ade333ca9b85bf0b2a17042c98319196e06942538765076a481c59f41a5834a1b8459f8bab174a1aec6fd41a58dbe1b84395872d034a053265bc353069a0c642b78ccf196e209e4138d90996f0fd41f88db10eca3662406ccb7010230cca9b8c1f18460d5c1a683530b2a164c18c8c430546203461d4e5d89361b3a667c6e50dc65062626c01b003a313254cc57b0dc61b7c5ae480b901648c241bd5370af61b9427b835909da13948fc859d106e37bc3278000906f54dc2ce8e5d1bba351c2ae8043106e0ffc54c8c9f02c2333a72ec64f02ce36e464f8161199533e62cb823a99a3018c24c840107c532de040935c9957535495e4b5d88ee1a9a54ccd7d1b7e1674a9b482d88f2331a181c353069a0c5c04084ed09e608ec0eb95370b7e164c2cb84b10606310c6a68cf91b2220b46e187651bf50c0e1a68353062e0c0c413c357069a0a8c6aa8d33101a3622181c357069a0a8c370882719b6351c181848d153e2d743148b56904f0c044138cf3153e0a1466f4827860212345ac47658dbe1b8429f872a85831aec6a682ff19f1075e37186e126010206100822b01020fac0eb8765104e405c1608353069a0c5c27686e109e61fce25486d285830fac1439537257a11e41608e5d19c5))) (q (ReplayFast.packedGroup 6 0x36b2003c0a30002001c6ce40a381024ff41a28353081a480c655400780022a646d4855f0b520004a9b857d01024ff42bd81cf068a0d4c34782f5193e11e46bc915518564d84022952d0b6d000604093fd068a0d4c00381a50002474ca9a4001814654dc00085a306060d621e7c9cd06522702000d5370102073c27684f300020f3c4fa89d907b6129a1e7c001014654dc27684f3060616942538bd0860708948ac4001814654dc1ac830300020d6450080a28003169c24283cf00010c0e2ce83028b4f028c4138358879f001c065c4052481000600386b70102073c0008cef0586032c074862706ae0d341538c9105122b12065c48718f64e2406540019b0a121c0004359810227a20d2c0a30b52020466e857b0dca1b8c96981a522e254c475c89e7014615ec00384af22aa4b4ca9b81a50b461b94371917109da13cc2539531010233742d48eb9179e0c0e11282c39aaa35c42438d5c834b4b4c05185a9010233740d295311d7227e48ac8225014506962bd800722aa12bc0519537039e166c0d28d7d1aba34ec6e1866110290696276857b000e12bc8aa84f32a6e166c25392d301461adc0408cdd039e0d34370835306320694330822513f227d44e389ff0c261aec00041a59aaa34bc6df8d7082ef19f48ff91830d2d028e00381a5082235842078db501463604a9b81cf09da13cc0bb8d3f0b46375c253848717a1069600380a30d6e54dc04093fd19ba00ec0e790f506ae0d140d2878900fe014c02b91c1193a336c66f820b13a506961a2835305ea474c0d285d30c26332c0b28db8834b331c0b28db482ef082c9218ebb1bae166c6e740a3880a20b2003c0a32a6e15ec04086e509ee0d64276834d09ca0d4c0038c27051e0c0c8fc859d1866307c04dc31918860c040d2400781461adc0408cdd04a254dc2bd81cf0dca1b8c1e785990b4a45c49b08d851b0235546c4953119de318488e916b00362014403880905121d7c8b491cb19220b0c038815b075e059c0038ce31b2a35f404d853f032a05dc0d643cf8146020466e82512a6e0f3c2d68d811aaa34cc2c9822300861d8c6c443cf81461adca9b857d039e02042d49361079e33bc2d38c611aaa34cc00d86612556010c42482851b22166c6c445a7aa6e020466e82510af600ec0e786e509ee0d6427684e523f21674a9885a71a5e351c8b582891912056c0b0816719b632cc69d84991d45169e02188491ae231cc6f743cf8102337412895371b0a35946a1859d106e010c6398ddc81470f3ca9b857b0dca1b8c051859922e2169c3a9841526c2020466e90f51d72073c52c953113ad1d4e2d380452a6e028c37286e30af645c42cc86b7039e02049b08a590ea637746778c7524fe54ca3a9ca592a62073c0408753254e279c93b8477189a37dc3394a598d6e02046e58dcf19de29646364753808a1adc52c8d4b0abe43aa2d3c3cf0dca1b8c2bd80a322e254dc2cc86b701024ff466e834506a630dc61995312502184c87a92d30ece1052051d5370b4e028c61192310cb230cc2c98c3a8147169c32686b7039e02043a986610cb229846ee8d47298e33bc670801b01452986a9b857d039e020437085931b9634fc6778c6d0036470c9554753808a169c32686b72a6e02040e786e11aca34bc6778c5d003629846b09531254201c43a986492a12191a530c5931901169e35b9537039e02042d38a6118b235946b08cef0b263174640cd6926aa296262cc1cf2a6e169c53080450d6e02043708c590b26166c6e58d3f1bae33bc1068ca100e21d4c32491491f5e45e435d89fe98b332041118c5899031adc2bd808119ba073c37286e3041a3aec6ee8dcf19e643d430989d694c30d5c1a68c23183e30cc2c982a318760a1455885bd1585169e0e78a610b4e308c60f8c3b041e3aea2d3c5a9079e54dc2d386b70102073c3708045254231647cd8071003633846778c811ac93e6e3a9950d23cd338662e8ebb18e9316635b80811a86351c6778a5918b129862d486b72a6e02040e7859b14c201149508ce11a8633bc65092d099c316a495080452a6e166c35b81cf1f3633844248d7099c3073c670950a9f3716a40e78081194233bc424800099c3073c9464ca1839e006c9524a61aa6e166c0e78c1f1886205602888488d6f54dc2bd80810bd229847cd8ca11866196c40a86b7184d20566118c3306ae0d34181859d183e19cc61d82a3041e338235bc08119ba17a41ab834504ee073ca9b8a611f363284619865b0aba308c2be86df0dc20f3ca5b8c1f102a083c2cd85b51886200c05d86b6a96f3e6c5308ca11866196c04085e90af61b9437191710ce64a069b089e69943020466e85e906ae0d146504f9b810233742f48357068a09dc53095370afa073c2d4828f0b261664a6a8815017632f240acc27184630ec60f85d9050a20547cd4dbf8426490a530c5e9250236fc53052a598da3164a5b8c7a9b7f54dc6df828f0b3a19ca6dfc08119ba0d5c1a282772a6e4a942de8dbea98f35a41068d46a54b020466e8357068a09dc03484151b7f02ec87a4a61a50201a40408cdd04a254dca6385ad29aa298420a92a494c313b427985930b2a16642538dbf14c254ec6ae8d551ae2121c5e74a6189da13cc2538d331a7629845e7553b8086083465b4dbf89da13cc2538d691b1237bc6df8d47041a54be24389f2a9ab) (q (ReplayFast.packedGroup 6 0x1d560298c4705ff056c67e41db988e3eb48fd8dc680a70004695835709da0d341a984f31aea085c0ed805300ae016402a8ca9054235446ca8cfd062e0a0c17f87f51bf612c42468a9a83b7076c3aa8a53138a00046958d75042e0d141a98a4d05e62e9c11789ba974f1b8c1a686e106a60c6418b85951cb9293600086e3068a1b7c1a98a4c94a7000469586e30dbe0b6416f93fb1bf127163aa81db000234ac6ba8217068a1b8c36f8353138a29362b58a4d27f527160eb8dfb00020d141a982f3137608bc6a8882f86022bb23aac1db0eaa1e460008d2b0dbe0b6416f82dd1bf23cbc66a475583b6474c6ec81db0eaa0a1c6ca8001068a0d4c1798b0307de36c23b9d1d91b291d566fd80011a5635d410b834d06a61d546a88235063252523aacdd9068a0d341da8d750dc647646ca8db10eaa19841f78ab5174e2da415786790cee294c3068a5a8eab37640008d2b1aea085c1a2834d076a1b8c1a98db10cc20fbc5d389d916d219e433b81e3265e20bc17941db83b635448ec86e309da1b8427987551f6a129a3aacdc71b2a1d543b99419239e37ea3b9cdc702be33f23aac6e50dc60fcc35bcdd908bb16642b6855883b7371c0008d2b03b633f422e8d951a2a1dca22ec34d06a6075418b86d119fa07546e380011a5635d410b84ed09e637ec255848b210608d44e241db83aa00046958d75042e0d341a981db0f1a1e4487987e308ba3adc6fd83190b1e0c0435b8235138d1ade0008d2b2106121435f85471bd203ac63e445d9aea371c0ed87930f9636543aa845d1be634547d886b69a2b0fb46d847f580021b8c37089a726024a1a3aac1d51b8e13b41a6835309e60c6425387f502ca335222ec1d508b9076e0008d2b042e076c6ca85911a2a1ade0748ca883b7000469582171d6e37ec2c783010d6e076c3aa8df282f3042c0bc4c83848630741d1835b1906000c02d85e926ca09caa07c3a304860b2c0bd914302ea522c9fa801728c6503a9e0c3a127811c2e38586cea37f0d3c1a082f0940f00ec66e929f237d097e10d8255140d06c60d8825ea2f702a4a4140b1816245ea052c0a50241531e4dd832f13a146d62ba8a5a9737003c8da41a5884210dc0d28b9aa96f0b2c77b5473a12a53428b8c3910a2645c2a19c7ed18cd46068c087eca82b03741d490d4a0770ea481d538f86ca46aa9aac33723560a2480453538a3e1c3a982c3a70e290c1e29392a0858f0b1c18352ef873a4aca974c5131a714b461cc9520a5573b64a19901aa1830e7c86052a7816e09c2952c13318654a8638e8748a51b0e6c62552819c56081c1108fe8a4ff3e4410e8e3ca26f44dc10b8205271d1ec61cc87b0a4e70e84388526d86da4e127ffc25b04aa3ffa92ac2571ab91d163a286eaa48f000400282571ab1470e1ab91c29c670864101821b1c651e9e1a28357000209c226dc44b0216136c3d3524381ba4e62526ca4d05e148c61b98e7aa3ff0e546a751f999c234b285bd0b72639479e1c794f4a3b702dc0c451cb8e3a26428e1c00104e546e61cd9008a3070db412c817ca0171c741bc900a9dff058477f517986ca360a8b8c365225545ae1d08ff48efb1df43db4e9587023a528acc4b9026a51aa6d4c3ab1b51450615b93aaa23b51cc3f640a381460012875c3a11b520d049c950c7a18e34b285dc4b929ed402e1d083b49feb0dcc1da4f9b87421c847bdc37507693cde8dc83b49d7700048ed4e95816e42d273fc3830c221bca6f7c0b91ba1373e2828dbf8e4a18449904da98c760a9a6c8c3790769360639287e69a8b142c05c81889a870e140c44cf387564302677c37325f5339e1bf82f499c70b2c1ce831699c3431c29b418f818e063a66dc3992011332e1c88c38997f08c40e84cb78a02147c38d8540996714742534cab8436080c7f047638ec63fc2650c51d0951327e7fa8f8b04b639fa64ec5652a5532061d3941498f7095474a4c73a4e61e8262cd28f08c1313629184fa98870dcc9c94c3b85de09d2619c515072653225cac52503592a661bd81bd24aa42b2413c827190d2986165837b26092966a698cfe9403426466285e92999275e15a9108939b0dcc1658c8e9383031c69a4849a9ae1fb241ec76f0fb6118241bc371105b1db484c925f19ed209e85d8cc4902b1a3c08080e08f4702448e84763a01612347a6475f9d1a001412a8ffa8bbf176c2ef82a68ea715342a986208d6f0c0414281da8b5b015c93645a786de17c437544af84aa008c2128fa92282369a1acc259196d0a3e2b38255132a491a0e7d2e90905069621d8b9482ef0fe41f68ff28147087c10b8ffc8103158410d8d44800f00ec0008d2926a5000627984ed0dc61b9404081cf19ba15eca9b8001000e3664051845b25a635640bb8d9d044a06942d291710b4635e46d28eb91b5a129c32b952e834b069425781671855069669b82251af254e4921883d1b5a166c6d24177800235640038d992a6e073c14785950b3235e46d68f7b1a6d028e00080071b3254dc276834d06a613cc0518d9d051e16542cc84a70632057c0b28ce702ce32fc3fa8c2a814700040038d990102028c93b8165197d028e00095370afa073c6d480a325de3cda051c001039e54dc04093fd05b2001c6cc8da90abe028c6d2880510421a5c33e8dad0b42168c6bc8d370f463562051c59d0b3e166c6bc953902ee) (ReplayFast.packedGroup 6 0x1b8429f80eb0dae09c407481a1054e189c33581db149e29548dc8914844f1d94326827d23b216a400084f709da139427984cf01d611ec12f81bba4220fbc00241b7805e0f1a012c02500a6000410f82251a0902968b3831b03ed009611c91d9047206dc01284f309ee000427684e52422029416081bb0d62129c5d241bb84720094279800109da1b8c3708fb51a4d02960008485090e1224693941919ad009602982390582000437286e3068a13b4370835309e61584052857725821564178857d0b4616dc253880521e6089c4db8b05160206ec0f5802515c61aec669422780a6158411c82c10dc61b9405285770ab24b042d181b70626089c24387a4844f0b7465d40a580a6158411c81b70582075400086e50dc60d1427686e106a613cc17980a50ae615642be85a30b6e129c4018ba513b22eac58191490a2e07ac113831f167e121c1ca82c6814b00041a9834505e60b040528de105be2c0a052c00106a60d1417980530ac208e40db82c1055a089c3b98583235200e4402880321e645247d4831f05be31dc67a806101ea029400b42ad80020d4c1a282f305822c0a0dbc2c100a6000427b84ed09ca13cc6898561043e10e46be91a9100a43cc7c68cc32582370415692b9036e008c62b827f24aa36e221cd1d904710b0602982390582476454b8d7c85830fcc1fc91d91af108e602982c10b62014c18185a900020b0411c89d88583000402985a9046a16ac029834d06a60c5c00085a9046a0c0c27686e109e610e425582c113fe271c4fa86bb1b860fe46d645ab80aa48da21cc4ed0dc213cc36887f285831b844ed834d06a60c5c4df84ed09e612ac16089d4855b0b7c6e0422785be36320dac1b5044e28742f78a26844f17e42f88b08836b2c3451585f3164d014e0da803d00021b941ab86e3068a1b7c3aa85ab27f6014c3b2866f04e64d6c21c8787055a089c9018772844f00041ab834504e626dc4c9822707e21e1412b923b1a111e1691d8d848873000468287851846356410e89b707e248ec6aa42ad8f0e000460d82ad087230fa3c3c001042e088c60d405380a600f23adc1ab0e55014e2b680010dca1b8c02945ab80021b94371834506a60bcca4f8a4d00a7333c2ac85991b7616642ca85ab0b7e014c3ad8c268f0b000468282df1ad91dce00087731a460b84657477385be455a354c5690d51076e00081db1a0a317412d8d648eab1d540da47618ada47aa117c599045e4aba3aac0eb0ada13dc1ab8345000209c401e86e509ca1b7c65e84350d5319bc30f43138002349c16e8cd2836b00f4000834506a61aa43aa82350ee606d417880eb198e000468b8d61042e0d5c27b834509da139436f86e109e631b413890e904aa34845158a2d110a1e1c0b28157021645dc6da8ced0a7e4d745128dd70a2614cc3f690991e72159c18941b58ee61aa40008d171ac2085c0008d1701d203ac64d8c6d1b3a12bc01182551b9606d43c287611b4e10847b747558002345c6b08217068a0d4c3b98ed30ea91dce0008d1705be0b746e992c1198d1aa60008d171ac2085c1a28353047a1aa41798dd305be1d566b080011a2e07d44c9825704aa1d52354c0010dc60d1436f8353258215dc17886a88eab31b413f8dca8db3000468246b78dc61b7c2bb8b5c8b63481c1fe83ff1b31133e6b08d5907de355223dcc6d18ca0fbc630445d992a0fbc64842ff9a7e34cc1f78d36858713dc27684e509e60a0c9b442ad8002306c12b8c36844f491c6d041db8002089c0ed8d1a844f095c12a8c7083eb00041ab834504e209fc8e141db84b231520ebcbd5157e18a45e7419f844e2ac2029c4f309da129c0008357068a0d342e9866d0cde0a8c139819f00a634dc69d8d4d07da473a0cfc4f309da129c6ae82c31ab20fb45cb405380a6067c0eb82851355075e0008d1f04ae37720cfc00104060ab468980051a4e121c1f68ab280a700044cc82031a26347c6938487050a283201ec053188e075c6ec803d033e365475b82fe833f00046958561043a007c1fb91a902ce20146e390f3033d00f66fd81d71bb200f40298c47000234ac0ed8d9503ea08f486441f5800234ac623821d1aa208e4a4a41db8ac2087400f83f723522cfc1928f8283af014c6239391007a076c0eb8dfa83b7294c01e80010dca1b8c1a28353149a0bcc576830108ba354201ec1db0ee6076c37286e30d6e014c623803d05fd067e3c881ba807b160c0008d2b0ac2014c62383f7007a087400f91a902ce058440288031b8e3354879914901ea4ae40dd93571bf20b64242847b0296133c0cf812483b70bf40008d2b00a6311c10e801f069a1b841a98d5106320c5c75b8d951f5e1e3487992b902ce37e46e38791093606ec93085611bb100f60008d2b00a6311c10e801f069a1b841a9803d05fa076c0fa8d51062e051c0318d951f5e1e3487992b902ce37e46e392610f224fb46ec41f5807a00046958053188e087400f86e50dc601940fa8d950ab215b46ec83f71bc5076e1a683530632018418d403d80a6311c01e806105fd00f601e8dfb03b61b446ca41db9aa2164401e8dfb000234ac0298c47043a007c37186e102ce371c8fd8df925721e0432485b1238e33f402d849b19521b64148859b1be500f66a8803d000234ac0298c47043a007c8be878d0f2643cc3e592b91bf21d5403181db1b29)))) (q (q (ReplayFast.packedGroup 6 0x1b7c1d182432916444421c4c4986c644aa623c0b71ba130fe0af816529b2421a61bc3a3069e0b4c3a24c279ffe3a02061c0c31f4a308e30d8d0d24ee09d2610c3a72775099e0008266983f05c493545fb8aba17ea60dc34728192ac61588ab08eb300043ac4c1780024b0a607c0011a792e9e00091e08f1b13f43c644e38e32138a160c4c7058104f6292813c86a70eac1a94493801e124a5d2c39d2219277e1f789de972f1424a72442d80024a520fac42d03e900f62b7803c868b0d148e14b5d8c0e36da593c37d27bd2c16a368e9a96030d44a474ae3868e52ba559c56923c92ac61b79198952f54dc96c4a55859e4e6a529c569181d0dde1ce8376949f0e0c9714a4d8a46448c28b848e944b148c247871293b7148c4ecc3790742274a4eac2d30d19274e38e84cf2541271638c9208840f1c6c10349c38706186c8b649bf817648aa4dbc7551df20a0c7f649b38dbe50ba4d5c3ab06b526961c092a683733ac4144931c8047008c6d181b8910b0d8c88d48258fda329a348c6291b3d152e34986910a9520663b687ed08f51e1e347878690170bcc40a82f08feb068c0a547bf8a3e1efa3f9c51f2661077e35881de8f7f1c7c63747a58eda34b23cfc51522651e4e75893cf26391e4628494f08f1b147426385408f0f040484d429185220a247e447858a261bfa3bbc4bf0a651dce2868d428ecb14541b795268eb73b1c76b83051d491d5631392ab05120a1476746d788ce48a2368c6ff0ca214d22f3cf7f041e3eda271c5fd09c61c5426f84eb21960d042f344e3867a0d2486584e30bcd13d66e49118817b1b1c1ab40ab815602f400b43538c761c5a172c1e3221902761a9839f06e60ed4121914305ca1b5c0b884f506a213bca4593f505e20bd460981bd080e503c04e93830da2464c61081ab01ce0a8403084b113c6279448090bb13851d2e3a58e1902c23bf23a5c15702b6382a3a2c2a714b60a8236bc6d705ca0e7c1b983b50e8a1d2c137920c8e970e7c3a286d706a6428c121908f26fe4f6c0e480331a1a0f323a2c2430e96423c0e486d706a60e7c8a1803318263ef41b987450eb60ed23a5c6d701760b9436b826f05ee15c43a2839f0c3a039c2ef47458dae0e7c12183731d6a355c31a80e710a11b5e1a9817b073e428c1218373215a09c40e386d720b2035c9d846d786e6090c1cf8eb50dae036c1df46d790a2017486042e584860d4c1b9839f05ca43dca45835a85cb02ec17246d180be019415042e5873e090c368908f06e60d4c172835b080e4e0c0de940f039200c48a18c13076a039c15090c91ac643d420a866d26e11b460188353073e450c1218c1306e617a42ed80031d6a15cc63546b7a9c249fc10f82291c4516ee06f82a686a70dcc1a9800105e20bcc24083730b760d4c000914705e516ee1a980010b7315dc17945b785964c422d8c6db0e9516ae1c682af215d14c63b6938c8a2f092ca7444f38bf21172267c2ff0e2504f622a813d0955124e00a80132919123e36386c10ab111ee25c8c5a88c70244856445d86ca4bb41d8443fa51e118a1dfc243077d10e612190d5077f0a8485a91b504e10d5e291870e869b1db484c8c8721521ba218fc37f0de9081e28f85010e260bfc38a41df826a123a021c01f040e010c3df81de84cf099c136835a8627165424943038a3e191a180c3ef087e457c8de42ff8b36206486542df80be0f8a163c5db0b3a1562161c365057a51fa160c51d0f3d0ab628a87770a6108e636a923f0d9d089e01a8df7079a15dc37c41f58bba076e044841e83770dcc79b409b87ca154c20f408187de3c244ef405380b2209201ec02d197d00961a986e1069a0094040809b03b600f40dd805301d2305a0edceb7062e0efa04dc03d0376014c04081db01d216141818001182e1e5c04d83fd000a35646d28dad0ac2195c405409b800216a411a8353069a026a0edcd3707fa03a460f403d8376020401280530b5200f400083570dc60d3411a82a103b607d41138d2f19120a246a39283092e0bfa113c5a90dc6089c64682911ad24a0c24b84ce844f1b8c14182c32506125c22e41f580a6020418189b283b71adc1a9834d06320d5c15080010b5208d4181834505e626ec4e381db1a020b7c6a441db80020d4c1a282f300020c046b88d271bea329416f8283134906ee04080530b52000411a805301020c0c4ec40a58a261d12040c0530b520004040823d26c206ec4e9408180ae06ec0ed8053004a47641a6835303ea0294100822701d600040408d051ad235546ac82c119bd020600082ad1b12347c63a8da504720202156c001055a00142dc8c64855b000427b84ed09ca13cc156921118aa4e240748c84855b15842dc8c61055a3142160c561055b013c6a5422783b60ab20fac2ad23b24a5c10080e9000207d41138d891a3e158407591a918ea08e640290f32701089e00086570b76201411390f31a124e04a0442278002201440190f322923ec4642938101d631220fac0011a0a35a46aa8c8d0ac238948d441bb807a014c012822723b216a400084f7068a13b4272835309e6133c8e981f505e614fc075823908f61dcc50f825503750ab637286e123bd089e02991d9182d076e02991d903b6305c113423988f2135a113c0530b5200040ed823d26c227620edc03d00a600941138765096600041ab8345069a) (q (ReplayFast.packedGroup 6 0x38ba94bcf1d1c9605547ad5295841638d2947c2770aea09c2940ce5d0c3149fea10861885af114c16b91a70ab121264248776a4d700bc20a52678a46181430b8fbd091e448a930c147027e02ba8a3d1b722713dbe22687350e661a8c9ed85050a46181430b8483091e3dbc2538d8d228d17fe12385fe982b0dec60a5255a72a52e2924c5a10b2a1052582c3c50aee2c125aec70316b9491e22684a700c6475a564c391071a2b2291dc68f175948de284949696bb2d74247522b9b9a29326c4c5231b11484e2b785caa42324d44a884d912b1483601791dca41305cc9d6514988a618626e9c3631ba502be8a480af002d481e9878559039235ba8f2c24704ed26ae37082431355478603381f90a9a0f328efc27704ea00dc8bf51db9f7a304a8e1c5e12855344e8e18d12a39f469c20f4d139a262ce28e1cd132385471e0a3813f002d470e1978aeca37b0ca45a451b586522d8a8d4c329153d0a2e14591928d2b2bec5c88695170546961d686010c1a123c512866b1ba931a61c88c690fd5466631390089acf0d3c6b3519385960c8230cc6190c0e15628a4d149002d45f63668ea58d8a1562108cea5042145de4d48434a2db000497c4d1f8752347a8b3c329065e2bc226cc10d09b145768278f6302ba39428abc09b09f5453e9a48b5ca29345fc913514787b6156288ec4530d19446e00a84551fd5446625f8bf4a2230cbc59650e9897e2f2285dc32f128142a666c8c6d0c221cca849c3652969424697393252781423634a89409f7f09c413a85691f7d420e6968b209fff46fc95882f69fdb06f485682750dda42aa47fcdc911fd049e009800b024d3fa677b87ea9f9f0e6c0f58ca49f6b05bc1218cab01ee26ca5f5c4bf17d52fe6a258bf89f6318d433a4faf9b960a827d6c36122553e3616880169f0703f49d24f7f8c2e18142ac4f37a89613448064f2f86161a249e44f0986d205f211cc239069e545a76bc50f13063b4e39093268f5f14544b347418e821eba75bc76d21213a9611493d69d370dec11c4e8f865e2c82740c56307b1397637191109c571afc712c7e30f5916ee1948b58868b078c60e80e9047503061d481710c260dec1218d57253e3ad41a280c10c6a450c2dd4e2182164862703d045208e15a46a44dfba28605ec0a74df9876e13526faca7514b22eda6f9c3b709aa52f211cceb5047137a61b59526963f2c7c69688e695d322e46968ae8951704b435892ef1515378ea0287ea9bc34bbca678ba49bbb211c924480b86f606f4165880a9bb30e4415a908d1a71375e0de868a9b9703ec6e54cd3814a334c80446d1856a1b444eb4dd3856a0e348964dcb80c2053a3aec65326c503c602380c900431db484c8371190e05f46c180f100421d726e1cc8f1b61370612183a302f6424c75a834503e24c3a6ddc76b1072460c6624db98da2529a6dbd11d194d36c63bc884b19264f74358812d25dd36b61ce94b68ef70d9415a877a9ab3123c6ac4da78ed61fac41c8cf724be14d26d2c6cb25dd368e1bc943e9b43170c33c4d9d8a0a44c43784d9586f21c7437a4d8d88a64292271c63309c535566ea844d0a4e22246aa84aa9b131b2c1a94d8581ba22226bcc38123b535d62928143033535c612382451fd535b638182fe9ad304b492b4d6582be421a6b1c725246135466a893db04fe37426b0c3a7272d357631b80bc9ab3148c22683ad028637540cd94351aab12c426487969aa3143422686a3023a1324241478b875a1b2c93340d981b21e2a6a6c4811a19276628289d89a9710642ac4d49a69e172a3c3d0990eda321c3c38f389a8f1c8c3f34c9b8a3a326a3a3c2cb0e8d350e15a83b09a7f1a8c6864d3d87c20f8c2a6800b079134ee0ab908885f7168417d44dd89ba118241ec10b107a4e3269bc6cb23ad34ce2f490c48b6316c43bc4d2f8bde3312695c10b08c1349e1b991749a4716840294043860a010a655c17f2862049a2f3ccab0bcd348634e85589a3f037c0cd42119cb608447f44d1b8746078c151834f0e8d0cb619694c68373425442381b899cf0b2c6734d178c221c6498a4d1586e21f7a41fc6030ab1136625f930b107e210c26c87b30eed344e192832915f5342628086f8984f3a3c6134d0581720e14286860f227e473421a8d5309e24cec680c401096133d628985151319338664584bf19c1274e1d083790a12274a676ce4104223f3a66fc249011d335e0b28e068da31ef43d987b5108e0e4428986d108b9076606e82a480930a0c02481d899ab19f48a7480f8d1a3eac27084f1086a4b4a115c22b101d15862b0821b0b650136026921299a717a48d24ccf8416085c7104cc7890e3fe2661c51d07d132fe1bf86ac8e2b0d2c27787149977020c0114caf840a3fa210ad2811c563e2410a8fc2995313f42668540994b211c84a851b03224bcc6494c9b889a131c2554c95a192530a648c5090df1323697393250e1d322633b85db0cf132160e3905898fb0c3c184835a8013011c041800898ef0b449914ba780ca2e9a63ac54d0791265664e8257132931c61f8915c98db0e14a584c6b8ad615a43784c6584d609941854c61801e002c0a7480f805a4a8a2b2c4250aca3ea4407952298bb0e3ca794c5782e64bfca454819903234b262ac51113c531462f791d088730e8c12182a103de1b7c1c1843925fe05cca0544398706) (ReplayFast.packedGroup 6 0x212c0a2930ca17743a45f28be7106e50ca62fc32f1aaa4f7c8d293ce8e8304645bd819d0e8242145f38c5f11be2b142d5832f14d2424ea488b14828b1ac48eb81452379317e8748c670fda1db446f938d17911d0608c874121092dae0af8190905b0dc441687ec944b0dfc9a086f48e831c6473b83ad14490ab65bc843b16d509e615681331691046608c8ac481273ce433e8cf7198a025404985eb0bea1d0208ccb7b04f244b428985350fd61fdc3a88a570666046462f81b921262f9262fc5130a6a247c4c590bb120d04665bd912d0a2614d43fb8751065e295c08c82790a56456c58a8c5f14d1456e9688bdea25b04645f34c5f8c2206b461dd0a9016e30ec3b9435785ae02c208ccb7b06ae14541c781190a6a1fac84a8191025a317c1978a9f1ac22a3a08ccb7b06ae0e3c28a85350fd642543fb875114ae04642918c5f225a456c73b924d0cd629a419793fb279e02dc46f515b8a2a14d43f5909518be2d22896c5350fee1d4429587351cee2d7c4eb8b629a2f0ca45a04119958a0d5c28a85350fd642545bd8c5f0fee1d4413c852b14ae046438c8d171cee28ba08ccb7b06ae145429a87f70ea2295c1c7832f0fd6425462f8191025a046451b86cb074e4acc514411986ae2dec28a8535065e1fac84a8c5f0706374c05b87731692046458a435784f2258413c892d16f609e41ab912d123e13cc4c5512d8666262c48390bb211614d285dc3650fda42649d086e922b642ea279c38d09e50d5e5bd8279281a0e3448f8361055e422c89640bd89c61c641ab80bd287550365bd852304f214ac1c18d170256493436583a7066642ec9fa8906a8170914123841e82570ca44a640bd817a0cf409581ac823305bc1d386cb0a46493437082cb247e0464089951722fe167c0a39192a81321746968934a7eb06f488681eb23c9345e68b81aca3533bac7ef82832005375e52b8ce0943712fc472477b99fe34b450d427984f22eba279c2af09e509e65bd8279033a35543bd8ac51bae238447190930a260acc29a88790fda42649d09251065e17a43478bad1159375e1978be7162a2f948498513056614d44f48dd70fd91dee3bd8d5594d22f9452c88de99c30ca451b477b8ef62b1c44e8ce1157a35548d4477b8ef646949ef832f279f0ccc9fa477b8a561cd45ef8d110ef62f927b7c32916bd09e60ce827894af0e34a06427984f22dec7b78ab9279e2ec4a0c8a56a79f234c1c69409279d3dbe13c8b7b28162b147b7888d11c650661b082af2969503615793aaa81709e45bd8ac9158a4f3c46f94098c224fec2898be6a7f70cbc1b18535225a1fb4159876d295202449fac275162a06f44f453cf97ce144c6e94279975e06745bd8279158a237c7b7c5ab14d109e60ce8b7b279e09e4562852b071a237c5ef8363065e0ad458a83b1110a1ef408587b3179214dc2598f6e9ba7237c6e98bde84f3306436086c71a220eb40b8838327be4f3c5278f7f0de60aa428285e320fa469c1738278944b138c512860927ae344a44bc32f112d4fb619488baa79f4f7c1d6871909c64f3c73f857914494f7e1d680b3014e039c6ba4d5986f646949e78277038e072412282471ab14f5e1bf86a10de519962f986648ef7189c3bd53cfa34a09d2989d2ff04ed19961588664a58f18a45bc5295883a52fa8f0d1270ee53e260e9803700661dca6aac1450d96355275bd0991d6d00ae1ba82cb1a4e469c8bf814722fa4aca014c02d005646fc0144de586e2549a676cced04464a520fbcc3d262637940fb800b00c2478275bd2c71d6d07ee1ba852321224934365859f227607ec8f2864525de002c7c453c98c52336a979c52325e5479687e86449e8b15647bf91e49e473aa47a582831e89010e2c7804298233c4474f8f1f1e1e3044791539b8c664e6a955c65d20b526de4db92aaa7772cb48fc88f4a75b130c55a53a5937634b443f539b8742289276aceb31daa082476350fd848e43f29a3c52b268e129c09684b305594e5e8998a9e8553191c4cb82a8a72b432c3798505267d3fae291870309611bbe37786051fd54e4602d90dca713059470553838d962e92626c6e118994da625f8b50934f27f443f8c8b13d923ee47d879f134d4d8e25f89eca6c30f6c2ca84aca6bb3f3461e8414a60348bc9804fc984263f229adc56d26e14d5e291924ca69f114c217533182b63d6a997c6cd06394c9e090874a99f333e499393469d8b3b1411d5327936a08ec2ca90e2a64b09140475301a3ca191297cc05500b2495a736c5231cda4bce11d934f21c54bb61a782471d4a0c6a909c45324254b9e92584a899f3343c67c52e3a3b233e296cc3dd00cd4b0e13b928f0c394a860ab8e9e98ef0f740f4806685af04fc63b41c184ea09dc0de81c1069e45fc16b80fe83ff07fc8714cf999f2438a909c6c513a9438e11d921304653f2e5b194f713153f1629190e31a1e510a2f3c5e71f1e3f2c10490049f13153c0e84cafa942088c95045718ae23f1210fccaf0426087c7c452bb800a087c1028fda995f32bc7e1518da576129a66bd44f02ce335a7c2c54d1f09385671d815f1c29415e82b918ca5730e7c1218375218a4a3c2ef861ca0af4ac4828865720ad4ac6329865d20a543b60b990ec9f8b3f1413a52a7837a42ac856518b9a1e462c25652a38cee32243254f139e26055c7a652a18416))) (q (ReplayFast.packedGroup 6 0x154c2cf861d04f609da0ffc703089a0e842918373140a11ca0e0c5710a56069439580270742148c38b85e50eaa126c3639357036a00940ff807324e20ecc07480eb0e263c8c020866303822acc30e85dd08d60a4495041c1808209dc0e0940b08d509e61cb82788cc7188c33185a920ae35820ffc1ff0026002c99345718a56069439580270742148c38b85e50eaa126c3639357036a0dcc8538a0900e601e42b880170c464a5424781c5250e16a433145e5804e06d422685370fda426429581a50e560e842918025086e0dcc502895b0e0611ce7f584a714a639b403980eb26be436c86e8041002a20ac17a835b08e617941274a5386e60e849fa814727060b2c0f586450bc648fc0ba94850081256e013852b034a1cac1d085370fda426421b8373036a148c9ab87170d8e256c24d90a714a6282667c8a0894a74d5c29b87ed0eda01cc2b885fd29ee24b2504c1ff01da536c6ad8a530ba9256e4ad8ffa940b4b8c03990170a924f024dacf390dd221661b58858934f14dc3f8874d29ee2d7c3328a368ae306f497f92390ae24a9a4adc52326ae412417486530cae381a48ac94323f221b242fc5370fe21d343f6876d0826199448791f910a90706a458275037e0702331c5370fe21d343f6876d0cc6104c42f86670562247a42fc5ef0be62482331c5370fe21d341cb94f726ee2d7c42f86630512199a42fc5ef0be628e22fec89919fe281221bc8a323f22a446978a8c836b06940da85d30a56135c29b87ed0eda41147fd8225134d06d6013852b09ae069439583a1036a0dd421b85fd0c4a049482591f71e391d567fd852326ae1c5c8248aa3050a26d47ec45fd837a17f487e91e50a9a517430e8bac8bfb148c9ab871715464a1c0738fbe886f14ac26b8b05024a228c78e810b23f22a220dac52b09ae0694a528625024a188c823904b1e3a0b840da41f7a3f233fc50141a583ee06940ddc4c31739069601381a503ee06ec5048437156a069c5d581a10e4a14ac28983990a6640243f587ed0c4e1db433a86770c2217f44ad84d71b4616643aa80c726ee245467f885e92b740340dc895a9413009c0d38a09004e06940fb81bb0e4a14ac0d0904f09ae373c5f385370fda1db43f59001212706e48015001923233fc4314a09804e069c01381a503ee14dc3f6876d0e4a40046e78a08a00314ac26b904e9b7f53dc5af419fa75a53141cc8d4f0986067a6b2c397268d33b645f8cff1475285e97384a6834b07dc0dd81a513b5249e2de8676921b248c67f886e90af24b496889848993144c29a87ed0eda104c968890d1b6e215a209c91d19fe21a217fcad91262285c45385151b6d07de01381a7004e06ec49381a11a761c945f3837903ee141426490cb0bfa368c1ed85bd0cee189c17f84ad025a367c4b641f7804e06ec4938d3b0e4a2f9c6b2851306f243a429987ed0eda28241cc90090c4e19dc33a85c90b7a17a42fe9343000636fc20981f7073a39746ef8ebd01d907de4f481f719d93f769a090a49b7f403414482851de64db47f24d658e4a0de46e78dbf1cfe184487484e70cea19e4313879d0b7a170c804864b0d5a0e249bf91a69a7710ec5ef49278376009c69d81a113b6400c0d38927097e422c29a87eb0fda1db45f38d651596228c3f38ee99a5a2a3a6b2c1b912d9249e01381a7034206ec29b904f0fd61fb426488470eda35944938627081a19da493d009263a0cd41cc8857270a249a6b2c1a71ac9359e49588a7246247e45494d6592e2238ca7b91f9169a48c458c4d61962647e446e4d3b837634ec0134a09913a33fc5044d3b8e4a276e5ef89db15892a8e8248ffb05123b924edd2d117cd24ae55194f712611c4e8008fdd05063ba2174c92b29ee2a720ddc1bb05d210dc5ce42e9804e148c4ec81bb0e3a14ac26b8ba1209d06ee01385230e3a0e8438986c10e92166c69d85230e3a0e8438986c113b6139c3a4859b13b20de436f82a9245e153c2f194f90d5a0d6c17382e9037534ee64b93431b41349e0ab918098ef01dc63b4c658002319264bc7212735317e32f92b0974f0bac8b64ac986f6359a415c37b26110cb61d7832c8ff70e74693470b8b361c2a3dcc30928711bce1c190ce8d7f34a45d342e587460b922a1c37b281d07461018542836704049df411981ce4782013cbaf023210dc5ce8027175d051638c84e30de503ce1978b16804f04645bd8145004e4214295896d01e606cc39781d10cff0d945f241d181e60e3c5f28ac517ce13cc64b935514d24e8487480b70bd232646e882750cf20ef42e481d083672f9456284f314d202dc0d98dd10c5b0cbc58a41b3871e43a4a3594f7065e04b45a48d61162903ce0798be511be20dc3bc8d6481e70e3c28a853328d61fb43b68d3b11bd009e5628b7b0232051462f8ac9210a424c85d8be7004e0d8453440278dba12144b68a6902da4d54194824114ae43a43da87b91aa2425442387ab162a421c758931d297203cc33f813102ba0564064862d0c561afc41587fb0e7a06cc04b8026a17714ac05b90a90ffe1dca849cac917ce237c1b185ab14d225b49aa832f212643a262fc1190a564a242869085017a138c38c86371cee289468946f386fe28949a084e10de618249a1848f21491d061b2836311a905165d7819d0e8204645bd908518be237c29290bb09922f945f388370a26) (q (ReplayFast.packedGroup 6 0x69c14881a112da237c1cc8513106e212c3bc86fd0dfe4f748998b490d62161c315812d02b24bbc0708b150d2619f47128cd48523144c29987ed106e237a13cc4bf14dd07fe56d87e9142507ee4c787e91245024e2898970805b009c0d3802d0126069401381a1130a262c43585ef211634520fbcd2f10d506d648a83771b062612051ca8d1a5a2282016c02d0126069401385150a6a1fb484c80a2833f11ac28a818b22660ba4697889881472b0c5638d2f034e2272016c093004e00b428a85350fd642541cb9459018e0644096819f036a12cc5f390e90a460e8422691d71f8a028c8f691a8836b12cc5f390e90a4634da016c027034a00b404981b504f10706a7b8b4a837753dc51741b593b6145429a87eb212a0e5c0c8812d28b24d5c365862725de06d40dd8a67143e37a453541bb8d964d5c06383a106ea0c7418d859f03f60b449808c7725fd06d63f8874d0fda42643f4866517c1067e37d89da8127009c0d2802d0ae206ec28a85350fd642540498add0e4239dc0da4093812612cc0dd85150a6a1fac423909527ba324c09686b1095a067c0dac515272d067e0d387eb108e42549ee812d263a189c3f6876d114633fc0cf8677081645720cfc39d108e324c358909527ba04b41cd83b3194a30f40da8a12812706ec0cf8add034e1c8473b8092833f06ec23985150a6a1fac4238c930d6242549ee812d1d62031c1cd81bb0fda4bbc0d3876d114607041b88cf7033e1a2c6698091007a03b20ddc1bb0a2a14d43f59095072e2daa0ddc39728b2031c0dd85230e42318c64b91a91cee170c6468ab30cf106ee5f385150a6a1fac84a8397032204b4a2c884704f2324c98e839d0d620a340d392ef067500b60dd81ff004e00b40d281f70a6e06840d3892d01270a441b981a108d6024c9c98d668523179414884c88bcb069c4518f9b033d0a460c58291125514de0fb8537004d16be3068e668a6f09e42b841f78a6e1fb40ff8027034a48c40d381f7034225b473b8be70a6e424c3f541ff837607fa264c1a1125907fe01381a5005a07fc2648571834225b2264c721031609e4495827908e711ac0d380938a6e1fac84a93dd1d62011c1cd90091872161c3f690990eda53dc097809311310a460d3829088d753dc55042918a6e1fac84a93dd1d62011c1cd90091872161c3f690990eda228c0978093038107fe013802d0e4206840ff84b3275a53142898399186a14d435887eb05220b86261895c852342541cc93dd025a12b48ec8ca483ff009c0d385370fda009c0d281ff05220dcc170429183420a421bbc37110b10a4649c91f910c507fe0ff85370fda1fac013802d0e42069414893bb0a6e1fac3f68291072e5164423839d263a0a3419dc6dd02da1ecc3f58ef7058a0cec5f2837106d622b2148c39d0e420dcc14841b586360c741a782d105a607ac0f481b485c31db40d0900112de3adc431429185963bdc4718c8f17d107fe01381a1005a1c840d38add125a14dc3f687eb004e0e740d28ef7059607de451819f038243d434541c1a3f22a420dad30f2625067e29b87ed0eda07da016c027005a06840da84b317424eb40cf844d0a460e843a48e771f8a07046b48797235106d601381ff0a4600b43a486270742069c0da81a503420ed429b87ed21320dcc1ba8437134e217a0ffc027034a00b40d381a103fe06d429b87eb0522400c0dc8be6852314dc3f690990eda10dca7b83730bfa226475b8aa083ff14dc3f6909910ae21bc4c78d2f131106d629b87ed0eda1fac013839d1cee39ec1bb9231067e0dd40d081691dee4eea0b4c4c9121900b60d280270a561cac01684b3174205a4a3281b5212207fc09681a1038107fe29191d724ae405c65741b5889a148c3659357248e06d20b4c02d034a05a20e0c4c312ba30cc59f41698a561cac29184b31742009c9d681690e06491c22681b58a92129a0b4c44d0e560e849ab8fc525e603a4051c71305223b441428ec8805b009c0d380270342028c0b481b5034a009c295872b089a070484885d30a6e07fc95d8caf005a472403f80591fd507fe3f6909910f227ac69789e6838314ac39587030c4e14dc3f69099074207fc21b81c10a4607ec61e8d6510bd070629b87ed21320c7413d8319025a051c09f833f2912217c0e092ff04e232bca03827683ff0e849c192b30b3e44ea0e0c90910a634bc48240a38a560694395802702d24d5c84885d30a6e1fb43b680a3274a44dc7e6940720ae2f7a051c1c10a56069439580270742148c38b86c70d8205a49ab90910ba606d429b87ed213200941b98755235e126c17080e901d63c8c051807f002207fc128841302ae3042209d48b21ee473c23541ff8a6e1fb43b6862320ae36fc20940a3805200b405181fe85c3429c0128caf03fe0b84073948b08e60d3ca058e7308d64e9a239d48b04e22e9c3a542e181da019c97f41ff8c46415c4ce87e913f5072e352811f0395070629581a50e56009c0b493572122174c29b87eb212a0ba447d81c11ffa082c7ed41c18b5e2ad20b4c0270342009c0da844d0a56069439580250bca07040ff84730a561cac38185370fde1da43f690990742148c5028feb1aca04b4736891500d226d40b482e1128111ce01380250a56069439581b5038207fc38186270bca11342918a051fd635940a3813f10be0dd497f93010a9a) (ReplayFast.packedGroup 6 0x9c4c181310e8626323b8ceb70fd91d0e013898302621cfe56e8c030a970e5c8ac41318262152c23d897e8a971fb43b68d2d05b7262c50089408263294c1cd91590dba05ac5688b87180228bc2f2837110961de43f68db119264c749ee81930a662c8484185870c5604bc09880c9051a05740ac87710eea1eac070884505b6152c92f873f0e85294e1cd91590a6a1fb4517c76d2106280460047698f6a36ec9d5418984920d0428381890ed2036c86b4a1d8a2a0e3c61f85331a4e51aa504cd1716dd24de4308d2d126d009e0138bae940b234c6968b0a834b069444542618be60aec13049fb8be62e3a4edcd2f15f926d60e1823c8237470c08d841e8c43177431040bd80fa03b2013c0bd004e26d406e9399237926e61948b64936b02f44d3c1a116f509861b090af067209824d2c39129e926760f18c1d054a092c13d86cd0c81063e0f19333063204b40c78c1a931f211c84a93dd0f2604b48fe495d874645d2493c639124d18761c080b7216a18741c08243016e4a3a4adc243134902f605e896c9257189c99641bb91f20b940dd492385ca242242cc3a302de0e0412180b7216a4a3c72e930f0c6a47ba3a4c391131906ee197890e8237092c1514115823604540d8c0d701b6005a05ec1bb0a2a02f40d88749194e1d565af832916f11d2605e8755036214543f5909522662d7c3fb8751037621648f38a370fda426428a87eb212a44cc5af9179004e14ac1c08243016e269485a800116c61434689874926fa42a247dc0db11330794152485f90be035c06d945090bf0a949a281e528a121660dd81b10ccb14543f5909522662ce20d8c0bd036219923b2c2b7137106c601387550a2a1d941c787eb212a064c0638825210e04b41d180bd02de06ec29581b10dbe0e1442c82cb242e0d6c42f87330d964d5c14b919290b3009c3aa80bd0fd61d9428a838f212a064c06388250fee1d441978a2929ea2c92415c1e3240a30720d8c515071e1fac84a8193018e20943f690990a561cd473b94051055025e0d880970011215e42b885890bf143498a8753144921661c286df074605bc05b817b1f6a1dca42bc3a302de090c21c89b31932035c06d8f8c8dfb0e0412180b71932269485a928f259a18742ed9426817b1d540dd80270a561d9437e88570c7602f242bd1bd0a2a215c299832f162a3544874485787460e14286838f0a2a05bc3f59095280a421c0c9812d018e444416592170fde0a9419086390d8a4d0ca4b47ef8dbe05bc1c283a305960d6c124921703e207bc9a0912725f51bf63b280270dfa36248de46fd804e06ec3aa87650fde14ac39785150dfa14cc2598d1321d2374408e80eb1e551bf63f785150fd6425437e47ef8fde2f9a415cc0b0fd22a0a412c3a302de0e0412180b71d2a397494787448fdf14540b794050f6a1fac41c832f0eee20941c08dc10fde2c6a412c38f104a1d1c4f4914114d1209659587e914511fbe0b7838104863a54a148dc1194626923b4c3a3054a4d140f790d68ecb06ec5bd43578746141c84a8847283e1e4c1a0824903de435c1ab81888eab06ec944474b99fe29f23a4c3830756090c8a1874909ce000ca4585e90166423c37c8c1303921a6c6e647498756090c933929f211e02cc0e491da8e270d8442a46afa98e0cc435741bb834e06ea37fc4bf1635132625f8bf288d71fac3f690950eda44cc676433b9a5a33fc51441bb837625b2174c39f06ea090c04e898b0872035c06d8c5713660b4400b92ff04e206fc4a08331120d06ee264846b03760ba419d88f3292623d2349c147027e1d2a19dc8ef117610ec95242e98376145426480270cca1fac84a9133280a22d20ddc4c908d6009c349833b0e261bfc28a82e90e92148c4ec8cff04f206ea389c5150dfe524c389474ba7ca005a389ca831b6e302237fc515150236dc603433b804e1bfc389833b02664214619433b96ca1c7419d47498a2a1dac3b690950fda44cc6538b5e8e27009c389809d16551c4e28a8d2d0eda209460346ff84860dd41cf809d0dfe524c21c80d701b6315c4d982d1002e4bfc13881bf16320cc44ff46ff8a2a301c59590c7194d1a4e28a839f0cca1fac3f69095108e507c3b6913327ba324c1218d2d19fe04b43588a1f25de28ba332c515194e2f7a264c8df099225b2331cd2d19fe243a311c5130c461fb43b68d2d013a2502264c02709922f9c013846b0992198c28a8693212a199437ed13316911bce39293f88d271dac67f8a688ccb501401346638a2a0e7c12186230fd6507c3f6876d1a5a198c04e852c8cc7198c04e8b2e8cc710e407386f28c471ddc5e48dcf17c917961b88da68ae334b467f8a2c8a5b1fac3f690950eda44cc6968af088d7009c296846b0ae21794477886b0eca22422f2ca590a6e145448f45718dc20dd4121908b210a14d43f587ed212a42e4477886b0bde37a48998003115e1fec45d453794b20dc4a938a7c8a5b009c23584c98a463b4a235c6e7004e11ac6aa4473887625aa235c8df17ce500c4b6440ba412005a1d9c43b11b90cee1d08f7a85d32d941748a8284c333fc04c826085d34fc489942918eda49b20d2cd2d143900b65438d2d1135009e5d78ac5004e34ec0164027805a06940138be5052206840d382e90a5a237c41b877917ce25b439091331cee2d22174c8df106e1fb484585328523)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c2f584b9145e319c3f588470926227c0b7817b033a2614974892c913f17ac25c8c670fda1fac42383af113e4ba425c86df0a561ccc3f384d11b8a05ec451846b1595227e25c8c670fda0ebc43ac52b0e6623bc3f3846b17e1124e517849310a306744b644938c22524425c8c670fda332c3588493066621fc23589ec8bd717ac36f889f10a20ccc43a82cb0dbe0dec6418ad090a30b2c289833310a2213c3d98ca717d627cc3518d24913f1b7c1c88c6720121fac313884710a20ccc43a942715a121d62a189ae90a34ba45fd45eb875e14aca48861117f2332c3588c3b09260ccc4fa4493837a48e460a8c4f016644e495943a582d2025c0138bd1074a12e466586bb145e124c63387ed21320ccc5b180b724a21a3c953819d11f9124e19984b918ce1fb466586bb16c642641b292510dd61a3c2f48bad299a21d21d2cbd10972319c3f6909919961ac451783a5016e124c2f5473f833a24ba39cc33313d517ae0ce898a89270dec1b292510dd61a3c2f492fb092609dc8ef834904f6018495943a58596319c3f6876d06f60ccc1d289eb037a0bc4080908911c10e961658c670fda42641b292510dd61a3c2f48d25299a21e20b4c097004e17ac1978e8f02d212e41c88ccb0d7640243138c670fee1d441c88b2515da10ec96894f506662a3c5149427137505a625c8ccb0d7628bc63387ed0eda2bb44a0816906760674457416992820e9463387ed0eda332c35883830c221ce4457836302fa0cb404881688bd7025c0138e8f065e28bc2f58739833a25022f5c32f162e12e4633832f0fda426466586b90d66144c1b280a50dd217ac2fa8739103e1a5c42488ac8e4b06744c04571971a2bec5eb8b908a5f10946ff452da5de2e945cd806123364efa235c7d909720bfe2258d2a85731a8c67342ab83e243020b4c27704ea0d3c12281bf276e0c6a098ca0d19fe227a04bc169012e069c5c9409782d204c401382ff012e0674289846b087607ec25c8a2f0a5e251c9b387ea83f7254c9528b34812f0bfc0b48131004e067423581fb0876144c4a9839b224a329c96894591a9e1ac43f587ed154e031c31390950f32439c9ee8a41025a04bc2f982ab139e0ae47ca809715ed11ae4aa8a2f17090bfe0d3816885d31fa4569416982621c945c9802711ea06844c18851097214cc3f6876d02d20ba417f809d08d6243217fc7ed0eda34b4296894485d3068439f41699306214425c85330fda1db46968cff213205a413e82ff1a5e24441bc82e90ae224348ac8335270a42844c48a7285d312e429987eb212a10e44e082e885ff2ca404e8a7e82d3260c42884b90a661fb43b688b90876246c17f854b02d1246e4c18851097214cc3f69099117234bc3b68d2d19fe0dd448d8931152624448ac8335270a42845668989820224a635192fa9237152c4c648b99312152c56c485193062ffc4768ca71b6e1fb453b876d1a5a2c8c04e873e8e4b04c4013852b0a261c940d68851097214cc3f5884718fe2ccc4618513097214cc3f690990eda33fc69688b901ba23146978a3f08722e42462caf9148a0dec21c90b9171d22e65bc843b25a22a92428c513170a231421d8ca725a236dc3f68aa7148242641d480dd1a5e43545c48627087247fc59a472583421c94517896c8e4b0684289872511ce219c21d8ca725a21fac44f90952266501445c47258342144c3928851252610ec65392d11b6e1fac84a8ad112fe31048998a328e4b068428989291512329c6db87ed1bc6246c3b6809d0e492a260d0851312fa378c4e6d2930a6524a628989cd0876329c96887eb0fda24a484a876d224a4f746968a8a939b25f456792930a2614cca4494250fda04b4358876d25de2c7a49ed3b31bf524465978adf013a2a121bbc3771b0517964888133226630cc84a843b17fa1794473485192fe14cc3f58847073653dc9bb931d16ae22e4063862708764b446db8a9b10a228ca488cb5b16ae379445c474390ce1c96696893c8de731fc4a6466396fa1fa451f462380ea03b2098c131033a009c09881a7170e07ec5c9411992ba1fbc12482a501b604620fdca2f12ad04c60138131119206843a188f4826304c401381fb0c462e2ca2385330fda1db469680dd075205c4a3b824321aa2bec6ab837b1d6a18d2311c1a103f704c429581ad004e260c543847b0c461bcc3f6876d19fe426433181fb0ae22a144e6846a8cc70dd485c8be88c4711ec3f6876d19fe1fac4238a2f18fe188c488866305960dcc9188c8f0e4a2482311c3752172188a543c02717a11bce1bc86f294a728bc63f885a945f0e6c8ac48a786f63adc5be4131804e229c0138131134e28bc4c1873f150e14ac5ac897f170e44cca7b877917f21db46c09082945f1cfc517847b0fd61fb484a876d251a34b44ab8d63128128be5c3839d0e4a3642098c0270262229e529882d914623a42a5886a8263009c09888a7145e144c41685350fd6211c5448c7f03422ce2544c1a1170d229e4c188a70e7f1cfc4c648a7914e2a1e23d87eb212a211c63f928d1299229e5ac897f180244cc84a85e48263009c0988a8714a6229a543ca8708f61fb43b68cff067651dc4e68a80950f37d46004131934e04c2529c1a1119128be0d08b92905b0684a238b91105a14ca098c0270262229e3a188ed114e152c437474390d60e6c8ac88e88263) (ReplayFast.packedGroup 6 0x69c0138b8683ef035401381f703422dd428884b90a661fb43b6877b1152144425c85330fda1db424941f78a5606b406a8097201635520daca6517a6296446c419f851610da06ac1b506be067c06a819d004e02dc6e89453012e0ddc0fb85110a6619944ab437796ea07ec1bb94f712ad03560da835f033e025c94483ad02e21b8401380d5055b090c06e893d1111035601394470876025c944837b21a216ec5c385e5037a17ac23981bd0a4e0eb41bd86e1004e14ac44480d501ce0ab485692391eb63d8c1a786ed09a2104c17c45eb826e2cca2f2cb39065627422ddd289012e009c21d852b0e6a30646888557132d10ee04b9289004e2dd428884b90a661fb416d843a88e74b54119443b914e230a16dc7191cfe138c60c8d110b364d020fdc6e10756450c121837b1b524b9406b8c5725fe4deca2f41f783f610ec5c2419f834e068404e809720160b6c25c85110a661fb484c8473033e3f2c0fb8bde88e711cc04b42db8342025c013847320160b6c4bf447386f64e4a1afc1b506be344a1bbca950a96251a1afc1b506ee069c23980972016025c0d080270b76144425c85330fda1db43f5909506be4564a7b8d35066a031c95c809102fa2d7ca9388bc88e7025c01385bb03421ebc0d384730fd61fb484a876d15d244cc3a145bb84860dd41d086e10c761c8467987150e223cbc4d54377834e06d404b900b004e025c5e88f9b033e06841afc4b90a2214cc3f690990eda0d7c21d83771229067e25c85110a661fb484c87eb212a152c0cf4473994e273216dc5150bc906d604b86e10a5606d416582db013a05ec60f816f03590b6e16d8b7a874b0b2c1d383a4851706f414544378dc20dec6c78245074e0b2c0b891a7023e0be434e86a51ce6372431b8dd4823f047c08b93b701b22222145c6e106f6363c12283a7059605c48d381c9038e37249db8dd5051622221d2cd2526821b240f5910c85b7069c0da8a87012e009c8058c4303420e9441684b90a2214cc3f682d905b50e9625c85110a661fb48ac854b066a0e94452952711410e961bd8eb715b506d621b81b5034e0e9428884b90a661fac84a885910ae209437e80c701ba34d490843a5804e2bdc42c885717121bf426c8b80836b10dc04b8027036a2dd425c85110a661fb43b687eb212a0e9406380dd1a6a50221d2d0990eda090c12884391b520e9445489db118906d621b802717a2068404b900b0972144429987ed21321fac84a824306ea4e4c1d381b51a6a031c15092b903de4bfc62b82d1135506d623981b4886f009c21b81a717a20674231446b8a96255a21bca87086e11aa249cd2d119111ae28884b90a661fb43b688c91a5a2bea21bc1a10a2212e429987ed21321db404b8027201611ac1ba84b92726028c2a581b5087624fa051c0a3087610da235cd2d1059118e4ab854b15590e9669688c717ae232a1afc8691a5a24fa164c24912b904661b0835f1459025e1648119012e009c6018511097214cc3f5909529a206744c642e9859606f417893351a490b2608c88f50232025c01382c91806144425c85330fda1db408c8cff15050b264dc91111806144425c833311ea14cc3f6876d05960dec844810105e206f44ff41bb85d2284a0b4c2e5120d046604b81190972332c35d8a2f074a05a40dd82c9033a2532164c169012e0e9408c81bb0972319c3fb87510fda426466586b1145e0e441648a5727561fa415b846308d60e8c3f7910c88d7067449644638e7e0b940ce8908859305a404b83a5023206ec517819d123d06ee25c8c670fda1db466586bb0376338467f88ba85030d3c1a082f4837712e463387f70ea21fb43b68ccb0d620e4414081bb14ae53d49d58cff11420adc172887c83770b242318513112606eca938a6a88c712e463387eb108e4ba453e42818972319c3fb87510fda1db41c88ccb0d620a0452b93ab19fe0adc43f82e511450a063268281059206ee16584b918ce1fdc3a883912012189c3f68ccb0d6228bc16c889307620ccc15f87a11042118c17281bb10e2268481d8341191d118e44984b918ce1fb484c8ccb0d66285444192510dd611ac2fa869685d30b944cf428185020b261bf84b918ce1fb43b6889108d642244c48a6e85030e4425c90090c56319c3fb87510fda42643b687eb19961aec35c86b305b21b7444983b10502224c535888d0dd605ac84485f50f56040c098c2c90f5904661d28097004e16ec0b48097004e04c41be852b02321edc3de90990f66319c53a87e918022fe408e8928823304c416583910a56118c08c8ad114ea4eac15b815f09261ac4a5c91b1109642643f4872527522fe208cc37d02de0e44804862705d21b7c08c8ad085d3319c3f6909919961ac41c882e905ca21449d587e9056e27da174c2e9141904c62f588750f6a1edc423876d297204c43588333092521d643a8ad111d20ccc0b2849321121ac492a48758722332c63386b10fda1db409882e510ea223c8a0887a90eb33fc428c333133517ae23187bd0f66319c47485ab1ddd124e17289f488c7295c53243a582d2025c01383a5092616ec51788510b7612e466586bb18ce1fb43b687eb108e0e448048627145e17ac1998a9f048640ec52988fd06c6118c0be45eb8972332c35d8c670fda17ac3f58847075e4ba443a45eba92222ec2358b5089270e9436f8169012e)) (q (ReplayFast.packedGroup 6 0x12e45a094f712c100b60d2819d0059025e38c84e3144a153404b41a5806625840198027034a2edc8ac838f16dd06960d3802d867200cc01381a5005a108c4698bb708f61fb43b6830721124e3408082b8860f0c1c5b7435f8d8637249a193d6860f1b841bf8d8f0e3a0c1c60c85e30d9237249a093d70aea42aa016c1a50a5600b40d683390e3a48c2016c1a5067200cc01688ab065e23041bc871d1cf5025e31b84f4805b00cc013802d012e11ec3f587ed212a1db469683b2812f2db450e895e805b069419c83a70dc200cc013871d06f2025c5db847b0fd61fb484a876d126e34b48ac854b1a6a0cd401680c7270a2c1c4ec850509de365499086990d3e10e461b87531e09025e0d283390066009c04b8961176e11ec2a587ed0eda00b20d2c03311a6009c0198339176e11ec2098423034a2f043f6835f0fda426452f87c1177906960198bc108460ce42098027006606945db847b0fee1d443f6835f086e297c52b80a3157110de0198b6e8847009c0198bb708f61fb43b68a048827069494443b395e6534449b41a58342009c0198339176e11ec3f69099034a0b2c1d9841311aa21842d3854b1116027444d441385960dcc23d87ed0066323c5e043b386e611ec3f683b3191e2344430872127f2152c44d43b3977e258c39093f90a962aea0d2c02700660ce45db847b0fda42643b687eb212a24dc8ac854b1a6a0cd401680c721d60ecc2098d2d02fa2c3404885a70dd634cc0d244138066234a1d9c8d31a5a2c221d2c4b9072a1aec61c43778a0a1a8c9f4433b8a261dac3b68775108e1fb4422931d280214d219cc02700660cec5dc833908f61fac84a837716e253440ce896486ef069c19c433b867200cc5438a2f033a258219cc03311a6009c019833906762edc23d87ed0eda42240808329271a28145a082b985722eca19dc8d3176e2f0c3a0847b06521fb43b68d2d271a426425c83911996402419986b30d720ddc5e08b4113ba0cec37482cb22de297a1bbcb0d014a1ba42ec8e8086770e44289912b18ce02943f6876d23050ce6019833903422dba19cca8700662f0c517896085ff00c47f141b5836a05e421184dc836b1dac0da876e855b0c9459a41f79a2218cc8f98c19075a05c437086810d1239fc1ad824f1bbe07da04bc3791da6137c04b41b58fb605ac26d40d5832a03b2019c033033a03540138bd10a2212e429987eb212a53444b6409789c61c6447f8609219500ce15681b50066035404b802711d20ca420988bb0a2212e429987ed0fee1d444488a5705fe0ecc45187f10e9a1e6419d85f329ea0aec19986670672097443f85a9035e4f1219dc511097214cc3fb87511122295c47782ffa7e6228a156c0d5006606d4013809717a211ec3f6876d0fee1d44156908902020ca49c68d2d19fe104c17f8333271a33fc19d8a6f19c2267c06e8c810fcd0bfe2fe8a030572282a156d08902024e3467f8dd706760ae453741ffa74e37220dac8df01aa00cc013809706ee06d415684b90a2214cc3f6876d19fe0bfc0ff40a38a4e028a17fc52719c22a0429b80a381ba18ec1a980a3111107fe25c85110a661fb484c81fe855b12e4288819f8a661fdc3a88a5714d1028e15293391e1500ce013809701aa028c5e883af033e10dc199837700660bfc15688a285ff12e428885330fda1f6417f82ad0a661fb43b6908902020ca454f83ad02e20e0c165828b234e0be41d286a3135900ce1bb8171004e025c06a80a3075e067c5e88437070610ec44b8243135600cc06e80df875a3ebc444403382e20e0c4d582430a4e0eb472e82d1243e3dfc85a82730066347c06f8c1a8877025c1bb852702e2009c06a80a317a212e42888533075e067c21b87ed0fb21db41c186e105fe34b4a548329012210ec4d5846315ce14148f480dd149e42d44448ded0ddd118e12183ad02e20e0c72e90b5243e3dfa21bc511210a374a156c3ad02e21b84156419f8a56067a16dc6370ab1067e38c8e7f0c22138c1c181ad05b630649ca86810ab215ac33c40a3833e009c04b80d517ca0ebc295873517a2144425c85330fda42643b686e106ca0ca4a93841302e20eb46888c190b3610dc05182431d36144425c85330fda0d94a93876d11de34b459240a3932e028c54e824706f6363a1bbc41301a9067e013809701aa2f440cf846306ee144425c85330fd64254a68898a88c7067c04b802701aa2f441bb8511097214cc3f5909529a221ac28884b90a661fb43f5909529a21db485c8d2d06f625020cfc027012e03545e8841308c623cc28884b90a660cbc3f687d905fe2fcc595819f2369118e01380d517a210dc4518511097214cc3f68a010972144421dc5330fda1db477444378a2212e429987ed21324e842f492510d1e0ccc1978437115e2eb443f44378a2212e4299838d0fda42649d085e9106e4fea209c3af25110dde31d941486bf0a2c34541f79bda22220c7c9970c8a167c5d240d596f6025c0c780d503ee069c6aa41f78e3a45aa0c7c1f7033a025c0fb81a706be0ddc4ab84631a262bec28884b90a661fac84a8d35018e0eac28683850662531c0f182a51ada063a1bbc37706be07dc0d38511097214cc3f690990ae10dde1af81f7034e025c1bb8719070a1434865860909c6118c47f8d1286ef0d7c06a81f7034e144425c85330fda4264331435f83ee) (q (ReplayFast.packedGroup 6 0x3fc66244f7838a51f2271c52b09ae2e84806418f831e178c3fd443ba5d223ba1d6c4f71e750ace9368a8485530edc5b44097812e269a145c4bf0986298c1db8a4a84731c6460c85090f22138c30786810d5a31ac33c41c78c8a16742534143855e44aa04bc097162904f61bf87da812f025c56240ff8122040434785e91be610d206ac6132a3e470433c82470b26192a04bc0ff005a035409e8097033a0e3405d8d0d0c361a8c91c814328961acc0e38c49066621fa0e3c2b5056627e20a1cd0d0176186c91c81c70d420dfc9d780970a4e0eb45ae81431ba9071e05d8c22828702ec30d837f1ade071c4e19301048a16740a1413d805a03540ce949b012e04f41c68239056a0ec43de87b308f62f4211cc3af19d24a4ca248bfa827b03540ce80970a4e1b840b8878b11be04f45e493db089a10ba06ac02d08760dec06a83ad0dc20ebc0b8852b0e6a344460c859b047234440ce8527075a1b840b8878b05164fb41c68f6f056a2214085832916a10a2e87f8419055104f61c6810b110a0ca415782b5146903661dd80d881ab10ec016819d0a4e0eb405d8613137e48e4273828b027a1acc22180d528964fb429991b5096328043f640d580260edc853807f01a904f61bd91c1048a184c27380bb0b5e17fc4df8527075a35642478d75257a050c06c8401027910ee01687f1071a12c4359843b2896312429982af0fda2a04368d4d714dd10ee279843a8d6714445e8443b8a060e34624853308760abc15987ed05962a044cf9099274249bc2f4860d0c2304ec85344f3876e51e2258c78b237910ee1c68c49055e338207fc43b01fe12c41d7852b0e66264401640ff8962184407f802d01760ccc91c89fe81ff0e34016861109ce52441bf80bb0a1234348e085af24724734611869b26fe10d41a482470796481c27880ff0b7a512c27944b18fde2054368838d075e14ac53682af0d6612c240ac6d1005a0e343078a8327b60abc25847ef8fde20540ce85132936376447748158fde144c1b18dd9071a299c157888502ca31223f7c7ef0fe3067446f47ef8a2600b430793db071a29a487482af18911b460ce88f4887710ec5f344b1910a042c5e6444381b203b4965819a828735d40a184b108aa036221dc4430876067401688f30da223bc1bd83af0a56184c8e08739848e1fbc32585930e5e19e221dc02d08861ce41c6843b0a260d8c6ec8bde88770dec1d7852b0fde189c21d87848fdf1cbca8f4739805a02ec3f7861324721ce23f7c51306c637645f044f3a3323ae2221c19d11261fbc22184f314da3764533444397ce295c3da884725d2110c5f047ef94d22f9c326844317c91fa6804878502ca537a3edc6a30fce44fc39947bba48a52a2279c51314d9110e27984428f5b184c9314443871a295c15787b50f7a427c22e88470f66158c28994b918ce14d43bb867d09861a5c22188228f431ddc587477ba7fa26fa3b7d1451ded064e36486c3269a1d12078c38f22121ed43db9095032603c40c8474d8bd2452a3a2d10f0782352a0a9c00f0016054a3a1c05b220e03923a0ce4d28e20fcc721473f80720f22183c00d060d1c9603d8075002d1c5638a816502ce384238acf2902c2395a388c0f522e51c1638285090e2226fc0de861b0706470412280bb216a34346a681272582038c05e47119af206b2382c0c3035903fe0b889b301fe09140a140ff81fe03640cd44e78166376a0f6c1a7070606f47f68fff0166139c16681ec89cf3fb40de8d25257e1a6c35082470ab203ac8fa92fc83db048c9ed86a31fda349497f82cf00e63dfc0f692fc899f139c27784cf0e2906960058120812f1c6404b837f1a22051431b81a48ce30dfc91244e38c1e1c6427189c51b3a0cf431b87110b2a19c2380c0d726891bf6904917a8a1b0e6c84a88471d624f74063812d26721c04286460da2f61a2a2b8c37f275e1a8c9ed8b970c1a03742b8460da70e52cc6e6457186fe18321bcd23105960de435193db19de4f8c9c380f5278615c415246bb826a367a35cc50905ca17d430494ba8d671ccc3f346a58786517a304c37f07561a84304469f8a4e180c30a85f52a3630646e686ed223d1a2e21a83c30836005a332c6650c061854915848f0ccf1a6c6c646658a1252ec6d592370d4218fc52646098d3618246e6910d0a2e07c49a04663832242543da94f48c570e3c2fe460d972e0eac36f8517054e0a941a7835503ce3c14a1f9131089e3eac6488705085d18262848d6d0a2e37222fec76d0f6e53d22fac6030c2a37222f9c615246d09761208a570f760972286c3a310550c86927832086bf0e1428693171f110d1e1a38151869e0b3c3a241458e3235740a2409789c61c6404b81510d920d7a2f5c5ef057a11722f2c6ed274516ee6ee898e8aeb18a415a901a83930e0c1218273216a0eac37091430392304c31f863d1f7a139ca4b457181ae005a29bc38f1a85081e1bf82068a0b13f424144f58c1a19e21a6c371069913769b7867489b74f8c07c4493837a42b49538815237d06e61c8876b0eda06e48c744739b9231e2231c69b26850c3618683e088773adc4254437a6fe4fda211c1f501d9104e1c186170ad61be21d9c3630a363762186c2df0b3a476415243078016038a15cc12d193507de1868f0c834b30640fb86d4805b00b40198a090342009c019802d176e) (ReplayFast.packedGroup 6 0x30a06ac37d1a89030e2a580c308d612e40168511022637bc23d87ed0fee1db484c87510666035430981ed0fe2494491d885283db24243dd886c8227030c23584b9005a144423d87ed0fee1db43ec87510666035408981ed12f21fc443241ed86f64e34429832905d2216a089c7ad1f4a240c080941681ab208423540c3805a14ac382854b08d612e42888713005a0dfc89f86a3090a14ac089402780422b1404b8027018611ac06a854b0972144423d87f70ea207b443484b1130d07b61c682b513ae312443640d5988e152c1bd847b0fda1fdc3ec8751066603544ba890506520ba45af40d586660dec4eb832912f22424174894e8187009c04b852b035a030c0164027812e14ac01381ac8067244c4a8926d10b9009e04b8021158a009c010854b1589009e24287ef0a2200cca258957004e247a019cdef0059009e1c68fac8043009c04b80d50042310c4c187db006600b40d381ec8067069c3ed898110ce00b4424803283db139c1ce403392e614ac27380ff22990086562809701aa009c162803303da25fc0108bb517fa069c47384e70a2a0dcc3b8402183da25fc01682b309ce00845e941ed805a472c0f681d70876336c5ff443b805a472c0f693c917a900ce2108032858b025c56280d5004e25fc01682b3087629941b984bd058a2fac26183b717450b165e9836d04820e5c0b686db0f8220e442088430f561e6c3a782c515624cdc85044bd897a2f3a273c52b09e62fe225ec5150a661fb484c85a717a510ee53282b3179e0ac421d82b106da090428a816d0a56300c97493c90f62212c5fc82c50f321f9c33893da887714ac38e87e71e6d0ace0d388d880572fdc15988f6804f03543568027034e00ac62194ef097a20ac1cec515087614cca7b87eb0fda0e745a4443b8a2a14cca7b843b0fd512f601394ef21d2145429987ed0fd653dc25e843b073a2d0a25ec5150a661fb43b687eb29ee10ec1ce8c8b116910ee5a58dad17d100ae0158ac486771454a7b833b1092331451885f1169d0cee45b888716be12f445941c78a2a14cc3f6876d29ee2d4c51c926d117900ae01381a7038e00ac21d833b105612fc1b988d7178e2f3475b884b263d0cee013882b072e145425f84e711ae2f1c5e6819106e2056419d90a089cf1dfc42787790eda12fc407931f178d10ee28a85330fd61fb4368839d86e60e741658ef70517323c471402b804e069c145802b17ca07b669f90e88057069c1458681004e02eca4583970a2a1b7c4c88d0d0c36270c0f68c230d424dfc27383490a6651ac3f5812d108e4c8c01594f7169a4c7c5a3428b88762f942598027051643a446f884b089a1a8c3b6873b020242841b68a68887710ec340cbe127922fa221dc43b0fce4f6ca7b85150a661fb43cc87eb072e05b434088dd17c6299c5a386dd04820db440ac39d0edd1a069e488e314da2d34120836d05621a0221dc5150a661fac3f688470eda203c21d931f14d249b45e3480f979a238c9368a6c8517009c87483b7298a09e698f8bde838f009c0d3852304f202eca45828b101e12cc0e390e8901f0e5ca35812d1b4a1b46a7b8b47004222d20e3c44d0a06453c0e3428b804e148c4e983970da21134281914f038e12cc14541c7889a148c1e0848f038e4f02368c0270a46274c1cb90e9051751aca7b812d0da109e6013880f04f22234533828b004109e640780270a46274c13c8397102a20ae2618823876e2e7240ac51528d614cc09687ed1b4a42642d38dbe901f009c29189d317c91b466d28b4a84f31454407881504f214cc3f686d11119205628a90e90a661fb484c85a717bd203e28a90e91796238429987f70eea49b453542ef85de25c239cc81510d11ab604b896c8cff009c170d45b076e0b822ffc1a710d516f69e4898c85df18a44b5419f8b4e242206ac0d5005905166878a1681ab03545e8411386fe44fc284860f1a8a02e42688113086a354c20d84190e4a478491b83df0b7a10520a1cec50ced03565bd81430cfe2b1404b814505de17fc295872f06fa37bc06a819e85df025c562867f02862dec177819f1bde17fe50e88de828b14ac0a2813d0e0a067e8748515033d0bbe1779288828719fc5628097028625fa2d7c37f1389050e356928906fa255c411852b0286184c8e082ef0e710dbe32585930cf1050ea2d838d123e422c4c5836f02850bbe29186e106fa351405c816f0bfe184c8e089bf0b5e2b24247834905de203c73986370e2d1c4e1c68713055e2462389d12b18921c4a411c9570c1e4f6c0a2945b131a14ac3828c670fee1d44410ca57123d205642a85a710d9032630d94fa80430e5c28a946b26ee14cc02380c90fda426401040f198ba03c2010c7c1004119fe04b8ac50cfe4a223dec0bb247119fe4b687bd17a202dc6e8881516f62f7c1cb8515056a43a433f912a902b0df40138d45016e20523dec96d17a22dec0138def17be0e5c28a82b521d220843de87b30a6520869d58a68902b186c91c8c228fdf1fbc15a82af12391fbe4aa82b1122512f625e87ee8d6b196432f90b687b31ad41ec47f186f61dc23f7c5a7087a483a3b8c7710a651f6ea77802c8f2305940af92188f171b340f58ba4818702ec30d923901851c6615d91aa8d5b37bc9444681859619c2322c16102b63c0a2f1ce1f02ae384a07fc5030eda42646438cf71e72)))) (q (q (ReplayFast.packedGroup 6 0xea4068813b282205c613e92d7062e03ac0f88e9719ba48740779071042e0a3a09dc6b101ba04b417c8f0b184a3f9410589e081a309a41b682d9004203741d482b302760504340403f81be0db416c80210182067406e91f304d212140c5817104fa14ac36981ff28f61634a3c84d5004a0c3482790731de6110c819819918c203448dd87c7007e277c07592cb00aa419c07e807f0b7e10bc3a242b3890a464c93e82b28b1b249c9a68da11f610db61b6802c89d7092c15344df9eb6123480f44b1a7620d3c1248b2728a111ae1a784f701a50db616c802101ba09a4242852b01be0b64010847b0962068439742c586da428201fcef31cb200fc81995150b1a0f5206fc2d9004203740ce80de83b34034663901c829f0b940f18e710549037e16c8021058a037c1348485029e22240ec94110da60acc22183b70059110e242852b09d50ace242852b09a2512c26f414f85b2008416280df04d2121417c82b3029e1b846888c190c7a18fc36a869d005a121436a86871d5631840cc852b075205c42818deb1be603d49148442829f00b41598269090a0b6401080df0a560b1417c86d328f60ea42d38199031605c42818df908d612e46e381d90b7a106490b84fb259e11440a745bd84023bcc83990330b1a2e647f281e707821562235c4b920190efe2e085c70ab10ace16c802101be0acc17cc1e3183a050409d82490386005a159c2c504d21214a25852b09a2371c16c80210752169c60f826903ff1214a2585110337133c29940df833a037a08fd27d08d60a9206fc2d9004203740cd8889058a306416c80211a2218f4134848501be18fc3708c1f07523c2c15083410492047c2de802c823f0acc08f81fe85673aac83586d483370b6401080dd005a0b6401083a905f209a424281d905660684162852b077e1a7c0cd8341054e39c41db84eba8f2135426fcf6720661234839419ba14e12141d483bf033613ac26f81d902e21a8416592170c1a15cc30f460d8c1a443c0f780eb00cd1a86242852b0d420d3c15093b100ae0edca3c84d525ad1a8635083c121391a86275843b221e120496d469f890a14ac268944b18b63d9c81987eb0fda12345bd88470eda52e440742f985f200b2341d3e30396348217cc2d900420ea417c8341054201849d8813b0d0345ec056868085f30b640108269090a0b1415985bd0a060efc1d481710d060b2c0a0813b242e18348bd843b277a0edc076878905f11a0e16c802104d2121416285bd077e0ea46308ded0b4e52b49df801700c20a9485e8481213916f61df83a902e214ac268944b0b7a371c0a0813b12ba45ec124868181da00bc9db42b3858a09a424282d9004214ac3f384d1289600b43f3837f0dbe12141d485090dee1bd430181d90d364d0481984290d02066c7b3848d20e61c2c159468182e21a0a162c2c5005917d66e6844f0be9037e1a782cb01bd0b1616c80210a56068439982c51b0915c695685710ca6195c8304571a0d2197483142c5832a0b64010852b03421cd439986810ae209a424282d9004214ac0d087350e661a0435c83a90b4e31840ce837f22724384162468185b2008406e86808c131424165860927d11a0616c8021034209a4242852b0e66222439a850906fe0ea434086a327b62e5c69f93e90d3e372c33846818a561ccc444873506fe0ea40ce83bf058a16f416585e48387070c9f091be8ce30d3c1678dcd054517fe37086df0e5517d676094cb1b99177e0f385c1047516f663093e70b4f0d3c7d7457f99ba179a294ccdd0d6d09a60d0826885cf0b9ca5d452786e64fe2267c7ed0eda2f2446f926d14d112f643f84bd021627b225ec87f21420db44cf44b181ba149c0518da90c760d4c444834f06820a9440985a321e20bd223dc37f0c1e44fc350869b0c6a145c15286730b324d020ecc0dd075249f40ec846b854242fc85e859d01a50efe06e83a902e2090c1bd941501763ad41df443b8bbe4f2a1cec24306f64dea174d0ab054109a61348bd0858b1424a5d8dab0d421a6c9a08dcd1baa0ace2d181d884d30b6401080dd273207b68de8b7a815b092491340279dfe386a010c021004e2b1404b854b0159044e0d388f2815b00b41b9811303da53bc15982cb015a361c13440ad85660b2c01681ed29de044c1b98485015a09a623d898b023b1fb4647886a815b310c165837302de374408e80bf220602b48c280010ff63afc134824f0aa648749778ba5181e19ca159c485005a07b4a7781130a56310c0d3847b13161fac3f680ff108e1bcc43741ed822600b429581ed05660b1469f82e8858b0acc0f68113005a121429582c505d31cac91842c58596140c1b986df27b61a8c5cb93e90bd2180c67793e305e6045c6f082c519c6466c008824f00061fea162c1e903d6005c9b2841b0a5237aa159c1ed129a0e944c641ed822607b423d87ed005a121429582b31b0e03fc43542b388f61fb484c89850b4e247a0f6c1131316063e38e87e6822700b41b9811329de11ec3f682b3031e0b2c0f6898a8567310c089c113097216f44c2418f831e25ec1d28948831f540c3f588470de62632089c18f022507b664785fe831f069c4bb951910d5044e016811313160e8437083730a121c742679321031e17d49394113890a14ac268814d131612e438e857f1ecd030e62381ac804f009c0108ac5012e) (q (ReplayFast.packedGroup 6 0x217c6e68eb504920a648f080bd061a0db20a7c2d9004201dc1d5852b0276134401f814f0e6a069c0cd90c905224d6c117429181d24adc9578cdd28ba42aa117c4150845066e09d80770a560b64010803f029e1cd41b981a703360ee4211419b807e0b6401083ab0a561344338909d0d1e51742e6819b084610547c383e927d64efa0cdc03f27b215fc185414f875617fc284871d0a5206b405f80b9029e066c06b80db052a51820cdc0b9017e0534258805701d9053e0b7837f075619c49f4835b0d3609246e691e101b60a9203bc52b0e56142439981a705b200841cf813b007e01dc0cd81e305ca4dac0a78b9b227203a45ee8cee83370b2c1b993e90d36051c36781f119c62e6c9f3414785960dcc29640778a561cac29482d90042066c0a3807701d201f411791eb054901de0a3819b02761b4c295872b0a521ccc0d382d900420e7c1b985ff00ee172c0f392bd046501de294850900ee177c28b855926820b3c7ee84db05e9051e0cd813b0da614ac39585290a121ccc16c8021073e0dcc2ff8141028e01f41e54147828208f411d81e503ce4d641488701028d066e295872b0a521ccc16c8021073e0dcc09d803f130613440cd85d310764dc415182a5069e03a41dd8cdd277e4b8408089ed088627d20cdc13b0a561ccc0d382d900420e7c1b9803f13061cac268819b294603a495b857f069e0a5c2f28571099e316c5e7419b8a661fb43b684bc828f050411d801720b2517c0f3921701a6115c7ee413b8a5617fc16c80210276199439a8373080e4d5c6d28c21027e051c0cd895c880f0b64010813b0a56199439a81b30bfe00fc20384ad09ae129c254c56d0b95129e0d981a706e6148c3328141092a03a403980eb24f202b482c801708aa129c2549147289912b620382d9004204ec29586650e6a06cc0d383ab0bfe00fc03e84950b8e12b41a782cf238a19c46e68559045a41dc95a82f7018e17a4080896d0a2a4ddc299833507261fb43b6909921421bac45e44ad880e0b64010852b0bfe04ec332873500fa12542e381b306e6148c1d584a10d82114c2568403094d12b620382d9004214ac2ff813b0cca1cd403e840d092912863538f05226a32d4179449586e60eac0a08d7f047607949ac8495059e41646e68700892b06cc1d58f0506b61b0414b93c0880f0b64010813b0a56199439a81a7007e101c211c96d0a2a14cc3f6909906770cec0e3440787720b64010803f0a5604ec332873506e60eac0d385e30366148c0ff93c11b9a114c255840709ad07fe1d587030d8207fa203c2d9004200fc1b983ab0bc6148c9e08dcd08a63404255430b90f2040407081c7121106ce31f86c7278104ee295872b0a521ccc16c80210bfe04ec18581b3133a1e2c0f180e90b9608ea185c2cb0a5214241cf8373036601dc3c581e326d61c0428b869283670b2c2948509034e0e7c1b985e527d21a6c0d986cd1e0a05cc27c843522e64b6a0d9c2cb073e0dcc5d292ef03e207bc09f8f05033745ec020413b836614ac39585290e66069c16c8021073e04ec0cd830b0b9647ac2cc82a303860f2a185c2d9004214ac399839f034e06cc09d819b0e5614a4173c1410795066e01f82d90042174c0cd94a301d2337495b857f0b5a46fa0cdc90b13da14cc3f587ed0eda24042dd888124da268a09dc1b30a561cac29485090e66069c16c8021073e0dcc2ff803f027601f42ef80770a2e525c9a085590bd23634167845300061ac417982e7045a4f340cd42e7882a1284217407780fa177c85f90e50c82034c20c84350776039c054807726b2517a148d0bf21ca0b9c782413b836614ac39585290e66069c16c8021073e0dcc01f85e302760a4425692532946337486f913685230f6c86485cd0afd06ce29584d70e5614a42848733034e0b64010839f06e617fc01f81b300fa177c1858517292e4d042ac85e9059e447400184951bd61b143588423018e066e0cd89771a6253dc5aa419b8336145469893770a660e4c3f688bf052228ea0cdc09303350c2e03e85df217e439432080d3083210d43f283bb01ce02a411e8077080e517a0d9c52b09ae1cac29485090e660dcc2ff82d9004206cc16585e50616145ca4b81f10d9a2e92185c2cb034e0dcc1dd93e7277e338c9778d8b052e0c2a294c54d0a9e17ca0d9c52b09ae04ec8aa840d0a5104ee16c8021007e14ac3998373073e1cac284890b13da14cc3f587ed0fb2240409d834f27d21a3c1dd81b308c9178e8db93e7069e4e449da45bd9b9a4f022d3c3ab0596320491f81e305ca4dac1248e7d289916360b08f10833f24140cf88f888871ddc2258c5882774254a0f89ca80ef079403b813b04750ea683b82a503e6034a1b6c07303ca019a17cc3910fd10ba666e847905ed0ace9ff87ec82e305c400b428f87e240b2134c4e125d507fe0698ec2833308ec11a807d257905c68bd80ac828301e44da413b854a0a842c980d281bf19142f140dd82c23c9a068c22f04620ba2060d4e319ee29c201fc02d05b2008406e803f0276034416580df01820db48f9864d04d212141d484b9033240340a081711ece12148399193091a49f481941418c2203740a0917b015a0f0c9db419981a209a4242852b1bf104ee17c941081a309a4288848528960db406f85330fd61f7429584d105b2008406e8f37007e0b2c06091f30c9a) (ReplayFast.packedGroup 6 0x1ac40b4894c812700ac05f403380ee00fc019809313160df44e2898c8127144c01f802b006603540808def00ee0b64010853301262564490839119960d8489586b106520adc491894e81271fb43ec837d227e25dc3478464806700cc01f898d007e01dc2d7896e806700ac01f852b0df600cc09e898a8067144c29987ed0eda00cc435938d12ed00ae0d3802b00ee024c08b84c30182310c098811d05960dcc64783b71b625312098c2cb06e6286c6e191188183045c2618093005643a4060811d876e2332060c503098612e425984e7089a0edc1a680c1167d045e0498515005601dc16c802106e614cc3f587ed2132047409882cb188648c4a028c8f01ae2254a73868f19de4f8c08b801703de4c449e180550cda3f3411d8880826301dc1b9939305b200841cf802b012604c4a7b8b648263145429987eb108e42543f694f702da0e6ca0f93dd263a324c11f812f1176047e2c390991e7219f484c86db06e2331479c87ab0ac61764098411d8a2a14cc3f687eb06e604741658c43280a0a2a08ec51529ee04744248b50823b53dc45d4093807e0b84015807705b200841b9803f027204ec16580931dae0474299409385b2008401f807701ae310c1658373012614cc3f69099191e2154a73868f19de4f8c08b91c7023d04ee03b8373272600ac09c845b05b200fc04985330fda42644a6898d123e21ac1ca94e7198a402461c85f70bda161c1ec413980ee00fc621886b12ee024c424402b834e01dc1b99393027201dca7782d9004204ec0158141059614541cf83730a661fac3f694050eda23dc54282c529c6040404892fb230a4e9c34e80010c6a4f0c0208f0503e2338c152812d018e098a015c51500561ddc5f9402b8fd61fb4a02876d005504ee09c807729de04eca7781c102830edc2618ba8827713240e3413980ee53bc01f898a823f4c4400b40c18ef21e7a05fc03f251101de03b802c815b0534853407785b2008403b852b007e02b46f78527035902b603b82d90042035c01f852b015a02fc0d6837d0172351489381ef01b614ac31184d71742138c74b8ef31fca020c06085d320ce16141078a48818307bc06d82a505ca01cc2cd90e2817f0e8c7fa40ad85b2008406b852b007e02b40d6837d1a8a449c05c82d90042036c03b803f0c46138c05f807301d902fe5d0852b09ae174c8339457044a53dc4e340ad85b200841cf8373076a01de03b8def0a5617fc01f82d9004206b405680bf01820b2c1cf8373023e078c172936b190213dc0fb80db102d047e165839f06e6035ca5681470e061b0c36493c322f6010400b81cb1e09030629582d9004201dc01f8def035a02b4165839f0e560ddc0f182e506f24daa05fc2cb073e0dcc06b80c126ae36940d9863d0d06471a056c52b007e01dc6f781ad05b2008405f84f3073e0dcc2ff80c1078204ec0a080ac81af092406b841b0152023a068c0db02a102fe03b8def007e0b64010852b035a0dcc1cf814f029a429c05f811f027217d40e580d103ca0a7c0b841398e0223ec1e18016823f01dc1e0852b007e01dc6f781ad05b200841b9839f029e053405f818f0bea1c041db84d50ba6047c84e83c30ce22b8c0f99058823f00fc0a690a705b200842958def035a0e7c281868f0d3a047ca5180e901d60ea421d868a823f315443c85330fd61fb484a9099033e3ce44fb8139139102fe85385ff0e564f6c35180bf0bd20ddc9f182f505e6000c5d38249002e036c08f836c829f14ac01f80771bde06b416c8021073e0dcc28185ff089a03040d9814f015a05042a881cb09ee0344235835103ca517c20d8c4c828306cc1db85ca815b06cc1cf837302821254074807301d64d64056945f002e2954235414f85b20084295803f00ee37bc0d68373073e03041e0813b836607fca3d85bc818317fc39593db0d4617a43018003017e0ddc9f182f506b6045c124801701b601cc0f2941a817f4f6c2f48003172e0d3c0a880d701b61a9203bd0e9027600fc16c802100ee0eac05f82cb01821ae40f182e526d63b045cd931927864d642d340c1817e0b2c16c802100ee0eac295813b0bfe00fc060873506e6051c36186c9094233742dc40c1817e0b64010860900ed02fe16c802100ee0eac09d803f0a5605340a780bf0e6a0dcc0d3819b0fda1db484c80c1038a03440f2816f028235fc075857701d202b482c82f282df00fc2e393d1020205bc19d873882df321c0e3896c81a3071411a82330ad603a406840c18a560b64010803f027601dc0a6814f017e1cd40d38373075617fc0b781e503ce030402081c301ae0a54a2f938b0281030616c802103ca00fc0cd87ed213214ac2688091016a02a4075896d20b203041e582d900424d4420a822d05e61a3c0bc41c383ce02f42e582e682df00fc09d82d9004201dc295814d029e02fc39a81a703361fb43b68373075617fc338816f018e036c07480e7102e08ec1ad92170d520a648e69123289a04040cc9377066a0e4c85088ba833300fc4b6416f85b2008403b83ab029e19c401f813b0a56053405f8735034e066c3f6909906e617fc15282a10e0e18fc6e683550492070c0cc85cb017a05bc04883e912da4fac17a868f018205e60e394f729ce221a060c76d02f203020cdcc5b0f5e14ca0b7c0bd06da005c22b9228817f0eac1bf871d0a5206b40b780bf0172))) (q (ReplayFast.packedGroup 6 0x9e20a9c2ab17cd04461558bcd163212fc08840f391be008401681a7066a054c11c80f316f9054e19a832d004200b40a983b7065e2c4c57f92e9098610f4a754153834e00b41db92c702a62d9c98e84c329d50cd61968021005a0cd419d834901e6049e05c860f070a1dcc89f812700724cfc83e929d23aa34121a4c03f00423a3a19dc1a716f50cd628a8021066a0cbc589802125d2213c3d987a0866b069c5b992c7097e46e211cc0b904710cb60d3802105564444185c2ab16fd0be61b2822e85570aac19641f7870235e412190ed03ed0bbea81844b096a10fa154c4c3055104566bc811510490aae1978b7b05f200b40d081a705de0dd405d803323960aac1858b2b066a42e445743358ef224e43cf8ae48617069c46f82ef05f200b405d824306ea09dc2f491cb06d234b452e8be485570e84185863f05550bbe80582ef065b00ac58a42ef805a0bbc1968be509b22f7c21e882317910cb60d381a105de2f945ef908b0a6a431ca8e88908617090c1ba90c529164a0217cc2f90616025c562802d0042274c2918b110a9624e2185c1a711be0be4016881913a6148c5e842f980422c5417c81a711bd0be65f2802d034234b43ba88450eda1fb40108199a1160664415853285df00b401f872117a24c6c64b860b0ada19e216dc59906390a9e3b68f0884c701540a5418981d203ba0bcc325167505c6228934882270cfca6e40ff9e6a3ccc1078f3c81a318dc33b40a38176186c1c190b4807f144401684b9007e028c015817102260bbc29987ed2132034405c81a701fe24d409a94f722b2152c1318ae107120cd456280c70dd218ec15381890d2903fe01680d10a1602e401f80a30972144417785330fda42643f5909502e200ac194836529a249449d089330d1e17a41d38179239a10d449d83c109e210640c989d505b61c5a068c0d1007e028c25c851105de14cc3f69099090a05c4089802b005a14ac4a091590a960cd456286e90dd618ec2f486750e4222a407f869485df05c4089803f059300ac5954171807e00ac596803f014605c211cc60f18da063e240877282e300ac517894081a300fc051802b115e28744a040a3807e025c01580d10342028c68940d18342034401f802b15f5034601f80970056067425c88af165a0e9417c8ccb15da05c4196403f805a063c05c803f06d612e428885330fda426437585e90fd6425411c819d034e108419789570a960344556418f847200fc1b584b90a22206429987ed21321bac2f4818f05921c8433a863b10d6152c45142398472069c177832f17250bbe11c819d034e28bc174c32f12ad08e625c85110a661fac84a8819031e21ac94688f4831f06841644113805a53bc11c818e807f206401f87db022500fe164803f065e2e4201fc02d0172183c63687730d1e120401f82e7865e2e0a164c81905910b8619788b085930cbc464418f805a14ac0c781ac82a7054c5bc42c5a58e2dfa145c613137e0a2c05d929e81ab0d9428a8db901aa1d743ef41c98dc20eac1249143039206c42f48617068e000c851403f896a00fa12ec2af04b90ace1d1932a85330d3c21b429181b60db211cc5af04710a2e3bd8cdc849302cc1ce402185b2008211fc2e527e908be1c6935483ff1b7c37741f7995604920f9c20126b9072e1a492ec838f05cc88d41c5984e0012088c3690221070e1778924822304440d941c183823a0c12c8e7883833ee463d9006836714541598532833f17e44fd419b856e26c20cccb1526162f220c7c385138905e684686e882e31ac4495416fa63a189c68d4169854e07c40694153887a2d9a0a8c151144e0af44c9415185761d920a7ca27148a0c8c51a4147857636e20a0cf61209a1224814413d82a6536c86c80c4827700d48e6413989f20eb2098c5e9000610ba08ec5150a66378c1b085150a6646ac63482bb16bd035635a8db881a318ec5b78dab239a19cc1a9856d1b92123ca3a40c388ce10ba060d09527b902fe02d93c6812705d4164407788ee0ba201fd5030896117a019c6e10756450c1bd80bb0066522c4d5403386f6090c05d80d7073a09dc94780d1002d00ae29582d9004200fc015809d018600ac16c8021005a02eca45837b048609c4000895d0332027403b8a1d01262e840198a1a812700ac16c8021005a02eca45837b048609c4000895d013a066403b90ad29ee0ccc4e34077a8aa53dc59c402b805600b2019c0d701aa02e489380db0c4500ae01f80931bde00ac01984b900ee0b6401080bf28960ca49b48d8922321d1c1999362817f19fc4bf403380ee0b6401080330a2a00ac50e838f017e14cca7b833722b251ac3f68333018e04b484c93a124a2045c06080d527a6449c2db8b65138e18ec44c41178ac6332c80485870cfa176471540c1917603043a3887e817f00cc0158a1d00ee0b6401080bf023a035450e811d29ee0cdc06393d3224e0e3ca35812d066e031c2db8116823b23cc2d788f4818322ec47a8d8911d102fe16c802100ee00cc01580c101aa0e3ca7b8ccb066e51ac35880c7025a4f4c89380bf022f11ec5b140c1871e2874a7b8ccb28d61ac40968f95117500ae0158b7a817f0e8c0f79192806701dc16c8021006600fc0158957012603540808def12ee422c194894d1b12110c4bf4033807e2634019802b007e0b640108957123e45c46658329056e) (q (ReplayFast.packedGroup 6 0x5460a890f4866f0f3c199832b16610cd61998329138d0cc61c79504863f15dc68442c5976218a455b42c38efa0b0a010c021058a2aba155c3551ae1091697a83c70ff23242047c245014e023c20e92c284a70cbc592419d8a020c7a0bcd01b033a0aac0bc857504a5067615882bb03390cb680c943d20250c9e0d1818e86170c2c78081611c390c2e0ad81571c1d009e013816702ca380a09bc135026e252a180cdc502ce311217cc56d0ae619e2170c37b06b6517c64280b305c10bbe62f90570cb2198483a42e99f02083471442e1867e4cf2169d2bd29f50b2620891528573146409a8e208013002456042b780120c02040c00901010ab60048c0c8557002450742a980121102153c00917750a36004844884f30024223427180121312129c009148508e60048a78845f002422241f780122f6a0dac00911b506ce0048b76834300244f2419d80122aa20ccc00915a906460048c04831f00245ec4179801229ea0a9c39b0a361e1c42587791926064435882b882a313349694147848650b485a41278e3e39da08fc00d00160924071411d8d8e48ca08cc08f0e49045e08584b7089614640b681b4822b15a40cb41118dc61b942ac410f871617aa086c327169504165bc8327168d03ce1d58de681ab15bc2a240a5867a461a04bc00912d100fe52c85ab15b500b61c0917f015609c2015c5f10bde28f2010d2c7154900260158b15005a002441590e8801300842898097001202940798325007e0b82010c0a505560354696876d0fda14cc1978b7b034233d2004c0a5021a0024a7b803f1175002628a802104fa0da40d98533021e04143f587ed00120a9a086c0a501aa0da408481b281ab00fc1558325117d02960528513012e0352004d0951d6200249ee40d5821a068405280d5007e0084a09833110fd0436197803f118503ce0d080d5807e21aa052c0a506d200841558d2d02121db40d987ed0a661acc9218970814b0aac01f88f4812f431c299403f85560ce401580f3012e00fc26183b7160500fe0ce80f3005603544a0802b01e6049c1948ae5007e05b40d3802b01e6043408891ad024e045c1c885130dba00841d1811522e2029429982530ede1faa08ac10d01e60b2201fc02b01e6044408b8127065200fc0108513012e288c50c853306ae1faa06ac111022e043409380f300560354487893f028e250a06ac117023a044408b810d024e03cc0158a2701aa28aa088c117021a025c155833901720084285819d022a04442f4818e822f043408b819d02a1045e04b82ab0672142c010811502f104360a9809781e600ac37f8127034e03cc0158097021a46b408c803f033a05441c88c670fda0ca484c811f014a045c928411f824e00ac0798097021a06740a883290a26250c58e811f15dd054601580f3024e00841558a2d165e25149c7838f066e51ac15b8179018e04b4a0889bc8233069c01580f3012e04348d681270042046428983911996402489586b10c4e0ca40a8932d14322baca798aee8233043409380f30056067408c410d8056025c15583390172142c010819d021a04441d185e902f2063e09380f30056319c3f690992742250ca7b8aee82f3049c01582ab22cd025e1558339017203cc01580210a560e14051835f0ee605e401f860f227e025c88b81c1144505e61558339033a0084051812701e600ac08c8179023b049c1b083910a2603cc0158021023a44ac15d893e82f30aac19c8021014603cc0158a1e82330aac4a28b29145a046438c415385560ce411c81a70a561ccc0c741278056069c0798af4823f00846f1877681e70cbc0d380f309b2047c0938b82823f047c079836b02a61b9c2898533014a1fac2f48847033a0aac295872f09ba255a08fc0f306d6054c26c82ab067200845c68b830172049c05285e90be2291c088c381216903ce5c880f305560ce411c811e81e7047c088817905560ce40158385227e03cc1558339012e0ab2088c11116f903ce34780f31705044608f8153007e06741558339070a00ac04b8d4522162e044a982d10221047e08f802b1a25047e0ce811f05560ce429587331722063e05c818f19b1049e15582a90671047e4ab8b7d02a60aac2958733067200ac66c931520fa4cfc30a855905a62e0c088c0210746144c7f48776821b256c00081f6812f08e409340218042068401082e7012d040e877867281e70434177402181e624b4079802112720084081802d022234b43b687750fda21140cc4111822203cc435410381e600844a080f305d203cc016810329de25ba081c11102060e6407982ab03861e1442587a510c5044601080f31282069c07982e8820703cc155898c81e72b1428a816d004200b41cb80f3022208bc1b88849179209e41db8aff098606cc804853329ee50949bb81030fd61fb4146811e84f3044411780f30a2a21245e48a1d06e21b6c1cb816d005a34b4084876b243206cc84a88470266130c758931d076e2cf4146881516cd08be46f802101e6044413c802d034e0be457a83b706ca08bc2618afe85f3069c173c32f16f509e613c88ad09b2235a13cc1a704f22c3c57a84bf05f109e626c82e6822303cc010802d055609e40888b1906e20aac08481b309860edc5cf427985560cb44714153834e0c2a079c02d01e6054c13c8be5143a53bc5bd427980422c54696876b108e) (ReplayFast.packedGroup 6 0x343c01d8d290b4a15ec0ca87b9048e492c0d6868d19de15641d081d2848f0a6c1878d0e844f415c32a865b2029072e2d280651985068e339819107d2147490441778b26140429f8c6b0a7213342e586690de23674234934880f301e40398016822f06c415240a58c52238a051c0150241009e007801300fd0086010802707060e740c7853f23a61bd2010c117004e0084065818f247a32dc05186470c3653ec07480eb03560b9c11380bd247208c45ce8b250ae20bbc0bb90568043045c68680270c3615dc07580a5005e09a44e1818f004214ec07481ab03460b0c91c8d1283470d3c930831b2882072a08bc18f004e0e0c08b81a3048b063c0d58b7a844f2dec0d1c33313d100860c7802707062644010811780f201f418f4021831e06a40d581a3196e48f40138991073a150428e8227070203a41618439048a191c4f4833317062dbc5c3835712ae00848248dbd022d09161c283330715089e0c781ab0fce1aba0ffcac50c522f9a0e1c65f0cb23db40af9068837f38540b3815b1e99058e1d981672661047e94b841b02b2058c70c40c9838604d40eb40a7802a004c0714027831e0e0c013841d086e15dc23b9373023e10541e640278732063c91e839d07061b7c65b802701da029c05d80b3023e0c7c064853b037e34249ed846d0d321204155827327ee07fc2a9822701aa091412382a1054a0d2c9a4424799ae0e640c7923d0c8e1c543298253004109160c78cd7073a32dc1cc923d00064d2415287150042094c32c904702ca3c82113c28f0476019493e910105ae344a0ffc41f077e13ec1478d29047506fe1cc8027031e032429d80ed023e0e0c05980bb063e0ef4048839d034632dc0d4923d0dbe17a430281f5000613ec8d1844d08a2113c97f855907be06fc14740c98732009c076811f0706063c05980bb063e0e7486586f50fce1814137869901921aba0dfccd70b32164c152871500420b140eb81c329a21de43b687cf2952109c32c88dc81930efc11e4027831e0e740d18cb7035248f41c181ff0192049408f86af037e089c30d80a31386343421a929b0c8e0394123933f23aa009a113c39d079a4b4c209823c823f0e741c180bb044d03260ff818f073a068c1c1811f048a032414c83cd25a6089c30b82748533063c1ce81a3023e32dc91e83830c361bdc0518d0d017610d494d8c230c8e039414c9249004f4cec1858cd70e2a009c32983d881930e740de8d5b082603241e641ff831e068c18b93db0d4634fc302811f23ba07fc6928d5b059e0efa0ffc31727b617a4001818f1a7e1a8c3f3853b03fe339c16141ff8dbe11bc8d1808d03fd0c5e357818f03460e0c18b80b3037d0c5e073818f073a068c21d861b0146270c94d80a5069e333407283171a2510ee0c78383063e0ef421d86991e8a1704147823b27aa49f221dc383031e0e7437c86f50a7610ec241909b08a23a741e7c3cf004d06fe0df90f9060d10ee2f48003031e06a401c8125024211bc00a81fe886f0e741c186f5084714fc0c7441d831e0e0c30d853f0ded106e78e8efd02ba382a20ac1a3001a002c97b80ec86af0d5c5c34299a9160e0c36f86ed04ea029414c857924ea1a6c739440797e2042c47743d9831e48f41ec813517f50f660c7923d13090e061c089f8879f055c0af815b1c190ed6592832f17190ece725815f1c310c7e8ee831f07910eb6005800f0fe90ea62788455264a005a1b6c22b05ed0da62b99154820715240814357896e2e0a1aac60b269a04449cf434d8c7216fc9a54339993e0ce473a82571d110ce612a82591f410cde9a7934c85c3281c13a42c386720d52037c06f17390a3e20a828f17390a9e21791dc84930be41e541fb80c642c20bec50306e21db484c834d02fa3314278874c8327064c63c41e5a38e4cea0e4c6010c6619d209dc3c5079604ec63741a189c253fa0a3c66120f1043e20f85e109d504361e49529078d02763fc857723aa445420c83c8811f080466e8d0680670dec37081fb04920eac01982430392450c0d890d50542023c31e82e10c3a07941cd809d0356043446788c310f22374470810f1169043604e82490dc20eac8a181b104860a840e4803306f607ec04782e1073607940d0809d0356092437083ab228606c412182a1039200cc1bd81fb011e0b841cd81e5028e2e4408689ea828f02740d582490dc20eac8a181b104860a840e4803306f607ec04782e10736079486a81470122314408289e6834306ac19b409d84921b841d591430362090c15081c900660dec0fd808f05c2018444481e5032202740d98097054e07dc16181a085c3315c170428f86ae0da4147836d1c890e9611e930304650e861ba91a6873f403c3289010873b14040c7439b87464b721ccc1ab031d0c861d18320872b0e541e443979e2605940af8efa872b00e484d439387263d540ad8e448727057c0b38e1682f3185441f40098c9a1cc4004864702f10e2e0d981a911910e1643b887310a60ccc43f83b313fd05567b58e5b02aa3cb21c0c3331719027e04f87d286f3178421a436d86d20fbc729436b800a5304a1b8e2e86d30d5c14783f907da391a147c3fd07f60a3a1afcdc906310b0e1b282c286af1d04a3883ff07ea4082162c2c517790d5619a89d086a711e43884349874e51a219fc48709123da219dcb9b23910ce6199832b1671))))) (q (q (q (ReplayFast.packedGroup 6 0x6f400242a98a3a43fa14fc00505323e3c0428fc11f210a6e0d08ca0849b457c12642999f46063a14bcf93056d0a5602683051061094e8af82528527393c82981f520490a36500877884f30be485e41b383661b140bc427799721412138c02f0219073e27e81ce84df07140e081bd067109b61bd827684d706c466f42679fe63f541018f9e80e30fac038426587d616d2129c3eb0551093e1f5828c849b0fac13c424787d609c2120c3eb07ad08fe1f583d484730fac1e8422787d60f4a036c06d173901ae0358b9c840f0fec5ce41f789762e720fac3f71739076e1fa8b9c83970fcc5ce41c787e22e720e1c3ef173906f61f68b9c836b0ffc5ce41ad87fa2e72042c3f917390026042800883570e9c1af41158cd2045206ac59901a9069e1ce8a24834b0e74a4b41a39a8e063a0cec56d059106660ce818e823b148c08e4191840e063a0c3c39d297506161bd823e82ff146c286411b811a046a09fc33313b904f628d8790817315b439f40b780260692058c2b105762a9a056d1d7089a4632055c4c11739029e8658cbf0de1021e3b18489090e3d3a042c33f1eca123483240659e921d8c2458ff6802b13fc21a40099eae40b42459036800f00ec2bd800100ca169469480530012001c68780ed010a0f3400a826518ca02dc13592ff18fa0b4418d9499233e06b464d83e8802b021400a8001007634a400485a500a603b40038d0f1962021c0d387fb049a0312043c007196215ec01d8085001200041e68d290b4a014c0768d0f00ca49f42269399010e005c0588089032206b442684fa810f04fc8534085800200ec69480090b4a014c07680071a1e019435f80b9017645ec21984311962029c75f87fb010a11541f440858b4a01940439228802b000401d8d2923b200242bd85a500a603b40038d0f080201942ac8015010a02e405d80a922f610c4658824f08ae13ec3fd808783962e541f44085807615ec1e68085196251ec75e924b062205fc1e740858af600ec1e6844f00020994632826b13aa31f43ff83ce802b1694004805301da10ac0ed4007801200ec69491d90802001c2d2805300ca078c0558185010a0a5c14e8014810b15ec01d800123b200240558185079a001c0f185a500a6019419380ed106609bc1a38187010a02b405840859a52169402980ed064e0f340f1840100ca04f406290a7010e021483b8190830f03b41938d2900ca07d40c380c5010e1c0483b833d0322468c88a82f48323072c0d641878162061c85384a3241106162d28053086603b200ac0ed02fe00ec00a83ce82ff00ec2bd8001174e05fc0e9812104d643b2055c0090b4a014c0768185000215ec01d86bf1a524764003800903c6064414e8297080216940298065079e2e9c0e9826b21da02ac0904185800215ec01d86bf1a524764003800903c606446788185033248a424f8f82833300242d2805301d90616000857b00761afc69491d9000e00240f18191053a0a5c2d2805300ca0056000832701da43740a4835b002a09ac0c24191880234a42d2805300ca19cc0b58191109a072c2a081a9064e03b40d58085002a029c062930701ef008439640a782d610ac0d14085802e45ec0a48089079a468c1e7400980761afc004829f014e19cc0b58191036200242bd803b0d7e019469491d908020a7c0538673052a03dc96992b50b4a15641f4829b2842441442681cb0a8206a40d5808522461cb20b5c2ef20ae089c1cf4085894a11d40428124814f169490a80f725a6002414a829b000200ec694857b0b4a03640d8808503a609b493f4085859a2e9c991400981ee4b4c000803b1a5216942bd8d0f010a025c0b584290332127400485251abe13ec8a481d28013066407b92d302d6001c04280971a1e16940538ccd011600240de89c30c3218949094009800200ec69491d925a610a424e8d0f0802169402986bf19621fec95983a7036600242d283552546072c39741b38cce05e2004c3cf024606a400481908333169490a416b8af6476407b92d3010a025c20085a5242a343c2d280e7025309a48e6843509561064752409789fe063a042cd0f0b4a021409f9214810b00ec69480f71a1e091c0948309249604b4969800123b21694032857b002e02140458c7d06ba44140e18cb106fa1fec04b929b242a036624f84a3085d025e06384ff047206640da81b303ee0364120816b071a0abc36d8097052606320e1c0851f4a099c1ba929b09fe03640d64129807615ec00080f51cfa022c63e8ba70252074a07bc001007634a412981c708de03dc14c8e7c81ef071c01d8d2923b21004003857b0b4a014c35f82c5053e0a6c14a81e3174e074c0d88ba7000203dc876826706ea19cc0b181bf03860aaa162c065000200ec6948253038e11bc14c832701c50a6604684fb04e7072c0c741c7a3b210042d28053079e001c000803b1a52169402991d908020edc123819504a6019435f87b919ae0a6407e80a709060a7c14a81e304e60fa41ad81cb0356071c17684fb0bba19cc17782ab964a0cbc1928b36853334a403280171d3a0234226921a84e734a42d2806503620a7c1f480fd0946071c27d85dd0ce60bbc0c84253800200ec69491d90802169402984fd0a0e11fc12981b105360a5419383cf01f606b41ad837506e632c2129c5a500a64764200847f09fa11f428384e1079e) (q (ReplayFast.packedGroup 6 0x2e1c09e897e807f0abc55c803f114511f6245847d08fd122e23e907888ff41fc32b901888fb11f4327865d203511f683d8653202511ee6728283041e1e3c8b48c5288eb164c25444739bfe389c12f8e5288db51bc5bc419b9556066c508446b9d962b5a234d08103ee0b045fd446583ee3d9a148cb9b079d02fe05f8290878f0be41e4438b895216642c982a5136e2afa0aac069284606b40aa42d788720f8a166cc750599073e1c582d7039d0e2e211920d002100a61bd802900fe496400b430fa08a3fec7728ce51fb10b2674e811e843b06a407c41cfa41a08720e0ce8703863a4a00cc4230352073c14790f5232a02e416b8019006a070413a8a5f058a01ac03782c91d1a001478e90471f520c3c3c042c9860a071c2128e86839f108c07581cf197a43d401791dd038209d452f82c903863a1c212902e839f03ac2118e8d197a073a16bc66f030612a20e7d01f1ff6411487a802f0b0600148ee938105ae43cc32e88050ac104f61fc83fb180604f4600401180220e2c877401186ce34f4012844d08360ff40da84fb00220f2439f800b039d0d9e89083c5036e0f1c2a68367051d0cee193833a87a70fdc1e9446397c6367c4b541cf87fa073c0da800d22ad118604b8175216508f64358827131508ee2238d230881001e11d80070479117e9b093d4870b3f247fe41cb870a117c82481cb2049117e04281c320610e168319035037a414a0c7c385031d0df61be818e86af0d5c0c742cd859a063a173c2e7031d03ce079818e88af43340c74449a366063a0c9c193031d049e093818e864b0c940c7427784ee063a0cac195031d09c6138818e888f54040c7429b8536063a11cc239031d1116650818e839f073c0c742a98552063a123c247031d005600a818e82ef05dc0c743ad875a063a09dc13b031d0436086818e872b0e540c7415182a2063a0a9c153031d110e684818e8883326c0c7443f9952063a21ec7f3031d10ee3df818e88731e340c742c18582063a181c303031d10de65b818e8863426c0c7442d98de063a213cc79031d107e393818e883b21340c7441b8a3a063a20ac4c7031d104e266818e87ff132c0c743fd89fa063a1fdc723031d0fe638f818e87ef147c0c743f58e36063a1f9c521031d0fc6394818e87df15040c743ed8a7a063a1f5c53b031d060e0c1875287cf063c98285db08e50cb62ab870e828f0cb40a392ab20a90f7e29c818e87b303ac1bcc18f0b3e13fc52d83790ab10c6e0c791c70635030e01280c280a7167402943d79cc2196472843d58b12094a1e9c3ab06b5030e06192f487a3466c78b43bd9966063a0d4c1a9031d0ece96b81672a2508760c7853f051d085e0748fcc840b195480d40f18a3203c2047c217040a023a10bc223199d0816102821d1c59082e6bb8fef042e082c7e842179fde085c1118225000a390c216902087431f54117439f8b8a13d21b7c36f0ce902ce01480b301d903462df80d08717002c8ca4037846608ec01b932884a7094c11f43858a021c8c2a04383889612dc41e431b88aa32820c5c18b075e0c6a1bec71f18150dd671e8ffd040e40120ffc1ff17bd0dce8ec932f07c90b6e18882db0b950c462b685d4836b0c441b98d9b036a30a21b9c207010a30c2188c311185905e60bc818686bf0e3c331435d9eb2122c821435b8ada352207fc4b70216112c94687790fb21182043ce3301fd0196043806486af13fc94d41dd83ba47c411f435599ca083c92d434788621bf219fc01f043201c219eca5f150217bc53e42958b1e0a52198c6530bb20a142c5863081e74d4c07990d2864b3e9c29f8f9c863f254c0998b34833f1cfc8d180118a9a067c00883e4863725b45348c5d16f50c5e08583308623365c0d68db2861f096c39b88908617395c82481ad038e418c910903083271c7c0c94305860a3952184cf551eb6071c70d4305838e40ba17aca290fce29ba179ca5f22f22a02177c36328fd0b9e28e90c9192a328216bd04720a2072c81140a78aaa15343a980a6859f0ec43db876d271a29bca798bf2833f153c1e0841e80572e440158a450be2067c5de42cd88024b1408683e685933a4c830842520890b16725852f1ca904f61c8813c856f17146bf42ab8f46124a0a3c65f028d0a7e7a884891ff10a662c48659011505060a084df0916121c7a94297852e0a64245848d1db90a665108ea6852f3b8477884891d59093612682971dce06f476f4297810a072c76d424d9dca3b740e18eec848f426ca5585048333118c0cc423988e618cc98241a184de29d20cac78d03421474217946c830700847c24181830238e40ed8fee830306f41038e36811f00b4711829902ce3e3a045c24d047d00b614f84051f1610447c8858305560a647c7815f02ca3cd4783823900aa03d43e487e1048e116c8b992a901160a647c781651e0e057c79a80f5053e10447c882ab080a3e2c2c182390f921f84123845b22e6060c0c08055005e00b48c892010f9620243f18017000a0bf416582f30aee1ffc210929b052e176c65c8f972a4a151c33d929914b6023a045c2991f1e0594783815f1e6a03d414f84111f220aac2028f8b0b0608e43e487e1048e116c8b98181005e015400b86d91a0601440258f791d6606540458c7d21b508e61558239053d0ac60258253044d0aae2428188853f0a647c7829f1f16) (ReplayFast.packedGroup 6 0x40c13b83bc80530044007802f08364be403f8235089a0104138842d004a4dd4217806b064e11841e0823b238e437404b84fb083210c4347839900a600a434e82ed0e5a156408e813907121c240b58b8d17c233a484f4053801e0044017841b25f201fc11a844d008209c40129375085e01ac230823b238e10c43478399035246841de805302d62374592810901c22e3c1918b6080d700849ed8cb08083004420d81a9001e00bc02e804125f20c9c03f802500ce43d411a406788364be401784610476471c86d4041801e00bc0d4805d07961c442a68042802306a4007802f0082004402ec44d01f10046007802f00ae01fc00881e3064e010486d81e7008749e42224041801e00bc02b807f0022078c0f3832726ea08ac20d8271012e10b406b839901d6005c0128455241210bc20c927904ea09bc1de844523aa091c17b83cb0aa246240b58673029d0046007841b002209c40758041089a476450b4041883600bc1e592f50a9a09a493c8a168023003c01780570352004438880f9088a0dcc8c54011801e00bc02b807f083611340a28a1703d649e2007c00f01da00d40d4801107961ea42a6828f07ca4fac03183ce8023004400780ed04fe010414791d91f660c340b5867317f6003c0fb846a80830044a7680410085016e193839912ad010e050904f1cb2071c8194041802253b400780ed006a46542b683eb0ec20094021917b008202fc6b582a48083003c0768035232a0fac012804322f61d84008856d0082016c02e805f9d962b1202ec00f01da00d48ca80bb29da06a41938399030201740fb8a75016211a202ec1f70279016e2cc81e90ba1010600780ed006a46541f58025008645ec3b0801129da123413f8327029a019c2cc81f9095208b421d80ab0da60c9c0a6804102020f3a020c0ed008610ac1cc8041256a20741a7834108de0bc4689404382e6114491440418ada03b401a81a922f6019c2cc8559089e51ec91481211981004600780ed091a09fc01a83990836113421c80110ada465405691eb085620748be81ec8023009414781b524520042007c39901ce003c3cb805f0082004487782df0836009402183c321fe0174214808d02d619cc8e38754803716548ea400f851e15b400d8327013a003c1e58b9b0155003e073828f064e006c04e800f00d6016c055856d029a1d0c159859903c6174202dc3fd01ce0a3c193801b013a003c03585950172016c0a6919b02961d0c1d1831508a20a8c241824b23a902e600d80ab82c606f41c940a18142081c0ed902a814339240de8e50801f0a3c2b683c90172003c5cd82c9040e06f470481591c2d0276147856d01ce0c9c20d804307fa0b04223844d0b2a016c088804109f60234072809d001e0f0c8db80a1062a046a04ec41b07fa113427d808d00b6471c04e8e7d048d010e00d80ab1791006e02180e30032006c72c40e380860a3c00d8e3b1c96039c193806b1cae196414780e317be19bc72c40e388420d5c198406b88ea19b433491cd0859010e02f83e3003638ec72587971cae196402f80e71bfe0c9c021806b0842047c1ab8e5523b243bc0718259293a394c13e85fb18e60afa08fc41b01ce006c71d8e4b0f2e395c32c804300d6017c6178c2d064e10bc22692bd25ea43bc183827d08e501ae6178c2d177a0b140e781948087017c3cb801b01ce004420d8e3b1c96395c32c8c2f185a43bc3398337085e16942268e31257a0a14239401b803601ac0378043035a047c16f80e700be1e5c02091d9002243bc1ba90631d263f846da835901b2418208fc043035a01bc073801b00be1e5c16f805d257a4764877837520c63a4c7f08fb704aa0f1a02ec2fb0881010e037806b01ce006c02f80410f2e36647fd8e8d209247647ec8359208e15cc021811f00721cfc1e5842905520b7a021d0471b32039c02f804105be065406c81ce80370a3c00d81c70276010c2458fd88087039c00d81c700ba1d7c002828f027615b40d4832703aa0c4c826804300b6036c0b08f1c81b71c44160919a80870c2408f80432582159c825405d851e006c0e38ffb00ba04ec0738e8d008a0c9c87a8f7d012e3f6410c9047086a08341ac841901b648b482442198036071c95e90f51b2e366421482a9043210bc4d48451059108661f5904e841b3df47ec90f5012e3a347fd9047086a0d5c1ac841901c641241e98a5080bb365c10c820d000a3f6402e8c168277006c0e380e7051e04ec0b18161209e3c7400c803906ae39f209dc66f209d006e147901f00360c1409d866f206504ee80f80e71d0e3fc4147806f02763e7412a830a878f19648b0430b88ea12a481885990cb245847e9413ba03e006c1828d7d1af60c9c87a92bd08520aa41c9816100b6466c78c401b81ce3a1c7f8901f051e17a432f842504b2006c5de806f012e47341f7813b1efa3f4ca9d8761206104ee80f8e87051e3e742b284750615006e7f8901f0cbe17a40738e87003615b419384950cda04ec1fe83ef239a43d41e38f9d060e01bc13e8994892b3fc40738e8704b2407c32f85e9003635ec2b68327206219d4a9d8fd3003201742cc835701c6305c2e8827d064a08044ca43319c9638ec72a8e571c8a17642c4822f0fa2204419886311c6209f4666448d87fa025c8f14469862211a214ac67d0529122e2cc84a888ff015c92e413d91d2))) (q (ReplayFast.packedGroup 6 0x344c03e823303c6190c0f48303106a17840d480e101c6044c1e781bf02c6110c32f8471046e13ea071cb9b02964d640b840e1873a049483e83cf0886052c1a180fd2691037602e83bc819353f400f8fba818703ac07481188173001c14740ad81860e6405680b78b921aba056c3f901860e6405684271a2502b61fc86770c6e322405b85e900060fdc0d480c3073210f438680ad012e182c309860f269a45441c38689027102b605683f9064e02dc1fb843f087a103c2b98df701720f32056c3f90cee18dc1fb80c3073202dc21f83ef015a049c68940c3818601f4064807d0b9202dc1fc83f7087e050c6fb80bc81930fe41fb82b70471030e1fc82f907f20fdc11c8399058502fe2e78b4481730c1c07640b787320fe41fb80b70b8608e42e482c2816f0fe433c40b199c2291a057c32f115d02b67c390fa81570e3c3a440a186c60d94479409d8332115a026c5810b66458c026409b826e2d5c099897c80f3164c9114077a712392a037c41b07fe0fba00dc077003601bc0e38e5a80ef415481581f51ca101be0e1801a80db01b41cc841308f211dca4386ae80db0f7c1cc806f082600941e18467018648a403686ae80df0d441a187670d5d01b623c847700ee0a04136406789a6017e02f806d00ce0e641da842300de390432f8e5080df104c0d48125084601bc32f80dc80df104c0d481250846058478a401f803e32743c1833e80cf0e64033406d882601b40d4812480db108c02f8e5f02c23cc2033c423283a1aba02fc07d07321aba029c035232a1b5c3d4400d9a7a106c029810d001a002c1f2809b0a9a0f1488a839480a7067c894404380b200bc1664011881e00bc0ce915525ea153493c84230cf203cc008402782ca3c92008c56d0af6004407380eb217a010c01381c70386396a013c47d000a0a4c728806f00da07d47738ffd004e4142021c47d0036390c00282931fde408c76d806f00da009e1448994803740e40d68e48802342f400784b300220f042b6857b05a611f400c801b207a40e47fc903f064a3a2c10d8564803711f40e1907920263f0c12b8a66803300146138a7c802343d485e854d095211f45de82750a9a12a40d488ef14fa0ce40e2809903863a62007c00f005e00440149241003643d41b383c9241a0ff4075826f04ea006433c83ef07ee09e423e8a7c8033003c00d801124820064008800f0036483487a924101d609bc13a80788037003c0758043239a0fac1fb84e9064e00449208029004e014c00d81eb03c64a8c872805e803700a402183eb00ce014c19384e907ee003c07591cd004e08042f4801101d20e6411a827b035e0d1400d85db0606192c309857d013a299455f825d16e90276014800f0022490412681f703b23a5c2eb8fe480cf010c1fb801100ce027490e859b00350276033804307d6003c07591cd005e4bd419384e907ee009c02980e900221cec8b2941100361e7438540678052010c1f5800f01d6473419384e907ee009c02980112482168c0f186cf2546499402fc1ff0395014e014804307d600440078327029a49040298f591ec6070c7b54053864e173c1cc8011064e46f418f4027801e00bc97a81a907320044013807f0676015c02f82c300a60c7202fc00f00224904014802f039619dc08b81d701921192029c5db0b3609dc32585b7016d010e00780eb005e0c9c04b80110052009402180530ce617a421492f5000645dc27d8451089e098c9a6800f0022490401481cb005e03a4126801b00ae168c03f834d158a0a241cb4053801e010c0178399064e006c02b807f00a6078c0f6405b82be3d4a029c00f0022490401481cb03fe10dc562800f0052004492080e9049a06a41cc828916f625b446f8be517be03c45e8401b801e03a400d4043885a003c01780eb012e010c03f937500a6016c13483572692005c00780eb04d208040148011248200bc074824d0842017c077827504de01e403383cb0ab632ec0e08e8c80cf004476083c100cd01e60fb8a7480cf003c07580e9064e00a4008823506f242fc93282d50d0a3204960948080bf0044760800f07320c9c95e857b045601ac396870900be344c16881aa80bf429c886814c80b7014c007804326ea00bc03f802501d603a421492f5085e114403c80af04d6430c21b864680a7189c21681a9064e004421d818f00a623a443586bb11e9014e00780eb0cd610ec31380112482016c029845b07064af416981a080a710ec00780eb064e004402f8067013a05f43bc8053131a5344601405380a60e449dc897e813b0df498e898a80cf003c0089241257a0b4c1378a6e80bf003c07483270022212c427876d21321dfc02f817d19ee331495e82d314de096c077405f86fa262c9468c0080b70e645c983991722189c02d805386e2367c98e81572a0d010e216800f073201cc02a805700860b0c18e843b00224a0c344919d0f39010e21680111d82003c02b805500e60e6418e82c2808300240a0866100c900a60078029197a11d404b86690cda0fbc07591cc8053003c074800f005e11fc00dc2a5003607dc02f401b97a20046007841b002232f40ce832725f211349ba80250552019c05694bd0832006a008c00f005e0044020827101d600a495e83cb25ea08d42a682692392010a014c41b001e01041388025012e4be4226937509f610bc20c80290ce6) (q (ReplayFast.packedGroup 6 0x884638407f9ec610047ac840d1ed6104c01c807f084210047ac840d1ed6160c7b18413011e3dc42ae865b049e1f5c404822904c9023e01c83df19f633f410e842e80ff05441e68f3f0ae6346432d8f7080e70ecc70f8f63080206b2036c41b07fe10b2032c0632335017601284d308f211dc23380f107be06a4211801b01d200bc03980eb26ea0a9c0a388ef0082017482a8f2d1dea404c74c8107084a020c12c809f045d0176075842301d201747938eeb20063a44084847b164a0db47ef405d81d6108c078820103863b8c7fc8e8b095e11ec0c4822b1fad010682d903d038641e2009c423001d00261cc833316f500061008001081e03c400740018402021c0008201001201b41ff92bd00224b2489b4009801e0e64009820124d60ee407580e900ea002466e81a900020104278845500ba030c8df86ae8083106c50b91368013106c04b83ef004203e41d48553077a123c396859b1d7100061008001051633741cc802f010e44dc02b807f077218d4339934d03e20b0a000c0d7064e0e641008013010e03a4004840f07721c9400082a5005a4abc2d1804108aa0b9a020c14d020a0104199832b166900b615283a302d100260178201001e01fc0368057257a44da000c0d70e4a0ee4207802f0026025c6e68065005a0024047820101ae1c941d18001002600bc20783b91b9a019404383d90842179c95d80e90312086c10182671d9a3f9c24382b08013004c01780d7081e0ee4392820100ea37340328327029a07f489e802d0732021c074800906662dd2004c1410082002414b809b041e0ab47a1406588aa0c6c40d83bc805b0ee41ec80d70e4a0c9c016814d074603ec0548318800300049fe914319b900b6074840f002602a403283b90402021c13e8421016a0a740168cdd017603e42be838501a602dc12082b10f9a1e5406c40d381a63fca06cc75b03c23b1a069c2131f8d02d6207801300ca08041dc808708420f64150824319ba00b601692bb1daa0ac413382091f8d02a61dc8dcd012e023e2cd855921ca106493d408788220674036800e8027023c1dc8013080603cc05485590832080402c83b70802025c1dc81110776021c93e8c3d01ae03f2043c201012e10d42f48cc900b2519c96f80ed035238cc90a841b01b24824043812302b2057470240a984020164047840301e616949bc401381d6034c08180f3011e025c05480b501c20edc1dc842b086603f433c867324fa0fac2ce8d4100250386200808e81a7023c08180eb01c6023c07980bb02060e640758201012e00d41dc842b064e02a407e927d25be0384073846d03360a942ce81fb2162034c043839b0135040e201808e81fb106c9ea83dd0222102a07cc0970ab21864a8840f3811e100c047820101e6337407c840503e503e6047820101760b841dc8619058e169410b82a481e7023c20480e387fe49f407c408f840203cc406808f01c503e6211821081e7023c00791d90846087a078c06d09a5023e2cb8fc123b2080400792910ade023a071d1d91f99016602c87c281c30dac96f8e330cc20ba206ac11107720092009c09702220fa42ac801308321162068c3fd07da43ec0a340c5a006081480940b780a2013c7a040a5853e4032051c35d2065027646e80a5113900f6122806b007a2f9c21e8ac5071a0ebc04e8bc903da028c093842703be2f4204ec1a9014610e45e894d10ef21db428c8135007a2f9c1fb83fd07de01b421e8ac5071a237c1978b1501a2068c5f2921919ee0404048809d175e33fc53481c9073e348454c409d807a2f9c1d7819303d900f6051803d17ca02745e487e70c5902760d488df007a2f94193896d075e028c9c680ff065e0ccc0f6876b17a22c544f49095013a07ac9ee86cd25e100f601e80678352237a01ec391075e0cbc58a803d17920c9c4b68067212a0a343b48a6881470fe45f383f116f60e441fd8be50352237c1978b15007a2f240518a69064e25b4146806681470fc41fd8be507f22f9c5bd81a911be00f45e483910ed24254033806b864e25b2033cc4b02a62f4201ecb7b065e2c541b293850ed61db419981ed108e1edc4f4880b273a29a41578ac5064e05bc4b6403189a6003a014c0310cda00a420883b2806300f433683fd07de143c27784ed0052172405681a9064e00c408a812d17360534165806702023a8c8b2919b01da536c1bd854306de469c1c489e9073206a4193833312ae232490c8b9080cf00a42088f2a807b0e6403540318b260e740109269083e00c4336809d21960d0c01e817700d500f601e802124d200c43368593013a107c033806b816e00a201ec39d006219b40378439224100de3a58bbc8063164c254802124d2107c018807d2226061c35740318b2612a401b83ff086e0084934883b006201ac9694031807a164c254803707fe0c9c21b8021046600c468580ec80630ffc0d48031079e482ca6d91b7246a052201ec39d0b2612a401b83ff064e10dc20d81a9004249a436f8187034a0dfc35191130bc208cc9048d0b01da536c17f918502920f3a01bc593004249a41ce8037030e06941bf84570d46178401e83eb16021ffc178403d830e1a8c96940378b2612a4010926900be0c9c051803d0ade03540e681d3006e0a42051c02124d2164c07084a8806300c405180c481c30e7402f8327086e107c36f86af076a) (ReplayFast.packedGroup 6 0x1cb49429047175a007c015800505d60cf415d803f0eaa024c0d883ab021d006e0108621030d00668d1808d1cf9003e00c800f1c86059c80f4019884640aa007c0110846000403e901f0026408400c90290b02006c813855f0cfa082c94c800f13da200c1cc84b710524a2c161401b8036407a00cd01f0032409c00dc1a902be05947a98f1709021c4200cd01f000201f410580191e16016a00cc0132042157c7f780011fa2465c94c88030c9233940748eda80271044000400f80020c9c80f807500fa0b044fa816507a20502006d095179e51149468ad880030034000800f0846004400d400d801e334400c4001807a15b400092bd033a0e942e940018732003c20a800d232a108c1d68000801b003c25483df08ce00940118477001a108c224400d801e12a41ef8467004a008c2cc847500260d2c27c835b221e1cb40064013801e0f7c012846708c2014c009800f08ea10542e9831100220c9c00080ed01ca4cb40a640238262060a00cc42300010036073800f002203b415283df136e000400c806300190066012800f0022006c13f867500a636bc6b98df10cb22b5a008c011005e004400c904f2a1e0064008904f03520c9c007807b00510066008800f00f606a419380e90032008c0168f2d02ca419a016c011001e01ec0d4832701d20064011802d00621014007803b1ff2160c0478081007a10840a380d1018a060c87283f707dd00ee1568165206500c678a82ad080a3c6a016c01101d206a4193800f00f63bac0188019005a008c7504031802200ba016c01101d205947794011881e0004012802d006201549ba8011009900b6000805501d2474c008856d0ffa0c9c0a5814d007a175416a8475005a26dc562403180aa003624c800c8023126c008402f8822003a014c1651e4e008e8b284392271007601181670039008e147856d03520c9c0078e59209e40cc8068045053241bc011906d0cbe00bc01d841d00de0fbc1fb83b31e5604b438883b70052118a017d00d1cb20324007401d803a003c147856d1c8200bc0d48327006238d40308f2b0e2210e48cd40319c9239442c880510115008e3348022805f394432683d70cbe397c011c023073a025c0cb402387de0fdc03c401d82be002a00cc0190536008c00e800b005e3b8c7798ecf0b0634743e687951f3100be00c829b0002008c00e802f014a198415683551fad00be00c829b0002008c00e81a9005e3fe47eb86610506083c672878f00fa03ac8b487d510f63a2c15f8099049d00be00c829b0002008c00e926b00160ab401e8bcf028e034406283ef07ee0fcc18190e5017e166c19040238032000400590672072122401e8bcf00fa0e6480989e3057a2dd200ec019000249ac14d800b003a419c77a9039008e122401e8bcf007a404c068814705320fbc83d83f727dd007600c800100ae4dd414d800b004600bc7718ed9003a013c2c1829904823be43e2807d0b3e43cc54b9381031100be01180190002015c9ba926b053601f419381a9005e00c433082ad00823e9c2bd8ebb0b3e19dc5e740418436278a018c0830016011c0008ff9044e259c46c82b10f8a04bc04a873c805f000403e805726ea006414d80a50cc20ab405187592592062413e825e804700bc01180eb1d0900be0758e688047006415680eb1d1500662028000801b0b5c0184001801a00bc00780430082016421c81b722aa067495e836904920b4c210855b0aa2051c07480eb000200640e1802280b30034021800f001600f419380e900ba15b416d85cf0715010e00782870196004621c80108083003c8e980251b263fe482080432072157c0268439036e455495e8369084215447d3804101d203ac00082571dc632ec745404d801e00bc018846707be0174153867880873fe465e819d0ffa021c210843901d23f5c11880eb01de3b8c0e88e8a80473a6483c8ef51f86020c12d8022803b3bcc2448ee2801b003c005800d0b52006c00e804d0b52006c02184d3257a121424b8e6523b20f9410a8e3523f60a54731404d801606b48d7905f009a0b8c82e404d835a010c95e80050442134c24291d9052a3f7a021c43907c1007600685a90036003c005854d003a33ac0aa401d8b52006c2d085a50b3a00947288c451cc238d47328655003a398c2af8009009900762a6855508ee4cfc35384d3078a0e7422b8429092100360068e5b001e480c06f400d82b6002e7b1800d0086002c65e801d0765010e006801d00860a3c7ac8f6b01d23d441568eae80873dac006840500e50036005800d1ed606b40e180851c3e3d640218f66801b002c67d8cfd197a003470f81c71eb1002e03880590ada002c7ac81bd038e3d9c70f92030ffa474c0438f031e8e00f4118831105b63cfc17b8f7705ba20ba005c05900e243bca76800b08721ea202cc07108423dac0d681c3010a387c7ac8f6723a60a1c02c862f1eea3ddc1008f730abe161c32a85b30742201a038c42100da01c47b5807f1c3e032c7ac8583011e03a4757408f8096094a03fc01d00e23dac034828f00d201ca038c3b7033a387c2018f59008a007421683f307ee10841ea8f511ee601e47b8865f007a118a00ec40d1ed610047ac808f08423d8c2078e1f008a01fc781801d001201c43ab87d5049e19847a8408f881e387c03f8f03003a10047ac840d1ed6160c7b181511e7e)))) (q (q (ReplayFast.packedGroup 6 0x4e34413876d004a1edc29b403983520c9c11e810b10d500d60d480a1006a2244a7988f2806b116c08582cf104e0aec540403186520e641938b630256317405840298002001430a8029065200c41fb843707ea0f9c1ff8b5880630ca41978333002a00a401081a9293600141938bd1015600b41d887b50f6e1db49c280af10fe21ac47a88bb1f9e06ca016c32705760ad448f899f150628a451b8747142500a60028615002a06a40108029005a004c44880ff150500b60d48327123e02ac43585fd24d900a6242832707ee0fd41f3814d0b9e002a00ac029002a008400b832712ee004c5374025804a2d8a014c029002b005400b8bf2805300041db8021005200b43da91e714dd00b65e2802900620fd400286ed005a108c1f58847006a146c1948d3916a2501455e4035800a180c36f85e9000600042178453001205e44f883db00fa0efc1474031805a0054000809700de00c43f38bec8063025c000806f076e2fba016c001076e0cbc5874029864e00a40004015864e000400a8029876e25da00ac015002f0edc0004015801e0e3c00080050bd247444138cc508ba024441c82bd02ae42540c680c7017a2782002c001000a0ffc209802917da00040028413064e00a44bb803d07fe017c00a801700325344009802d051a29ba016c02900020014211800900be115c2098a710f7a27ba014c03d000a00041ff84130846017c22b8015002e00640048383003730041b193850eea211419487c113ea2d644058a7480330d8c193898517e24e143b5909529a22fea00bc03d07322e340028423002e000200ac03d000a06a400088ef0846005a007c1a911c9001600281a900020edc472802d002a00a4007843700020eec1dc8005007a06a419488ef11e622ec0c580bb0035003e00281a911c600f4002802f0352003c00c93ec801f146c002803d03522274323809d1bb20ad43488361001e056c71f402f83522372016c00503520c9c4354015800a06a41938863005200140d48015112200b409a88d8802b05b400281a9004202ec00a88e111b2105ca68844b0a3216c2016c029000a00f40d4802d005e4f7484a87b5134a2372017c1a911e2004c476402d871e06a421b88ef29e6004c475401981ae00041dc83bb0036471c07580e708be044400c402983520e6400288c88037025c94d8435238e04a4366933a800b0014122401988360004075842b068e07bc96c400580020edc01e8399064e006c002897707064e343b687b7003202ac4bf94f500da03dc48f4005803600041db803d000a008e1978b2506c60e6460483810eaa2fc43a3938d03722b5a002c01b06520cbc199836300020edc011802900fa02e42018005005a4e145fa8b511636146c6ec8747159500b63b5876d108e1edca3f91e70cb24c74541402993da267c315938c8047006c01e8399004202ec8e6872d0859006e194832f066600041db803d064e10dc011801b07063a3c5fd897f13ea300400f8b58803700f400083b706660cbc194843700464e343b687b7021606a4193801b0256261411e898b120e250436585f113ae202c0dd401b807a00041db8333065e0ca421b8023271a1db43db8363073251fc00d8381076a1d54013cc0710161b2c1728ce8803700f400083b706660cbc194843700464e343b687b706c651fc1c786e129ea0ad400d91b51502009656d85431655006e00083b907ee10b40c580bb16ba18b4249801b0669008e193897717e227b45a88b1b17e6007e405818a803700041dd80970176005494d81e480330c9c4c24017881a051a009c519026a0d7a007c1a900020c9c1db807d001e008419989e1120221e418b89ea801f0ccc4cc40058002003c00d801f004a06a40028e39185600646fe80e7006a3804011816300ee0fac89c80f52346022400b80611c5e32bc141801280330094002801b012203b461581a9003e008c0b1807707d600e400c91388027164402881dc800b004c012800f00020a3c03e807501d203ac00290451dca3a342c1804b010608fc3e387cd23761e54067830f04fa44bc5514005804a0a3c008815f000a3d740b2802d1e3d00160128005005205940188f10800b003c2c1802f004a000414780e902be01f40b28225004e3aa477e804b047e1f143e590f310124e04400800524ee3d7a013c00f0b0600bc0128001051e03a40af807d02ca08940188e9f0096020c2eb823f1e1e1f1c3e487cb1e1646ec3f18809004e033406789172532121c34886bc80630094147802d002100be012828f01d6057c0088e6f02ca39ac016c03d064e03d4000807b00ea01f49af919b03521aac89c80dd07320b2c365872d00420dda015c28d29a100a67a5815f1ff5009600d842300470044728401f800205d40b987251851006e0ad806900360804657801f1e16018419381a901b6088c2c6401f84463d2a00dc15b00d2006c005842302c5006e0b080690352006c00e83531e4d006e0d4832702c2059c007804500d2000421183eb07da0a3c7fd8f1d1b32365c2b680390d561c44240846f076e468c011801b0c9a19bc33690472092007c0028cdd181e09448b08fd88037412c22d82d91b2e3fec00d9253250a413416090470cfa053475194cf0ac61a5c17e8ee51fb2207c3248048804706a40b3816108463c7435580f51b2e36647fd83ed07d60e6400085c90036) (q (ReplayFast.packedGroup 4 0x49406f400987ea000421b83f7074e064402f857307cd0016001800900d60cbc59280050ed61db484a87b729a20bbc5fd839900020ffc6048755070210dc013400580d6000437d800508360ffc006876b195a1134011400d800600268448101065e2c94194839916be00dc5308380800b1bec1cc800100320ff4209800514fa00843968011003a0fbc13980090ed642240808f2a80131bec0359095108e1e4c006400580062ef4035839919fe16ac3b58ad70eaa05fc1c04003848a005c00280150c1e00cc2f481a90006003c0148039274220e4a3988e8800700cc00080150352000c03e800910fd00560198015005d00ce00a8033007e00143078017064e008c4c2403f800a183c30a839907ee0fd41f387548067005400285e90352000401980ad002e301c2038826806700142f48327000200cc4b683b7006a209c662810b02ae20e40608bf4806b3004a6887790a622fca001c00100da0ffc20d80050cde000a019c00100da0e6401e872c800700142f4800300024f5406a8336805306a44794015806600a400a80050bd20c9c05580350176019c3d3803a8067000419483330052005422d864d000a17a40d486e107ee00e41c780350176181c1dc803b015e21fc45d92a700660d2493286a6807700e41c7803503520284194832f0216) (ReplayFast.packedGroup 3 0x24002836307321cb4010806b06660cbc1948bd1005a425a005c005064e00040088013002a0ecc0058413001e02fa00ac3270002053400a8413001d005600883271e56019400e4013865e0014035802117a2004ca6887790eda4e3417a400f80d60e3c199832f006a53cc00682b900363a3a006c9ed1636202c5374009801a0bf400280090dc201ac001832f001e004ca688779212a42643da82f305de0ad40128a0122f22c2a007c33300d63a3c4fa801f18010036002800900d60e641948d13006246d40158b5880130fdc001832700020e74010843707ea104c0538009029a003422b81a70bb60cb2006c0110352))) (q (ReplayFast.packedGroup 2 0x400483ff000a10dc00389fd17822cac8da82610d960e9c9ab81851501001e001832f00120014035800b0316001c09f880b1615001e00586cb00d60e3ca79800107fe10dc370832f066617bc01d800d0582100c4f48405000d002e035838f000653cc194832f07322d045768ce1058617bc15540098016) (q (ReplayFast.packedGroup 1 0xe640d4832700060084006872d002210e40378f2b07660c042729139024a02cc005817b060d000e0018a6904c22eba006c02117c9001e001832f0666) (ReplayFast.packedGroup 0 0xf40338245000e000400483ff000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38310 : (runProg 6 (evenMask 217) (s38310,get4 s38310 0) p38310).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h39 h46 h60 h64 h72 h76 h80 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4637 u39 39) u60 60) u103 103) u124 124)
  have u81 := (R (R (R (R Z4638 u39 39) u60 60) u103 103) u124 124)
  have u33 := (R (R (R (R Z4639 u39 39) u60 60) u103 103) u124 124)
  have u97 := (R (R (R (R Z4640 u39 39) u60 60) u103 103) u124 124)
  have good : Claims4 f s38310 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3774,(R (R Z7663 u88 88) u104 104),(R u1 Z3 1)⟩,⟨Z989,Z5417,Z989,Z989⟩,⟨(R u98 Z1846 98),(R (R Z5860 u60 60) u124 124),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2764,(R Z6740 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z194,Z5087,Z7846,Z194⟩,⟨Z1152,(R (R Z5506 u60 60) u124 124),Z1152,Z1152⟩,⟨(R u98 Z2182 98),Z6108,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u113 Z2921 113),(R (R Z6974 u88 88) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z459,(R (R Z5200 u39 39) u103 103),Z459,Z459⟩,⟨(R u28 Z1369 28),Z5611,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u109 Z2358 109),Z6352,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3237,Z7183,Z3237,Z3237⟩⟩,⟨⟨(R u80 Z709 80),Z5301,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1534 93),Z5732,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2577 49),Z6580,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3488,Z7495,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3843,(R Z7770 u104 104),(R u1 Z40 1)⟩,⟨Z1005,Z5436,Z1005,Z1005⟩,⟨Z1924,(R Z5982 u88 88),Z1924,Z1924⟩,⟨Z2783,Z6793,Z2783,Z2783⟩⟩,⟨⟨(R Z271 u8 8),Z5111,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R Z1195 u88 88),Z5530,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2232,Z6156,Z2232,Z2232⟩,⟨Z2990,(R Z7052 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R Z506 u76 76),Z5220,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1412,(R (R Z5640 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u109 Z2412 109),Z6390,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3299,(R Z7267 u104 104),Z3299,Z3299⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5325,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1583 93),(R (R Z5771 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2615 113),(R Z6612 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3546,Z7534,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3877,(R Z7795 u64 64),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),Z5458,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6022,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R Z2834 u103 103),(R (R Z6828 u64 64) u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z292,Z5139,Z292,Z292⟩,⟨(R Z1226 u8 8),(R (R Z5561 u39 39) u103 103),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u12 Z2257 12),Z6206,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3037,Z7092,Z3037,Z3037⟩⟩,⟨⟨Z555,(R (R Z5244 u60 60) u124 124),Z555,Z555⟩,⟨(R u93 Z1486 93),(R (R Z5677 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2482 u104 104),Z6430,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3325,(R Z7320 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z922,Z5354,Z922,Z922⟩,⟨(R u98 Z1755 98),(R (R Z5814 u60 60) u124 124),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2664,Z6644,Z2664,Z2664⟩,⟨Z3620,Z7555,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5064,Z7818,(R u65 Z128 65)⟩,⟨Z1119,Z5480,Z1119,Z1119⟩,⟨(R (R Z2158 u34 34) u46 46),Z6068,(R (R Z2158 u34 34) u46 46),(R (R Z2158 u34 34) u46 46)⟩,⟨Z2859,(R Z6880 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z343,(R (R Z5170 u39 39) u103 103),Z343,Z343⟩,⟨(R u28 Z1323 28),Z5587,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u109 Z2314 109),Z6258,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7143,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R (R Z5282 u60 60) u124 124),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u29 Z1502 29),Z5703,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2526 49),(R Z6472 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3375,(R Z7375 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z962 u17 17),(R (R Z5390 u39 39) u103 103),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z5833 u39 39) u103 103),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2719 113),Z6680,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3729,Z7612,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3799,(R Z7669 u88 88),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z993,(R (R Z5423 u39 39) u103 103),Z993,Z993⟩,⟨Z1853,(R (R Z5870 u60 60) u124 124),Z1853,Z1853⟩,⟨Z2771,Z6755,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z227 65),Z5092,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1158,Z5514,Z1158,Z1158⟩,⟨Z2198,Z6120,Z2198,Z2198⟩,⟨(R u113 Z2934 113),Z7004,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z471 12),Z5206,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1400,Z5621,Z1400,Z1400⟩,⟨(R u109 Z2363 109),Z6368,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3246,Z7206,Z3246,Z3246⟩⟩,⟨⟨Z722,Z5309,Z722,Z722⟩,⟨Z1553,Z5741,Z1553,Z1553⟩,⟨(R u49 Z2587 49),Z6588,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3495,(R Z7500 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3850,(R Z7774 u104 104),(R u65 Z62 65)⟩,⟨(R u28 Z1009 28),(R (R Z5440 u60 60) u124 124),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u98 Z1956 98),(R Z5998 u104 104),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2796,Z6800,Z2796,Z2796⟩⟩,⟨⟨(R u72 Z277 72),Z5116,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1199 u88 88),Z5537,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2237,(R Z6168 u64 64),Z2237,Z2237⟩,⟨(R Z2994 u124 124),(R Z7060 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z510,Z5229,Z510,Z510⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5649,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R Z2433 u103 103),(R Z6398 u64 64),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3310,Z7274,Z3310,Z3310⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5330,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1593 93),(R (R Z5786 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2628,(R Z6620 u104 104),Z2628,Z2628⟩,⟨Z3575,(R Z7539 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R Z7799 u104 104),(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),Z5464,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2056 u8 8),Z6032,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R Z2838 u103 103),(R Z6855 u64 64),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z314,(R (R Z5145 u60 60) u124 124),Z314,Z314⟩,⟨(R Z1278 u17 17),(R (R Z5565 u39 39) u103 103),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2270,Z6214,Z2270,Z2270⟩,⟨Z3043,(R Z7099 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R Z559 u76 76),Z5251,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1490 93),(R (R (R (R Z5684 u39 39) u60 60) u103 103) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2499 49),Z6440,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3333,(R Z7334 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z927,Z5361,Z927,Z927⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R (R (R Z5820 u39 39) u60 60) u103 103) u124 124),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2673,Z6654,Z2673,Z2673⟩,⟨Z3647,(R (R Z7570 u88 88) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z141,Z5069,Z7823,Z141⟩,⟨Z1131,(R (R (R (R Z5485 u39 39) u60 60) u103 103) u124 124),Z1131,Z1131⟩,⟨Z2165,Z6076,Z2165,Z2165⟩,⟨Z2867,(R Z6900 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5180 u60 60) u124 124),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1343,Z5592,Z1343,Z1343⟩,⟨(R u109 Z2318 109),Z6268,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7148 u104 104),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z5287 u39 39) u103 103),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z5714 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2549 113),(R Z6480 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3434,Z7386,Z3434,Z3434⟩⟩,⟨⟨Z970,(R (R (R (R Z5394 u39 39) u60 60) u103 103) u124 124),Z970,Z970⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z5837 u39 39) u103 103),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2734,Z6684,Z2734,Z2734⟩,⟨Z3756,(R Z7622 u64 64),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3818,(R Z7674 u88 88),(R u65 Z24 65)⟩,⟨(R u28 Z997 28),Z5427,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u98 Z1860 98),Z5960,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2775,Z6760,Z2775,Z2775⟩⟩,⟨⟨Z247,(R (R Z5099 u60 60) u124 124),Z247,Z247⟩,⟨Z1167,Z5519,Z1167,Z1167⟩,⟨Z2217,Z6136,Z2217,Z2217⟩,⟨Z2953,(R (R Z7015 u64 64) u104 104),Z2953,Z2953⟩⟩,⟨⟨Z478,Z5210,Z478,Z478⟩,⟨Z1404,(R (R Z5626 u39 39) u103 103),Z1404,Z1404⟩,⟨(R u45 Z2383 45),(R Z6372 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3259,(R (R Z7230 u88 88) u104 104),Z3259,Z3259⟩⟩,⟨⟨(R Z747 u16 16),Z5313,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1557 29),(R (R Z5750 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2591 49),Z6596,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3503,(R Z7506 u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3857,Z7778,(R u65 Z66 65)⟩,⟨Z1031,Z5447,Z1031,Z1031⟩,⟨(R u98 Z1968 98),Z6006,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z2810 u39 39),Z6811,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u72 Z284 72),Z5127,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1205,(R (R Z5543 u39 39) u103 103),Z1205,Z1205⟩,⟨Z2241,Z6182,Z2241,Z2241⟩,⟨Z2999,Z7082,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z517 12),Z5234,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5654,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6414,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3314,(R Z7286 u64 64),Z3314,Z3314⟩⟩,⟨⟨Z894,Z5336,Z894,Z894⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5795 u39 39) u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R Z2649 u60 60),(R (R Z6628 u64 64) u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3596,(R Z7543 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R Z7803 u104 104),(R u1 Z104 1)⟩,⟨Z1095,Z5469,Z1095,Z1095⟩,⟨(R u109 Z2116 109),Z6040,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2843,(R (R Z6862 u64 64) u104 104),Z2843,Z2843⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z5161,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u93 Z1292 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6224,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z3047 u124 124),(R (R Z7110 u88 88) u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z563 u76 76),Z5261,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1494 93),(R (R Z5690 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2508 113),(R Z6448 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3339,(R (R Z7342 u64 64) u88 88),Z3339,Z3339⟩⟩,⟨⟨(R Z933 u81 81),(R (R Z5370 u60 60) u124 124),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R (R (R Z5825 u39 39) u60 60) u103 103) u124 124),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R Z2678 u124 124),Z6662,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3689,(R Z7597 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5073,(R Z7831 u64 64),(R Z164 u8 8)⟩,⟨(R Z1142 u88 88),Z5492,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2172,Z6084,Z2172,Z2172⟩,⟨(R Z2887 u104 104),Z6946,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u1 Z408 1),Z5189,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1354 u92 92),Z5597,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2322 109),Z6278,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3205,Z7156,Z3205,Z3205⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5291 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1510 29),Z5724,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2553 113),(R Z6488 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3455,(R Z7391 u64 64),Z3455,Z3455⟩⟩,⟨⟨Z980,Z5402,Z980,Z980⟩,⟨Z1825,(R (R Z5847 u60 60) u124 124),Z1825,Z1825⟩,⟨Z2749,(R Z6698 u64 64),Z2749,Z2749⟩,⟨Z3761,(R Z7653 u88 88),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3827,(R (R Z7681 u64 64) u88 88),Z35⟩,⟨Z1001,Z5431,Z1001,Z1001⟩,⟨(R u109 Z1905 109),Z5974,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2779,(R Z6771 u104 104),Z2779,Z2779⟩⟩,⟨⟨Z267,Z5103,Z267,Z267⟩,⟨Z1190,(R (R Z5524 u39 39) u103 103),Z1190,Z1190⟩,⟨Z2224,Z6146,Z2224,Z2224⟩,⟨Z2978,(R Z7026 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z502,(R (R Z5214 u39 39) u103 103),Z502,Z502⟩,⟨(R Z1408 u92 92),(R (R Z5631 u39 39) u103 103),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2395 45),Z6382,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3292,Z7258,Z3292,Z3292⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z5319 u39 39) u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1568 29),(R (R Z5763 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2605 113),(R Z6604 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3528,(R (R Z7511 u64 64) u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3873,(R Z7786 u64 64),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1039 u92 92),Z5452,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2042,Z6014,Z2042,Z2042⟩,⟨Z2820,(R (R Z6821 u88 88) u104 104),Z2820,Z2820⟩⟩,⟨⟨(R u72 Z288 72),Z5132,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1214,(R (R Z5556 u60 60) u124 124),Z1214,Z1214⟩,⟨(R u12 Z2249 12),Z6198,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3016,Z7088,Z3016,Z3016⟩⟩,⟨⟨Z531,(R (R Z5239 u39 39) u103 103),Z531,Z531⟩,⟨(R u29 Z1474 29),(R (R Z5660 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u80 Z2468 80),Z6422,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3318,(R Z7312 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R Z906 u17 17),Z5348,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u98 Z1750 98),Z5806,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R Z2653 u60 60),Z6636,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3616,Z7547,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5060,(R Z7810 u104 104),(R u65 Z118 65)⟩,⟨Z1111,Z5474,Z1111,Z1111⟩,⟨(R Z2133 u97 97),Z6052,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2850,(R Z6868 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z5166 u39 39) u103 103),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1307,Z5583,Z1307,Z1307⟩,⟨(R u45 Z2302 45),Z6242,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3051,(R (R Z7117 u64 64) u88 88),Z3051,Z3051⟩⟩,⟨⟨(R u12 Z569 12),Z5266,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1498 93),(R (R Z5695 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z6464 u88 88) u104 104),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3357,(R Z7369 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z957 u17 17),(R (R Z5379 u60 60) u124 124),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R (R (R Z5829 u39 39) u60 60) u103 103) u124 124),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u49 Z2682 49),(R Z6672 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3708,(R Z7605 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z5080 u39 39) u103 103),(R Z7836 u64 64),(R u72 Z179 72)⟩,⟨Z1146,(R (R Z5500 u60 60) u124 124),Z1146,Z1146⟩,⟨(R u98 Z2177 98),Z6094,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6952,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z441 65),Z5193,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1358,Z5604,Z1358,Z1358⟩,⟨(R u109 Z2326 109),Z6288,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3209,(R Z7169 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z5296,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1530 93),(R (R Z5728 u39 39) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2557 113),(R Z6572 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3462,(R Z7489 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R Z984 u81 81),(R (R Z5412 u60 60) u124 124),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1835,(R (R Z5854 u60 60) u124 124),Z1835,Z1835⟩,⟨Z2754,(R Z6708 u64 64),Z2754,Z2754⟩,⟨Z3765,(R (R Z7659 u64 64) u88 88),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3793,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u1 Z4 1)⟩,⟨Z990,Z5418,Z990,Z990⟩,⟨(R u98 Z1847 98),(R (R Z5861 u60 60) u124 124),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2768,Z6748,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z195 1),Z5088,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1154,(R (R Z5507 u60 60) u124 124),Z1154,Z1154⟩,⟨Z2185,Z6114,Z2185,Z2185⟩,⟨(R u113 Z2927 113),(R Z6975 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z460 12),Z5201,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u28 Z1370 28),(R (R Z5614 u60 60) u124 124),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u109 Z2360 109),(R Z6354 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3242,(R Z7187 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u80 Z710 80),Z5302,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1535 93),(R (R Z5735 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2578 49),Z6582,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3489,Z7496,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3845,(R Z7771 u104 104),(R u1 Z41 1)⟩,⟨(R u28 Z1006 28),Z5437,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1928,(R Z5984 u88 88),Z1928,Z1928⟩,⟨Z2784,(R Z6794 u88 88),Z2784,Z2784⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z5112 u60 60) u124 124),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R Z1196 u88 88),Z5531,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2233,Z6162,Z2233,Z2233⟩,⟨Z2991,Z7054,Z2991,Z2991⟩⟩,⟨⟨(R Z507 u76 76),Z5221,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u28 Z1414 28),Z5642,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u109 Z2420 109),Z6392,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3304,(R Z7268 u104 104),Z3304,Z3304⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5326,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1590 93),Z5775,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2616 113),(R Z6614 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3547,Z7536,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R Z7796 u64 64),(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),Z5459,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6024,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2835,(R Z6848 u104 104),Z2835,Z2835⟩⟩,⟨⟨Z293,(R (R Z5140 u39 39) u103 103),Z293,Z293⟩,⟨(R Z1227 u8 8),(R (R Z5562 u39 39) u103 103),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u12 Z2260 12),Z6208,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3038,Z7093,Z3038,Z3038⟩⟩,⟨⟨Z556,Z5245,Z556,Z556⟩,⟨(R u93 Z1487 93),(R (R Z5680 u39 39) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2490 49),Z6432,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3327,Z7323,Z3327,Z3327⟩⟩,⟨⟨Z923,(R (R Z5355 u39 39) u103 103),Z923,Z923⟩,⟨(R u98 Z1756 98),(R (R Z5815 u60 60) u124 124),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2666,Z6648,Z2666,Z2666⟩,⟨Z3642,(R Z7556 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5065 u39 39) u103 103),Z7819,(R u65 Z129 65)⟩,⟨Z1121,(R (R Z5481 u39 39) u103 103),Z1121,Z1121⟩,⟨(R Z2159 u46 46),(R Z6070 u104 104),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2861 u64 64),(R Z6882 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z5171 u39 39) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1327,Z5588,Z1327,Z1327⟩,⟨(R u109 Z2315 109),Z6260,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7144 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z580 12),Z5283,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1503 29),(R (R Z5705 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2527 49),(R Z6474 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3378,(R (R Z7376 u64 64) u104 104),Z3378,Z3378⟩⟩,⟨⟨Z967,(R (R Z5391 u39 39) u103 103),Z967,Z967⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z5834 u39 39) u103 103),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2720 113),Z6681,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3733,Z7614,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R Z7671 u88 88),(R u65 Z19 65)⟩,⟨(R u28 Z994 28),Z5424,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1854,(R (R Z5872 u60 60) u124 124),Z1854,Z1854⟩,⟨Z2772,(R Z6756 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z232 65),Z5093,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1160,Z5515,Z1160,Z1160⟩,⟨Z2199,(R Z6122 u88 88),Z2199,Z2199⟩,⟨(R u113 Z2939 113),(R Z7008 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z472 12),Z5207,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1401,(R (R Z5622 u60 60) u124 124),Z1401,Z1401⟩,⟨(R u109 Z2364 109),(R Z6369 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3254,(R Z7207 u104 104),Z3254,Z3254⟩⟩,⟨⟨Z724,(R (R Z5310 u60 60) u124 124),Z724,Z724⟩,⟨(R u29 Z1554 29),Z5742,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2588 49),Z6590,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3498,(R Z7503 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3852,(R (R Z7775 u64 64) u104 104),(R u65 Z63 65)⟩,⟨Z1018,Z5441,Z1018,Z1018⟩,⟨(R u98 Z1957 98),(R Z6000 u104 104),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2802,(R Z6805 u64 64),Z2802,Z2802⟩⟩,⟨⟨Z281,Z5118,Z281,Z281⟩,⟨Z1200,Z5538,Z1200,Z1200⟩,⟨Z2238,Z6172,Z2238,Z2238⟩,⟨(R Z2995 u124 124),Z7061,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z511 u76 76),Z5231,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u28 (R u12 Z1421 12) 28),(R (R Z5650 u60 60) u124 124),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨Z2435,(R Z6400 u64 64),Z2435,Z2435⟩,⟨(R Z3311 u124 124),(R Z7277 u64 64),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5332 u39 39) u103 103),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1594 93),(R (R Z5787 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2640,(R Z6622 u104 104),Z2640,Z2640⟩,⟨Z3589,(R Z7540 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3882,(R Z7800 u104 104),(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),(R (R Z5465 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z2084 45),Z6034,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2839 u103 103),(R Z6856 u104 104),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z321 u8 8),Z5146,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1281 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2273,Z6216,Z2273,Z2273⟩,⟨Z3044,Z7100,Z3044,Z3044⟩⟩,⟨⟨(R Z560 u76 76),Z5254,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1491 93),(R (R Z5685 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6442,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨Z3334,(R (R Z7335 u88 88) u104 104),Z3334,Z3334⟩⟩,⟨⟨Z929,Z5362,Z929,Z929⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z5821 u39 39) u103 103),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R Z2675 u124 124),Z6656,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3649,(R Z7571 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R Z5070 u60 60) u124 124),Z7825,(R u12 Z150 12)⟩,⟨Z1138,(R (R Z5486 u39 39) u103 103),Z1138,Z1138⟩,⟨Z2166,Z6078,Z2166,Z2166⟩,⟨Z2868,(R Z6909 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5181,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1350,Z5594,Z1350,Z1350⟩,⟨(R u109 Z2319 109),Z6270,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7151 u64 64) u104 104),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5288 u39 39) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1507 29),(R (R Z5717 u39 39) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2550 113),(R Z6482 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3451,(R Z7387 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z971,(R (R Z5395 u39 39) u103 103),Z971,Z971⟩,⟨Z1818,Z5839,Z1818,Z1818⟩,⟨Z2742,(R Z6686 u64 64),Z2742,Z2742⟩,⟨Z3758,Z7625,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R (R Z7677 u64 64) u88 88),(R u65 Z25 65)⟩,⟨(R u28 Z998 28),(R (R Z5428 u60 60) u124 124),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1864,Z5962,Z1864,Z1864⟩,⟨Z2776,(R Z6763 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z256,Z5100,Z256,Z256⟩,⟨Z1169,Z5520,Z1169,Z1169⟩,⟨Z2220,(R Z6138 u104 104),Z2220,Z2220⟩,⟨Z2964,Z7016,Z2964,Z2964⟩⟩,⟨⟨Z491,Z5211,Z491,Z491⟩,⟨Z1405,(R (R Z5628 u39 39) u103 103),Z1405,Z1405⟩,⟨(R u45 Z2385 45),Z6376,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3260,(R Z7231 u88 88),Z3260,Z3260⟩⟩,⟨⟨(R Z748 u16 16),Z5314,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z5751 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2602 113),(R Z6598 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3505,(R Z7508 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R Z7781 u64 64),(R u65 Z67 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5448,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u98 Z1969 98),Z6008,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2815,Z6812,Z2815,Z2815⟩⟩,⟨⟨(R u72 Z285 72),Z5128,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1206,Z5545,Z1206,Z1206⟩,⟨Z2242,Z6184,Z2242,Z2242⟩,⟨Z3011,(R Z7083 u88 88),Z3011,Z3011⟩⟩,⟨⟨(R u12 Z518 12),Z5235,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u28 (R u12 Z1430 12) 28),(R (R Z5655 u39 39) u103 103),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6416,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨(R Z3315 u124 124),Z7307,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z901,(R (R Z5337 u60 60) u124 124),Z901,Z901⟩,⟨(R u80 Z1648 80),(R (R Z5799 u60 60) u124 124),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2650 u60 60),Z6630,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3613,(R Z7544 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5057,(R Z7804 u104 104),(R u65 Z115 65)⟩,⟨Z1099,(R (R Z5470 u60 60) u124 124),Z1099,Z1099⟩,⟨(R u109 Z2121 109),Z6046,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2844,Z6863,Z2844,Z2844⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z5162 u60 60) u124 124),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1293 93),Z5575,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6228,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z3048 u124 124),(R Z7111 u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z564,Z5262,Z564,Z564⟩,⟨(R u93 Z1495 93),Z5691,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2511 113),(R Z6458 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3351,(R Z7362 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z934 u81 81),(R (R Z5374 u39 39) u103 103),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z5826 u39 39) u103 103),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R Z2679 u124 124),Z6664,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3690,Z7598,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5074,(R Z7832 u64 64),(R u72 Z173 72)⟩,⟨(R Z1143 u88 88),Z5493,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2174,Z6086,Z2174,Z2174⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6947 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z5190 u60 60) u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1355 u92 92),Z5599,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2323 109),Z6280,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3206,(R Z7157 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5292,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),(R (R Z5725 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R (R Z6490 u64 64) u88 88),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3456,(R Z7394 u64 64),Z3456,Z3456⟩⟩,⟨⟨Z981,Z5404,Z981,Z981⟩,⟨Z1826,(R (R Z5850 u60 60) u124 124),Z1826,Z1826⟩,⟨Z2750,(R Z6700 u64 64),Z2750,Z2750⟩,⟨Z3762,(R Z7654 u88 88),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3829,(R (R Z7684 u64 64) u88 88),(R u1 Z36 1)⟩,⟨Z1002,Z5432,Z1002,Z1002⟩,⟨(R u109 Z1906 109),Z5976,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2780,Z6772,Z2780,Z2780⟩⟩,⟨⟨(R Z268 u8 8),Z5106,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1191,Z5526,Z1191,Z1191⟩,⟨Z2225,Z6148,Z2225,Z2225⟩,⟨Z2979,Z7029,Z2979,Z2979⟩⟩,⟨⟨Z503,Z5216,Z503,Z503⟩,⟨(R Z1409 u92 92),(R (R Z5635 u60 60) u124 124),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2398 45),Z6384,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3293,(R Z7264 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z776,Z5321,Z776,Z776⟩,⟨(R u29 Z1569 29),(R (R Z5764 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2612 113),(R Z6606 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3531,(R Z7531 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3874,Z7789,(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5453,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2044,Z6016,Z2044,Z2044⟩,⟨Z2822,(R Z6822 u88 88),Z2822,Z2822⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z5135 u60 60) u124 124),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1216,Z5557,Z1216,Z1216⟩,⟨(R u12 Z2251 12),Z6200,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3018,Z7089,Z3018,Z3018⟩⟩,⟨⟨Z550,Z5240,Z550,Z550⟩,⟨(R u29 Z1483 29),Z5661,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u80 Z2471 80),Z6424,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3319,Z7313,Z3319,Z3319⟩⟩,⟨⟨(R Z907 u17 17),(R (R Z5349 u60 60) u124 124),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u98 Z1751 98),(R (R Z5808 u60 60) u124 124),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R Z2654 u60 60),Z6638,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3617,(R Z7551 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5061,(R (R Z7811 u64 64) u104 104),(R u65 Z125 65)⟩,⟨Z1114,Z5476,Z1114,Z1114⟩,⟨Z2136,(R Z6054 u88 88),Z2136,Z2136⟩,⟨Z2852,(R Z6873 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z5167 u39 39) u103 103),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1316,(R (R Z5584 u60 60) u124 124),Z1316,Z1316⟩,⟨(R u45 Z2306 45),Z6244,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7137 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R (R Z5269 u39 39) u103 103),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u93 Z1499 93),Z5696,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2522,(R Z6466 u88 88),Z2522,Z2522⟩,⟨Z3359,(R Z7370 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R Z958 u17 17),Z5381,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1799,(R (R Z5830 u39 39) u103 103),Z1799,Z1799⟩,⟨(R u113 Z2708 113),Z6674,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3710,(R Z7606 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z5082,(R Z7839 u64 64),(R u72 Z180 72)⟩,⟨(R Z1147 u88 88),Z5502,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2178,Z6096,Z2178,Z2178⟩,⟨Z2893,Z6953,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z446 65),Z5194,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1359 u92 92),(R (R Z5605 u60 60) u124 124),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2328 109),(R Z6290 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3211,(R Z7176 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z5297,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1531 93),(R (R (R (R Z5729 u39 39) u60 60) u103 103) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6574,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3463,Z7492,Z3463,Z3463⟩⟩,⟨⟨(R Z985 u81 81),Z5413,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1836,(R (R Z5857 u60 60) u124 124),Z1836,Z1836⟩,⟨Z2757,(R Z6712 u64 64),Z2757,Z2757⟩,⟨Z3767,(R (R Z7660 u88 88) u104 104),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3794,(R Z7667 u88 88),(R u1 Z5 1)⟩,⟨(R u28 Z991 28),Z5419,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u98 Z1848 98),(R (R Z5863 u60 60) u124 124),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2769,Z6750,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z221 65),Z5089,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1155,Z5508,Z1155,Z1155⟩,⟨Z2189,Z6116,Z2189,Z2189⟩,⟨(R u113 Z2928 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z465,Z5204,Z465,Z465⟩,⟨Z1380,Z5616,Z1380,Z1380⟩,⟨(R u109 Z2361 109),(R Z6356 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3243,Z7202,Z3243,Z3243⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z5307 u60 60) u124 124),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1536 93),Z5739,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2579 49),Z6584,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3491,Z7497,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3847,(R Z7772 u104 104),(R u1 Z43 1)⟩,⟨(R u28 Z1007 28),Z5438,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1940,Z5994,Z1940,Z1940⟩,⟨Z2786,(R Z6798 u104 104),Z2786,Z2786⟩⟩,⟨⟨(R u72 Z275 72),Z5113,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R Z1197 u88 88),(R (R Z5534 u39 39) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2235,Z6164,Z2235,Z2235⟩,⟨Z2992,(R Z7056 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z5227 u39 39) u103 103),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u28 (R u12 Z1416 12) 28),(R (R Z5647 u60 60) u124 124),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u109 Z2421 109),Z6394,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3305,(R Z7270 u104 104),Z3305,Z3305⟩⟩,⟨⟨(R u80 Z813 80),Z5327,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1591 93),(R (R Z5776 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2617 113),(R Z6616 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3555,Z7537,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R Z7797 u104 104),(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),Z5460,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z6026 u64 64),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R Z2836 u103 103),Z6849,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z298,Z5142,Z298,Z298⟩,⟨Z1254,(R (R (R (R Z5563 u39 39) u60 60) u103 103) u124 124),Z1254,Z1254⟩,⟨(R Z2263 u60 60),Z6210,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3041,(R Z7094 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z557,Z5246,Z557,Z557⟩,⟨(R u93 Z1488 93),(R (R Z5681 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2491 49),Z6434,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3331,(R Z7324 u104 104),Z3331,Z3331⟩⟩,⟨⟨Z924,Z5357,Z924,Z924⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R Z5817 u39 39) u103 103),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2667,(R Z6650 u64 64),Z2667,Z2667⟩,⟨Z3644,Z7559,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5066,Z7821,(R u65 Z130 65)⟩,⟨Z1127,(R (R Z5482 u39 39) u103 103),Z1127,Z1127⟩,⟨(R (R Z2162 u34 34) u46 46),(R Z6072 u104 104),(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,⟨(R Z2864 u64 64),(R Z6883 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z5175 u60 60) u124 124),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1341,(R (R Z5590 u39 39) u103 103),Z1341,Z1341⟩,⟨(R u109 Z2316 109),(R Z6262 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7145 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z5284,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u29 Z1504 29),(R (R Z5706 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2529 49),(R Z6476 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3382,Z7377,Z3382,Z3382⟩⟩,⟨⟨Z968,(R (R Z5392 u39 39) u103 103),Z968,Z968⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R (R (R Z5835 u39 39) u60 60) u103 103) u124 124),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2726 113),Z6682,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3735,(R Z7617 u64 64),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3811,(R (R Z7672 u64 64) u88 88),(R u65 Z20 65)⟩,⟨Z995,Z5425,Z995,Z995⟩,⟨(R u98 Z1858 98),Z5954,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2773,Z6757,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z5094 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1164,Z5517,Z1164,Z1164⟩,⟨Z2209,(R Z6124 u88 88),Z2209,Z2209⟩,⟨Z2942,(R Z7009 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z475 12),Z5208,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1402,Z5623,Z1402,Z1402⟩,⟨(R u109 Z2365 109),(R Z6370 u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3255,Z7209,Z3255,Z3255⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z5311 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5747 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2589 49),Z6592,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3500,(R (R Z7504 u88 88) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,Z7776,(R u65 Z64 65)⟩,⟨Z1019,Z5442,Z1019,Z1019⟩,⟨Z1960,Z6002,Z1960,Z1960⟩,⟨Z2805,(R Z6806 u88 88),Z2805,Z2805⟩⟩,⟨⟨Z282,(R (R Z5119 u39 39) u103 103),Z282,Z282⟩,⟨Z1202,(R (R Z5539 u60 60) u124 124),Z1202,Z1202⟩,⟨Z2239,Z6178,Z2239,Z2239⟩,⟨(R Z2996 u124 124),Z7066,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z512,(R (R Z5232 u60 60) u124 124),Z512,Z512⟩,⟨(R u28 Z1424 28),(R (R Z5651 u60 60) u124 124),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨Z2440,(R Z6402 u88 88),Z2440,Z2440⟩,⟨(R Z3312 u124 124),(R Z7282 u64 64),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5333,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1595 93),(R (R Z5792 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2644,(R Z6624 u104 104),Z2644,Z2644⟩,⟨Z3591,(R Z7541 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3883,(R Z7801 u104 104),(R u1 Z102 1)⟩,⟨(R u93 Z1088 93),Z5466,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z2110 109),Z6036,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2840,(R Z6857 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z5154 u60 60) u124 124),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1286 93),Z5571,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2279,Z6218,Z2279,Z2279⟩,⟨Z3045,Z7101,Z3045,Z3045⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z5255 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1492 93),(R (R Z5686 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2506 113),Z6444,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3335,(R Z7336 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R Z931 u81 81),Z5364,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R (R Z5822 u39 39) u103 103),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R Z2676 u124 124),Z6658,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3651,(R Z7572 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z5071,(R Z7826 u64 64),(R u12 Z156 12)⟩,⟨Z1139,(R (R Z5487 u39 39) u103 103),Z1139,Z1139⟩,⟨(R u98 Z2170 98),Z6080,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2871,Z6918,Z2871,Z2871⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z5182,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1351,(R (R Z5595 u60 60) u124 124),Z1351,Z1351⟩,⟨(R u109 Z2320 109),Z6272,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3195,Z7152,Z3195,Z3195⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R (R Z5289 u39 39) u60 60) u103 103) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),Z5719,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z6484 u88 88),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3452,Z7388,Z3452,Z3452⟩⟩,⟨⟨Z972,(R (R Z5400 u60 60) u124 124),Z972,Z972⟩,⟨Z1823,(R (R Z5840 u60 60) u124 124),Z1823,Z1823⟩,⟨Z2743,Z6694,Z2743,Z2743⟩,⟨Z3759,(R Z7629 u64 64),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3824,(R Z7678 u88 88),(R u65 Z28 65)⟩,⟨Z999,Z5429,Z999,Z999⟩,⟨(R Z1869 u104 104),Z5966,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2777,(R Z6767 u88 88),Z2777,Z2777⟩⟩,⟨⟨Z265,Z5101,Z265,Z265⟩,⟨Z1186,Z5521,Z1186,Z1186⟩,⟨Z2221,(R Z6140 u104 104),Z2221,Z2221⟩,⟨Z2965,Z7017,Z2965,Z2965⟩⟩,⟨⟨Z492,Z5212,Z492,Z492⟩,⟨Z1406,(R (R (R (R Z5629 u39 39) u60 60) u103 103) u124 124),Z1406,Z1406⟩,⟨(R u45 Z2386 45),Z6378,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3261,(R (R Z7237 u64 64) u88 88),Z3261,Z3261⟩⟩,⟨⟨(R u80 Z755 80),Z5317,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1566 29),(R (R Z5753 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2603 113),(R Z6600 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3506,(R Z7509 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3866,Z7783,(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5450,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R Z1974 u104 104),Z6010,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2817,(R Z6817 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z5130 u39 39) u103 103),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1210,(R (R Z5548 u60 60) u124 124),Z1210,Z1210⟩,⟨Z2243,(R Z6186 u88 88),Z2243,Z2243⟩,⟨Z3012,Z7086,Z3012,Z3012⟩⟩,⟨⟨(R u12 Z519 12),Z5236,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1468 29),Z5657,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6418 u104 104),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨(R Z3316 u124 124),(R Z7308 u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R Z904 u17 17),Z5339,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5803,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2651,Z6632,Z2651,Z2651⟩,⟨Z3614,(R (R Z7545 u64 64) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5058,(R (R Z7807 u64 64) u104 104),(R u65 Z116 65)⟩,⟨Z1107,Z5472,Z1107,Z1107⟩,⟨(R u109 Z2122 109),Z6048,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2846,Z6864,Z2846,Z2846⟩⟩,⟨⟨(R u72 Z328 72),Z5163,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1299 93),(R (R Z5578 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6232 u64 64),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3049 u124 124),(R Z7112 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u12 Z567 12),Z5264,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1496 93),Z5692,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2512 113),(R Z6460 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3352,Z7363,Z3352,Z3352⟩⟩,⟨⟨Z936,Z5376,Z936,Z936⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z5827 u39 39) u103 103),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R Z2680 u124 124),Z6666,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3691,Z7599,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5076,Z7833,(R u72 Z174 72)⟩,⟨(R Z1144 u88 88),(R (R Z5496 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2175,Z6088,Z2175,Z2175⟩,⟨(R (R Z2890 u88 88) u104 104),Z6950,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5191 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1356 u92 92),(R (R Z5600 u39 39) u103 103),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2324 109),Z6284,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3207,(R Z7162 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5294,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1528 93),(R (R Z5726 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2555 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3458,(R Z7396 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z982,(R (R Z5405 u60 60) u124 124),Z982,Z982⟩,⟨Z1827,(R (R Z5851 u60 60) u124 124),Z1827,Z1827⟩,⟨Z2751,Z6704,Z2751,Z2751⟩,⟨Z3763,(R Z7655 u88 88),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3830,(R (R Z7687 u64 64) u88 88),(R u1 Z37 1)⟩,⟨(R u28 Z1003 28),Z5434,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u109 Z1917 109),Z5978,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2781,Z6774,Z2781,Z2781⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z5107 u39 39) u103 103),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1192,Z5528,Z1192,Z1192⟩,⟨Z2229,Z6150,Z2229,Z2229⟩,⟨Z2982,Z7039,Z2982,Z2982⟩⟩,⟨⟨Z504,Z5218,Z504,Z504⟩,⟨(R Z1410 u92 92),Z5636,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2409 109),Z6386,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3294,(R Z7265 u104 104),Z3294,Z3294⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5323,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1580 93),(R (R (R (R Z5765 u39 39) u60 60) u103 103) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2613 113),(R Z6608 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3540,Z7532,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z88,Z3875,(R Z7790 u64 64),Z88⟩,⟨(R (R Z1041 u88 88) u92 92),Z5455,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2047,Z6018,Z2047,Z2047⟩,⟨Z2828,(R Z6823 u88 88),Z2828,Z2828⟩⟩,⟨⟨Z290,Z5136,Z290,Z290⟩,⟨Z1219,(R (R Z5559 u39 39) u103 103),Z1219,Z1219⟩,⟨Z2253,(R Z6202 u104 104),Z2253,Z2253⟩,⟨(R Z3020 u60 60),Z7090,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z551,Z5241,Z551,Z551⟩,⟨(R u93 Z1484 93),(R (R Z5664 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2477 80),Z6426,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3320,Z7314,Z3320,Z3320⟩⟩,⟨⟨Z920,Z5351,Z920,Z920⟩,⟨(R u98 Z1752 98),(R (R Z5811 u60 60) u124 124),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2660,Z6639,Z2660,Z2660⟩,⟨Z3618,Z7553,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5062,(R (R Z7816 u64 64) u104 104),(R u65 Z126 65)⟩,⟨Z1117,Z5477,Z1117,Z1117⟩,⟨Z2152,(R Z6056 u88 88),Z2152,Z2152⟩,⟨Z2853,Z6876,Z2853,Z2853⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z5168 u39 39) u103 103),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u28 Z1321 28),(R (R Z5585 u60 60) u124 124),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z6246 u88 88),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7138,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z5274 u60 60) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1500,Z5697,Z1500,Z1500⟩,⟨(R u49 Z2523 49),(R Z6468 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3372,(R Z7371 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R Z959 u17 17),(R (R Z5387 u60 60) u124 124),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1800,(R (R Z5831 u39 39) u103 103),Z1800,Z1800⟩,⟨(R u113 Z2713 113),Z6676,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3716,(R Z7608 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5084,Z7844,(R u72 Z186 72)⟩,⟨Z1148,(R (R Z5503 u60 60) u124 124),Z1148,Z1148⟩,⟨(R u98 Z2179 98),(R Z6100 u64 64),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u49 Z2895 49),(R Z6958 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z447 65),Z5196,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1360,Z5606,Z1360,Z1360⟩,⟨(R u109 Z2356 109),(R Z6292 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3234 u64 64),(R Z7180 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5299,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1532 93),(R (R Z5730 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2575,Z6576,Z2575,Z2575⟩,⟨Z3464,(R Z7493 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R Z986 u81 81),(R (R Z5415 u60 60) u124 124),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1837,Z5858,Z1837,Z1837⟩,⟨Z2762,(R Z6723 u104 104),Z2762,Z2762⟩,⟨Z3771,(R (R Z7661 u88 88) u104 104),Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3795,(R Z7668 u88 88),(R u1 Z8 1)⟩,⟨Z992,Z5422,Z992,Z992⟩,⟨Z1852,(R (R Z5869 u60 60) u124 124),Z1852,Z1852⟩,⟨Z2770,(R Z6752 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z226 65),Z5090,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1156,Z5512,Z1156,Z1156⟩,⟨Z2197,Z6118,Z2197,Z2197⟩,⟨(R u113 Z2933 113),Z7002,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z470 12),(R (R Z5205 u60 60) u124 124),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1386,Z5618,Z1386,Z1386⟩,⟨(R u109 Z2362 109),Z6366,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3245,(R Z7203 u88 88),Z3245,Z3245⟩⟩,⟨⟨(R u80 Z712 80),Z5308,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1552,(R (R Z5740 u60 60) u124 124),Z1552,Z1552⟩,⟨(R u49 Z2586 49),Z6586,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3493,Z7498,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z61 u34 34),Z3849,(R Z7773 u104 104),(R Z61 u34 34)⟩,⟨Z1008,Z5439,Z1008,Z1008⟩,⟨(R (R Z1950 u34 34) u46 46),Z5996,(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,⟨Z2787,Z6799,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z276 72),Z5114,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1198 u88 88),Z5536,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2236,(R Z6166 u64 64),Z2236,Z2236⟩,⟨(R Z2993 u124 124),Z7059,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z509 u76 76),Z5228,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u28 Z1418 28),Z5648,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 Z2424 109),Z6396,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3306,(R (R Z7271 u64 64) u104 104),Z3306,Z3306⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5328,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1592 93),(R (R Z5783 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2626,(R Z6618 u104 104),Z2626,Z2626⟩,⟨Z3559,(R Z7538 u64 64),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3880,(R Z7798 u104 104),(R u1 Z99 1)⟩,⟨(R u93 Z1077 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z6028 u64 64),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2837 u103 103),Z6850,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z300,Z5144,Z300,Z300⟩,⟨(R u29 Z1255 29),(R (R Z5564 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2269,Z6212,Z2269,Z2269⟩,⟨Z3042,(R Z7095 u88 88),Z3042,Z3042⟩⟩,⟨⟨Z558,Z5247,Z558,Z558⟩,⟨(R u93 Z1489 93),(R (R Z5683 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2492 49),Z6436,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3332,(R Z7331 u64 64),Z3332,Z3332⟩⟩,⟨⟨Z926,(R (R Z5360 u60 60) u124 124),Z926,Z926⟩,⟨(R u98 (R Z1760 u97 97) 98),(R (R Z5819 u39 39) u103 103),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2670,(R Z6652 u64 64),Z2670,Z2670⟩,⟨Z3645,(R Z7569 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z139,Z5067,(R Z7822 u64 64),Z139⟩,⟨Z1128,(R (R Z5484 u39 39) u103 103),Z1128,Z1128⟩,⟨(R u98 Z2164 98),Z6074,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z2866 u64 64),Z6887,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5179,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1342,Z5591,Z1342,Z1342⟩,⟨(R u109 Z2317 109),(R Z6264 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3158,(R Z7146 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R (R Z5286 u39 39) u103 103),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u29 Z1505 29),(R (R Z5709 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2531 49),(R Z6478 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3385,(R Z7382 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z969,(R (R Z5393 u39 39) u103 103),Z969,Z969⟩,⟨(R Z1815 u97 97),(R (R (R (R Z5836 u39 39) u60 60) u103 103) u124 124),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2731,Z6683,Z2731,Z2731⟩,⟨Z3737,Z7621,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R Z7673 u88 88),(R u65 Z21 65)⟩,⟨Z996,Z5426,Z996,Z996⟩,⟨(R u98 Z1859 98),Z5958,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2774,Z6759,Z2774,Z2774⟩⟩,⟨⟨Z244,Z5096,Z244,Z244⟩,⟨Z1165,(R (R Z5518 u60 60) u124 124),Z1165,Z1165⟩,⟨Z2212,Z6134,Z2212,Z2212⟩,⟨Z2946,(R Z7011 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z476,Z5209,Z476,Z476⟩,⟨Z1403,(R (R Z5625 u39 39) u103 103),Z1403,Z1403⟩,⟨Z2382,(R Z6371 u104 104),Z2382,Z2382⟩,⟨Z3258,(R Z7219 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R Z746 u16 16),Z5312,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1556 29),Z5748,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2590 49),Z6594,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3501,(R Z7505 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3855,Z7777,(R u98 (R u65 Z65 65) 98)⟩,⟨Z1025,(R (R Z5446 u39 39) u103 103),Z1025,Z1025⟩,⟨(R u98 Z1967 98),Z6004,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2809,(R Z6810 u104 104),Z2809,Z2809⟩⟩,⟨⟨Z283,(R (R Z5124 u60 60) u124 124),Z283,Z283⟩,⟨Z1203,Z5541,Z1203,Z1203⟩,⟨Z2240,Z6180,Z2240,Z2240⟩,⟨(R Z2998 u124 124),(R Z7067 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u12 Z513 12),Z5233,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5652,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z6404 u88 88),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨(R Z3313 u124 124),Z7285,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z883,Z5334,Z883,Z883⟩,⟨Z1606,(R (R (R (R Z5793 u39 39) u60 60) u103 103) u124 124),Z1606,Z1606⟩,⟨Z2647,(R (R Z6626 u64 64) u104 104),Z2647,Z2647⟩,⟨Z3595,(R Z7542 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3885,(R (R Z7802 u64 64) u104 104),(R u1 Z103 1)⟩,⟨(R Z1091 u81 81),Z5468,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u109 Z2115 109),Z6038,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2841,(R Z6859 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z5157 u39 39) u103 103),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1287 93),Z5573,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2290 u76 76),Z6220,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R Z3046 u124 124),(R Z7106 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z562 u76 76),Z5256,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1493 93),Z5689,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2507 113),(R Z6446 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3337,(R Z7341 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R Z932 u81 81),Z5367,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1765,(R (R Z5824 u39 39) u103 103),Z1765,Z1765⟩,⟨Z2677,Z6660,Z2677,Z2677⟩,⟨Z3672,(R (R Z7577 u64 64) u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5072,(R Z7829 u64 64),(R u12 Z161 12)⟩,⟨Z1140,(R (R Z5491 u60 60) u124 124),Z1140,Z1140⟩,⟨(R u98 Z2171 98),Z6082,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2877,(R Z6924 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z406,(R (R Z5187 u60 60) u124 124),Z406,Z406⟩,⟨Z1353,Z5596,Z1353,Z1353⟩,⟨(R u109 Z2321 109),Z6274,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3198,Z7154,Z3198,Z3198⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5290 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1509 29),(R (R Z5722 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2552 113),(R Z6486 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3454,Z7390,Z3454,Z3454⟩⟩,⟨⟨Z979,Z5401,Z979,Z979⟩,⟨Z1824,Z5841,Z1824,Z1824⟩,⟨Z2748,Z6696,Z2748,Z2748⟩,⟨Z3760,(R (R Z7652 u88 88) u104 104),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3825,(R Z7680 u88 88),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u28 Z1000 28),Z5430,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1871,Z5968,Z1871,Z1871⟩,⟨Z2778,Z6770,Z2778,Z2778⟩⟩,⟨⟨Z266,Z5102,Z266,Z266⟩,⟨Z1187,Z5522,Z1187,Z1187⟩,⟨Z2223,Z6142,Z2223,Z2223⟩,⟨(R Z2970 u60 60),(R Z7021 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z495,Z5213,Z495,Z495⟩,⟨(R Z1407 u92 92),(R (R Z5630 u39 39) u103 103),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2394 45),Z6380,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3263,(R Z7257 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u80 Z756 80),Z5318,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1567 29),(R (R Z5762 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2604 113),(R Z6602 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3527,(R Z7510 u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,Z7785,(R u65 Z69 65)⟩,⟨(R Z1038 u88 88),(R (R Z5451 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2041,Z6012,Z2041,Z2041⟩,⟨Z2818,(R Z6820 u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u72 Z287 72),Z5131,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1212,(R (R Z5551 u39 39) u103 103),Z1212,Z1212⟩,⟨(R u12 Z2246 12),(R Z6188 u88 88),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3015,(R Z7087 u104 104),Z3015,Z3015⟩⟩,⟨⟨(R u12 Z522 12),Z5238,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1470 29),Z5659,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z6420 u104 104),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3317,Z7311,Z3317,Z3317⟩⟩,⟨⟨(R Z905 u17 17),Z5342,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u98 Z1749 98),(R (R Z5804 u60 60) u124 124),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R Z2652 u60 60),Z6634,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3615,Z7546,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5059,(R Z7808 u104 104),(R u65 Z117 65)⟩,⟨Z1108,(R (R Z5473 u39 39) u103 103),Z1108,Z1108⟩,⟨(R u109 Z2128 109),Z6050,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2847,Z6865,Z2847,Z2847⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z5165 u39 39) u103 103),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1304 u81 81),(R (R Z5581 u60 60) u124 124),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6240,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3050 u124 124),(R Z7116 u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R (R Z5265 u60 60) u124 124),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1497 93),Z5694,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2515 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3353,Z7364,Z3353,Z3353⟩⟩,⟨⟨Z953,Z5378,Z953,Z953⟩,⟨(R Z1789 u33 33),(R (R Z5828 u39 39) u103 103),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2681,Z6668,Z2681,Z2681⟩,⟨Z3694,(R Z7604 u64 64),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z177,Z5077,Z7835,Z177⟩,⟨(R Z1145 u88 88),Z5498,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u98 Z2176 98),Z6092,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6951 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z440 65),Z5192,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1357 u92 92),Z5602,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2325 109),Z6286,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3208,Z7165,Z3208,Z3208⟩⟩,⟨⟨Z671,(R (R Z5295 u60 60) u124 124),Z671,Z671⟩,⟨(R u93 Z1529 93),(R (R Z5727 u39 39) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z6570 u104 104),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3460,(R Z7397 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R Z983 u81 81),Z5406,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1828,Z5852,Z1828,Z1828⟩,⟨Z2752,(R Z6706 u64 64),Z2752,Z2752⟩,⟨Z3764,(R Z7658 u88 88),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3842,(R Z7769 u104 104),(R u1 Z38 1)⟩,⟨(R u28 Z1004 28),(R (R Z5435 u39 39) u103 103),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R (R Z1920 u97 97) u103 103),Z5980,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2782,(R Z6778 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R Z270 u8 8),Z5109,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1193,(R (R Z5529 u60 60) u124 124),Z1193,Z1193⟩,⟨Z2230,Z6154,Z2230,Z2230⟩,⟨Z2989,(R Z7045 u104 104),Z2989,Z2989⟩⟩,⟨⟨Z505,(R (R Z5219 u60 60) u124 124),Z505,Z505⟩,⟨(R Z1411 u92 92),Z5639,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2411 109),Z6388,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3298,(R Z7266 u104 104),Z3298,Z3298⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z5324 u60 60) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1581 93),(R (R Z5767 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2614 113),(R Z6610 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3545,Z7533,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,(R Z7793 u64 64),(R u1 Z89 1)⟩,⟨Z1042,(R (R Z5456 u39 39) u103 103),Z1042,Z1042⟩,⟨(R Z2051 u39 39),Z6020,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2831,(R Z6825 u88 88),Z2831,Z2831⟩⟩,⟨⟨Z291,Z5137,Z291,Z291⟩,⟨(R Z1224 u8 8),(R (R Z5560 u39 39) u103 103),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u12 Z2255 12),(R Z6204 u104 104),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3023 u60 60),Z7091,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z554,Z5243,Z554,Z554⟩,⟨(R u93 Z1485 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2480 80),Z6428,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3321,(R Z7319 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z921,Z5353,Z921,Z921⟩,⟨(R u98 Z1753 98),Z5812,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2661,Z6640,Z2661,Z2661⟩,⟨Z3619,Z7554,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5063,(R (R Z7817 u64 64) u104 104),(R u65 Z127 65)⟩,⟨Z1118,(R (R Z5478 u60 60) u124 124),Z1118,Z1118⟩,⟨(R (R Z2157 u34 34) u46 46),Z6066,(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨Z2856,(R Z6877 u64 64),Z2856,Z2856⟩⟩,⟨⟨Z340,(R (R (R (R Z5169 u39 39) u60 60) u103 103) u124 124),Z340,Z340⟩,⟨(R u28 Z1322 28),Z5586,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u109 Z2313 109),(R Z6248 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7139,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z5279,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u29 Z1501 29),(R (R Z5702 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2524 49),(R Z6470 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3373,(R Z7374 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R Z960 u17 17),Z5389,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1801,(R (R (R (R Z5832 u39 39) u60 60) u103 103) u124 124),Z1801,Z1801⟩,⟨(R u113 Z2714 113),Z6678,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3719,(R (R Z7611 u64 64) u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z5085 u60 60) u124 124),(R Z7845 u64 64),(R Z191 u76 76)⟩,⟨Z1151,Z5505,Z1151,Z1151⟩,⟨(R u98 Z2180 98),Z6106,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u49 Z2908 49),(R Z6973 u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z455,Z5198,Z455,Z455⟩,⟨(R u28 Z1368 28),(R (R Z5609 u39 39) u103 103),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u109 Z2357 109),Z6350,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3235 u64 64),Z7181,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z5300 u60 60) u124 124),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1533 93),(R (R Z5731 u39 39) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2576 49),Z6578,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3465,Z7494,Z3465,Z3465⟩⟩,⟨⟨(R Z988 u81 81),(R (R Z5416 u60 60) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1838,Z5859,Z1838,Z1838⟩,⟨Z2763,Z6724,Z2763,Z2763⟩,⟨Z3773,(R (R Z7662 u88 88) u104 104),Z3773,Z3773⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38310 ok38310)
